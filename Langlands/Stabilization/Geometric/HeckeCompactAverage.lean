import Langlands.Stabilization.Geometric.HeckeCompactSmooth
import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure
import Langlands.Analysis.CompactHeightAverage

/-! # Finite compact type averages on the height domain -/

noncomputable section
open Langlands.Global Langlands.CompactRepresentativeWeights
open Langlands.Analysis.CompactHeightAverage MeasureTheory MeasureTheory.Measure Topology Set
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 80000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.GeometricTests.ArchCompact

attribute [local instance] partTopology domainTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    (K : ArchCompact Z S) {f : Z.Domain S → ℂ}

local instance compactGroup (j : G.Indices S) : CompactSpace (K.group j) :=
  isCompact_iff_compactSpace.mp (K.compact j)

local instance secondGroup (j : G.Indices S) : SecondCountableTopology (K.group j) :=
  IsEmbedding.subtypeVal.secondCountableTopology

local instance borelGroup (j : G.Indices S) : BorelSpace (K.group j) :=
  inferInstanceAs (BorelSpace ↥(K.group j))

/-- The two compact variables acting by left inverse and right multiplication. -/
abbrev Pair (j : G.Indices S) := ↥(K.group j) × ↥(K.group j)

/-- Componentwise weighted convolution for the two compact actions. -/
def average (b : ∀ j, C(K.Pair j, ℂ)) (g : Z.Domain S → ℂ) (x : Z.Domain S) : ℂ :=
  ∫ k : K.Pair x.1, b x.1 k * g ⟨x.1,k.1.val⁻¹ * x.2 * k.2.val⟩ ∂haar

variable (b : ∀ j, C(K.Pair j, ℂ))

theorem smooth_average (hf : SmoothOnDomain Z S f) : SmoothOnDomain Z S (K.average b f) := by
  intro j x
  exact ArchAverage.smooth_average (haar : Measure (K.Pair j))
    (l := fun p => p.1.val⁻¹) (r := fun p => p.2.val)
    (continuous_subtype_val.comp continuous_fst).inv
    (continuous_subtype_val.comp continuous_snd) (b j).continuous hf x

/-- The continuous function of the two compact variables at a fixed test point. -/
def orbit (hf : SmoothOnDomain Z S f) {j : G.Indices S} (x : Z.domain S j) : C(K.Pair j, ℂ) :=
  ⟨fun k => f ⟨j,k.1.val⁻¹ * x * k.2.val⟩,
    (continuous_iff_continuousAt.mpr (hf.continuousAt j)).comp
      (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd))⟩

theorem finiteType_average (hb : ∀ j, b j ∈ finiteWeights) (hf : SmoothOnDomain Z S f) :
    K.FiniteType (K.average b f) := by
  intro j
  let d : K.Pair j → C(K.Pair j, ℂ) := fun _ => 1
  have hd : FiniteDimensional ℂ (Submodule.span ℂ (range fun k x => d x k)) := by
    change FiniteDimensional ℂ (Submodule.span ℂ (range fun _ : K.Pair j => fun _ : K.Pair j => (1 : ℂ)))
    rw [Set.range_const]
    exact (Submodule.fg_iff_finiteDimensional _).mp (Submodule.fg_span_singleton _)
  let u : K.Pair j → K.Pair j := fun p => (p.1⁻¹,p.2)
  have h := finite_average haar (b j) (hb j) d hd (K.orbit hf (j := j)) u
  refine ⟨_, (Submodule.fg_iff_finiteDimensional _).mpr h, fun x => Submodule.subset_span ⟨x, ?_⟩⟩
  funext p
  simp only [average, d, u, orbit, ContinuousMap.coe_mk, ContinuousMap.one_apply,
    Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, Subgroup.coe_inv, mul_inv_rev, inv_inv,
    mul_one, mul_assoc]

private theorem support_average {j : G.Indices S} {x : Z.domain S j}
    (hx : (⟨j,x⟩ : Z.Domain S) ∈ closure (Function.support (K.average b f))) :
    ∃ p : K.Pair j, (⟨j,p.1.val⁻¹ * x * p.2.val⟩ : Z.Domain S) ∈ closure (Function.support f) := by
  let T : Z.domain S j × K.Pair j → Z.Domain S := fun q => ⟨j,q.2.1.val⁻¹ * q.1 * q.2.2.val⟩
  have ht : Continuous T := continuous_sigmaMk.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inv.mul continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  have hc := isClosedMap_fst_of_compactSpace _ (isClosed_closure.preimage ht
    (t := closure (Function.support f)))
  have hx' : x ∈ closure (Sigma.mk j ⁻¹' Function.support (K.average b f)) :=
    (isOpenMap_sigmaMk (σ := fun i => ↥(Z.domain S i)) (i := j)).preimage_closure_subset_closure_preimage hx
  have h : Sigma.mk j ⁻¹' Function.support (K.average b f) ⊆
      Prod.fst '' (T ⁻¹' closure (Function.support f)) := by
    intro y hy
    by_contra hn
    apply hy
    change (∫ p : K.Pair j, b j p * f (T (y,p)) ∂haar) = 0
    have hz : ∀ p, f (T (y,p)) = 0 := by
      intro p
      by_contra hne
      exact hn ⟨(y,p),subset_closure hne,rfl⟩
    simp [hz]
  obtain ⟨⟨_,p⟩,hp,rfl⟩ := closure_minimal h hc hx'
  exact ⟨p,hp⟩

theorem compactSupportMod_average (hk : CompactSupportMod Z S f) :
    CompactSupportMod Z S (K.average b f) := by
  obtain ⟨C,hC,h⟩ := hk
  let T (j : G.Indices S) : Z.domain S j × K.Pair j → Z.Domain S :=
    fun q => ⟨j,q.2.1.val * q.1 * q.2.2.val⁻¹⟩
  have ht (j) : Continuous (T j) := continuous_sigmaMk.comp
    (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).mul continuous_fst).mul
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)).inv)
  have := G.finite
  have : Finite (G.Indices S) := Finite.of_surjective _ (G.onto S)
  have hp (j : G.Indices S) : IsCompact (Sigma.mk j ⁻¹' C) :=
    IsClosedEmbedding.sigmaMk.isCompact_preimage hC
  refine ⟨_, isCompact_iUnion (fun j => ((hp j).prod isCompact_univ).image (ht j)), ?_⟩
  rintro ⟨j,x⟩ hx
  obtain ⟨p,hp⟩ := K.support_average b hx
  obtain ⟨⟨i,y⟩,hy,z,he⟩ := h _ hp
  obtain rfl : j = i := congrArg Sigma.fst he
  refine ⟨T j (y,p), mem_iUnion.mpr ⟨j, (y,p), ⟨hy,mem_univ _⟩,rfl⟩,z,?_⟩
  have he' : p.1.val.val⁻¹ * x.val * p.2.val.val = Z.embedAt S j z * y.val :=
    eq_of_heq (Sigma.mk.inj he).2
  apply congrArg (Sigma.mk j)
  change x.val = Z.embedAt S j z * (p.1.val.val * y.val * p.2.val.val⁻¹)
  rw [← mul_assoc, ← mul_assoc, ← mul_inv_eq_iff_eq_mul.mp (Z.conj_embedAt j p.1.val.val z),
    mul_assoc p.1.val.val, ← he', mul_assoc p.1.val.val⁻¹, mul_inv_cancel_left, mul_inv_cancel_right]

private theorem central_average (hz : ∀ j z, Z.embedAt S j z ∈ Z.domain S j)
    (hc : ∀ j (x : Z.domain S j) z,
      f ⟨j,(⟨Z.embedAt S j z,hz j z⟩ : Z.domain S j) * x⟩ = (ζ.onPlaces S z : ℂ)⁻¹ * f ⟨j,x⟩)
    (j : G.Indices S) (x : Z.domain S j) (z : Z.Points S) :
    K.average b f ⟨j,(⟨Z.embedAt S j z,hz j z⟩ : Z.domain S j) * x⟩ =
      (ζ.onPlaces S z : ℂ)⁻¹ * K.average b f ⟨j,x⟩ := by
  let t : Z.domain S j := ⟨Z.embedAt S j z,hz j z⟩
  have he (a d : Z.domain S j) : f ⟨j,a * (t * x) * d⟩ =
      (ζ.onPlaces S z : ℂ)⁻¹ * f ⟨j,a * x * d⟩ := by
    have he' : a * t = t * a :=
      Subtype.ext (mul_inv_eq_iff_eq_mul.mp (Z.conj_embedAt j a.val z))
    rw [← mul_assoc, he', mul_assoc t a x, mul_assoc t (a * x) d]
    exact hc j (a * x * d) z
  change (∫ p : K.Pair j, b j p * f ⟨j,p.1.val⁻¹ * (t * x) * p.2.val⟩ ∂haar) =
    (ζ.onPlaces S z : ℂ)⁻¹ * ∫ p : K.Pair j, b j p * f ⟨j,p.1.val⁻¹ * x * p.2.val⟩ ∂haar
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  rw [he, mul_left_comm]

theorem average_mem (ha : ∀ w, Sum.inl w ∈ S)
    (hz : ∀ j z, Z.embedAt S j z ∈ Z.domain S j) (hb : ∀ j, b j ∈ finiteWeights)
    (hc : ∀ j (x : Z.domain S j) z,
      f ⟨j,(⟨Z.embedAt S j z,hz j z⟩ : Z.domain S j) * x⟩ = (ζ.onPlaces S z : ℂ)⁻¹ * f ⟨j,x⟩)
    (hf : SmoothOnDomain Z S f) (hk : CompactSupportMod Z S f) :
    K.average b f ∈ (hecke ζ S ha hz K).space :=
  ⟨K.central_average b hz hc, K.smooth_average b hf, K.compactSupportMod_average b hk,
    K.finiteType_average b hb hf⟩

end Langlands.Stabilization.Geometric.GeometricTests.ArchCompact
