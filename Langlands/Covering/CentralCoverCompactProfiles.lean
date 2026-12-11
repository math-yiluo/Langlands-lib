import Langlands.Covering.CentralCoverEisensteinSeries
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicCompactProfileProjection

/-! # Compact profiles and reproducing weights on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology TopologicalSpace
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Global.RankinSelbergGlobal.ComplexJacquet

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))

local notation "K̃" => infiniteSubgroupPreimage π Kinf

/-- Every right compact profile of the function lies in the same coefficient space. -/
def HasCoverCompactProfiles (V : Submodule ℂ (K̃ → ℂ)) (f : E → ℂ) : Prop :=
  ∀ x : E, (fun k : K̃ => f (x * k)) ∈ V

/-- The profile space of a continuous compact-finite function is finite-dimensional, consists
of continuous functions, and is invariant under left translations of the lifted subgroup. -/
theorem exists_finite_coverCompactProfiles (f : C(E, ℂ)) (hf : IsInfiniteSubgroupFinite π Kinf f) :
    ∃ V : Submodule ℂ (K̃ → ℂ), FiniteDimensional ℂ V ∧ (∀ v : V, Continuous v.val) ∧
      (∀ (s : K̃) (v : V), (fun k => v.val (s⁻¹ * k)) ∈ V) ∧ HasCoverCompactProfiles Kinf V f := by
  let orbit (k : K̃) (x : E) := f (x * k)
  let S := Submodule.span ℂ (range orbit)
  let : FiniteDimensional ℂ S := hf
  let b := Module.finBasis ℂ S
  let a (k : K̃) : S := ⟨orbit k, Submodule.subset_span ⟨k, rfl⟩⟩
  let β (i : Fin (Module.finrank ℂ S)) (k : K̃) := b.repr (a k) i
  let profile (x : E) (k : K̃) := f (x * k)
  let V := Submodule.span ℂ (range profile)
  let T := Submodule.span ℂ (range β)
  have hVT : V ≤ T := by
    apply Submodule.span_le.2
    rintro _ ⟨x, rfl⟩
    have hx : profile x = ∑ i, (b i).val x • β i := by
      funext k
      have he := congrArg (fun v : S => v.val x) (b.sum_repr (a k))
      simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, a, orbit, profile, β, mul_comm] using he.symm
    rw [hx]
    exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  let : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range β)
  refine ⟨V, Submodule.finiteDimensional_of_le hVT, ?_, ?_,
    fun x => Submodule.subset_span ⟨x, rfl⟩⟩
  · intro v
    refine Submodule.span_induction (p := fun g _ => Continuous g)
      ?_ continuous_const (fun f g _ _ hf hg => hf.add hg)
      (fun c f _ hf => continuous_const.smul hf) v.property
    rintro _ ⟨x, rfl⟩
    exact f.continuous.comp (continuous_const.mul continuous_subtype_val)
  · intro s v
    refine Submodule.span_induction (p := fun g _ => (fun k => g (s⁻¹ * k)) ∈ V)
      ?_ V.zero_mem (fun _ _ _ _ hf hg => V.add_mem hf hg)
      (fun c _ _ hf => V.smul_mem c hf) v.property
    rintro _ ⟨x, rfl⟩
    have heq : (fun k => profile x (s⁻¹ * k)) = profile (x * (s : E)⁻¹) := by
      funext k
      simp only [profile, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
    rw [heq]
    exact Submodule.subset_span ⟨_, rfl⟩

/-- A finite space of compact profiles implies finiteness of the right translates. -/
theorem HasCoverCompactProfiles.isInfiniteSubgroupFinite {V : Submodule ℂ (K̃ → ℂ)}
    [FiniteDimensional ℂ V] {f : E → ℂ} (hf : HasCoverCompactProfiles Kinf V f) :
    IsInfiniteSubgroupFinite π Kinf f := by
  let e := Module.finBasis ℂ V
  let profile (x : E) : V := ⟨fun k : K̃ => f (x * k), hf x⟩
  let β (i : Fin (Module.finrank ℂ V)) (x : E) := e.repr (profile x) i
  let T := Submodule.span ℂ (range β)
  let : FiniteDimensional ℂ T := FiniteDimensional.span_of_finite ℂ (Set.finite_range β)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ T)
  rintro _ ⟨k, rfl⟩
  have heq : (fun x : E => f (x * (k : E))) = ∑ i, (e i).val k • β i := by
    funext x
    have he := congrArg (fun v : V => v.val k) (e.sum_repr (profile x))
    simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, profile, β, mul_comm] using he.symm
  change (fun x : E => f (x * (k : E))) ∈ T
  rw [heq]
  exact T.sum_mem fun i _ => T.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)

variable [LocallyOfFiniteType G.X.hom] (hπ : IsFiniteCentralCovering π)

include hπ in
theorem isCompact_infiniteSubgroupPreimage (hK : IsCompact (Kinf : Set (InfiniteAdelicGroupPoints F G))) :
    IsCompact (K̃ : Set E) :=
  hπ.isProperMap.isCompact_preimage (hK.image (ofInfinite F G).continuous)

variable [CompactSpace (infiniteSubgroupPreimage π Kinf)]
  [MeasurableSpace (infiniteSubgroupPreimage π Kinf)] [BorelSpace (infiniteSubgroupPreimage π Kinf)]
  (measure : Measure (infiniteSubgroupPreimage π Kinf)) [measure.IsHaarMeasure]

local notation "direct[" a "," f "]" => fun x : E => ∫ k : K̃, a k * f (x * k) ∂measure
local notation "inverse[" b "," f "]" => fun x : E => ∫ k : K̃, b k * f (x * (k : E)⁻¹) ∂measure

/-- Finite left-invariant compact profiles give two finite-type weights reproducing all
functions with those profiles. Direct averaging always lands in the prescribed profile space. -/
def CoverCompactProfileWeightsStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  have := hπ
  have := ‹LocallyOfFiniteType G.X.hom›
  have := ‹CompactSpace K̃›
  have := ‹BorelSpace K̃›
  have := ‹measure.IsHaarMeasure›
  ∀ (V : Submodule ℂ (K̃ → ℂ)) [FiniteDimensional ℂ V],
    (∀ v : V, Continuous v.val) →
    (∀ (s : K̃) (v : V), (fun k => v.val (s⁻¹ * k)) ∈ V) →
    ∃ a b : C(K̃, ℂ),
      FiniteDimensional ℂ (Submodule.span ℂ (range fun s : K̃ => fun k => a (s⁻¹ * k))) ∧
      FiniteDimensional ℂ (Submodule.span ℂ (range fun s : K̃ => fun k => b (s⁻¹ * k))) ∧
      (∀ f : E → ℂ, HasCoverCompactProfiles Kinf V f → direct[a,f] = f) ∧
      (∀ f : E → ℂ, HasCoverCompactProfiles Kinf V f → inverse[b,f] = f) ∧
      ∀ f : C(E, ℂ), HasCoverCompactProfiles Kinf V direct[a,f]

theorem exists_reproducing_coverCompactProfileWeights :
    CoverCompactProfileWeightsStatement Kinf hπ measure := by
  intro V _ hV hleft
  let := hπ.secondCountableTopology
  let := hπ.t2Space
  let : SecondCountableTopology K̃ := secondCountableTopology_induced _ E (fun k : K̃ => (k : E))
  let : measure.IsMulRightInvariant := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace measure
  let : measure.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant measure
  obtain ⟨v, hv⟩ := exists_compactWeight_reproducing_evaluation measure V hV 1
  let a : C(K̃, ℂ) := ⟨fun k => star (v.val k), Complex.continuous_conj.comp (hV v)⟩
  let b : C(K̃, ℂ) := ⟨fun k => a k⁻¹, a.continuous.comp continuous_inv⟩
  let rep (s : K̃) : V := ⟨fun k => v.val (s⁻¹ * k), hleft s v⟩
  have heval (s : K̃) (w : V) : (∫ k, star ((rep s).val k) * w.val k ∂measure) = w.val s := by
    rw [← integral_mul_left_eq_self (fun k => star ((rep s).val k) * w.val k) s]
    have he := hv ⟨fun k => w.val (s * k), by simpa only [inv_inv] using hleft s⁻¹ w⟩
    simpa only [rep, inv_mul_cancel_left, mul_one] using he
  have hsymm (s t : K̃) : a (s⁻¹ * t) = v.val (t⁻¹ * s) := by
    change star ((rep s).val t) = (rep t).val s
    rw [← heval t (rep s), ← heval s (rep t)]
    change starRingEnd ℂ (∫ k, star ((rep t).val k) * (rep s).val k ∂measure) = _
    rw [← integral_conj]
    congr 1
    funext k
    simp only [starRingEnd_apply, star_mul, star_star, mul_comm]
  have ha (f : E → ℂ) (hf : HasCoverCompactProfiles Kinf V f) (x : E) :
      (∫ k : K̃, a k * f (x * k) ∂measure) = f x := by
    have he := hv ⟨fun k : K̃ => f (x * k), hf x⟩
    simpa only [a, ContinuousMap.coe_mk, Subgroup.coe_one, mul_one] using he
  have hb (f : E → ℂ) (hf : HasCoverCompactProfiles Kinf V f) (x : E) :
      (∫ k : K̃, b k * f (x * (k : E)⁻¹) ∂measure) = f x := by
    rw [← integral_inv_eq_self (fun k : K̃ => b k * f (x * (k : E)⁻¹)) measure]
    simpa only [b, ContinuousMap.coe_mk, Subgroup.coe_inv, inv_inv] using ha f hf x
  let e := Module.finBasis ℂ V
  let ζ (i : Fin (Module.finrank ℂ V)) (k : K̃) := star ((e i).val k)
  let W := Submodule.span ℂ (range ζ)
  let : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range ζ)
  have hstar (z : V) : (fun k => star (z.val k)) ∈ W := by
    have he : (fun k => star (z.val k)) = ∑ i, star (e.repr z i) • ζ i := by
      funext k
      have hr := congrArg (fun z : V => z.val k) (e.sum_repr z)
      have hrs : ∑ i, e.repr z i * (e i).val k = z.val k := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] using hr
      simp only [← hrs, star_sum, star_mul, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ζ]
    rw [he]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  have hWA : Submodule.span ℂ (range fun s : K̃ => fun k => a (s⁻¹ * k)) ≤ W := by
    apply Submodule.span_le.2
    rintro _ ⟨s, rfl⟩
    exact hstar (rep s)
  have hVB : Submodule.span ℂ (range fun s : K̃ => fun k => b (s⁻¹ * k)) ≤ V := by
    apply Submodule.span_le.2
    rintro _ ⟨s, rfl⟩
    have heq : (fun k => b (s⁻¹ * k)) = (rep s).val := by
      funext k
      change a ((s⁻¹ * k)⁻¹) = v.val (s⁻¹ * k)
      rw [mul_inv_rev, inv_inv, hsymm k s]
    change (fun k => b (s⁻¹ * k)) ∈ V
    rw [heq]
    exact (rep s).property
  refine ⟨a, b, Submodule.finiteDimensional_of_le hWA, Submodule.finiteDimensional_of_le hVB,
    fun f hf => funext (ha f hf), fun f hf => funext (hb f hf), fun f x => ?_⟩
  have hshift (s : K̃) :
      (∫ k : K̃, a k * f (x * s * k) ∂measure) =
        ∫ k : K̃, v.val (k⁻¹ * s) * f (x * k) ∂measure := by
    calc
      _ = ∫ k : K̃, a (s⁻¹ * k) * f (x * k) ∂measure := by
        rw [← integral_mul_left_eq_self (fun k : K̃ => a (s⁻¹ * k) * f (x * k)) s]
        simp only [inv_mul_cancel_left, Subgroup.coe_mul, mul_assoc]
      _ = _ := by simp only [hsymm]
  change (fun s : K̃ => ∫ k : K̃, a k * f (x * s * k) ∂measure) ∈ V
  simp only [hshift]
  apply Langlands.Archimedean.InductionStages.integral_mem measure V
  · intro k
    have heq : (fun s => v.val (k⁻¹ * s) * f (x * k)) =
        f (x * k) • (fun s => v.val (k⁻¹ * s)) := by
      funext s
      exact mul_comm _ _
    rw [heq]
    exact V.smul_mem _ (hleft k v)
  · intro s
    exact ((hV v).comp (continuous_inv.mul continuous_const) |>.mul
      (f.continuous.comp (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

variable {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- The parameter twist preserves the compact profile condition, since its height factor
is constant along the compact right translates. -/
theorem hasCoverCompactProfiles_parameterTwist_iff
    (hKinf : ∀ k : K̃, π k.val ∈ K) (V : Submodule ℂ (K̃ → ℂ))
    (lam : ComplexCharacterParameter F P) (f : E → ℂ) :
    HasCoverCompactProfiles Kinf V (parameterTwist hK π f lam) ↔ HasCoverCompactProfiles Kinf V f := by
  have heq (x : E) :
      (fun k : K̃ => parameterTwist hK π f lam (x * k)) =
        hK.heightPower lam (π x) • (fun k : K̃ => f (x * k)) := by
    funext k
    unfold parameterTwist
    simp only [map_mul, IsIwasawaCompact.heightPower, hK.height_mul_right (π x) (hKinf k), Pi.smul_apply,
      smul_eq_mul, mul_comm]
  unfold HasCoverCompactProfiles
  simp_rw [heq]
  constructor
  · intro h x
    simpa only [smul_smul, inv_mul_cancel₀ (hK.heightPower_ne_zero lam (π x)), one_smul]
      using V.smul_mem (hK.heightPower lam (π x))⁻¹ (h x)
  · exact fun h x => V.smul_mem _ (h x)

end Langlands.Covering.CentralCover
