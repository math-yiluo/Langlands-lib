import Langlands.Stabilization.Geometric.UnipotentCellIntegrals
import Langlands.Stabilization.Geometric.Descent.UnipotentBlocks
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality

/-! # Nonzero evaluations of geometric Hecke functions -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula Filter Topology
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 650000

universe u

namespace Langlands.Stabilization.Geometric

open Descent Ordinary.RationalTest GeometricTests
attribute [local instance] Component.pointTopology component_group partTopology domainTopology
  GlobalCentralTorus.domain_group

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T} {B : Type u}

namespace GeometricTests

theorem ArchEntry.continuous {j : G.Indices S} {c : Z.domain S j → ℂ} (hc : ArchEntry c) :
    Continuous c := by
  obtain ⟨w,hw,a,n,ρ,r,s,h⟩ := hc
  let v : S := ⟨Sum.inl w,hw⟩
  let A := (G.localGroup v.val).component (j v)
  let := A.reductive.isAffineHom
  let := AlgebraicGeometry.isAffine_of_isAffineHom A.G.X.hom
  have hv : Continuous (fun x : Z.domain S j => x.val v) :=
    (continuous_apply v).comp continuous_subtype_val
  rw [funext h]
  exact (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
    ((ρ.continuous_rationalMatrix_entry r s).comp (continuous_const.mul hv))

theorem SmoothOnDomain.continuousAt {f : Z.Domain S → ℂ} (hf : SmoothOnDomain Z S f)
    (j : G.Indices S) (a : Z.domain S j) : ContinuousAt (fun x => f ⟨j,x⟩) a := by
  obtain ⟨I,hI,c,φ,hc,hφ,h⟩ := hf j a
  have hcont : Continuous (fun x => φ (fun i => c i x)) :=
    hφ.continuous.comp (continuous_pi fun i => (hc i).continuous)
  exact hcont.continuousAt.congr (h.mono fun _ he => he.symm)

/-- Pointwise density in the smooth space with the same central law and
compact support modulo the center. -/
def ApproximatesSmooth (T : GeometricTests ζ S) : Prop :=
  ∀ f : Z.Domain S → ℂ, (∀ j (x : Z.domain S j) z,
    f ⟨j, (⟨Z.embedAt S j z,T.center_mem j z⟩ : Z.domain S j) * x⟩ =
      (ζ.onPlaces S z : ℂ)⁻¹ * f ⟨j,x⟩) → SmoothOnDomain Z S f → CompactSupportMod Z S f →
    f ∈ closure (T.space : Set (Z.Domain S → ℂ))

variable (t : ∀ j, Z.domain S j)

/-- The change of origin on every component, with no compact type restriction. -/
def shiftBy (x : Z.Domain S) : Z.Domain S := ⟨x.1,t x.1 * x.2⟩

theorem continuous_shiftBy : Continuous (shiftBy t) := by
  have ht (j : G.Indices S) : Continuous (fun x : Z.domain S j => t j * x) :=
    continuous_const.mul continuous_id
  exact continuous_sigma fun j => continuous_sigmaMk.comp (ht j)

theorem SmoothOnDomain.shift {f : Z.Domain S → ℂ} (hf : SmoothOnDomain Z S f) :
    SmoothOnDomain Z S (f ∘ shiftBy t) := by
  intro j x
  obtain ⟨I,hI,c,φ,hc,hφ,h⟩ := hf j (t j * x)
  refine ⟨I,hI,fun i y => c i (t j * y),φ,?_,hφ,?_⟩
  · intro i
    obtain ⟨w,hw,a,n,ρ,r,s,he⟩ := hc i
    refine ⟨w,hw,a * (t j).val ⟨Sum.inl w,hw⟩,n,ρ,r,s,fun y => ?_⟩
    dsimp only
    rw [he, mul_assoc]
    rfl
  · have ht : Continuous (fun a : Z.domain S j => t j * a) := continuous_const.mul continuous_id
    exact (ht.tendsto x).eventually h

theorem CompactSupportMod.shift {f : Z.Domain S → ℂ} (hf : CompactSupportMod Z S f) :
    CompactSupportMod Z S (f ∘ shiftBy t) := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨shiftBy t⁻¹ '' C,hC.image (continuous_shiftBy _),?_⟩
  rintro ⟨j,x⟩ hx
  have hh : shiftBy t ⟨j,x⟩ ∈ closure (Function.support f) := by
    apply closure_mono (s := shiftBy t '' Function.support (f ∘ shiftBy t))
    · rintro _ ⟨y,hy,rfl⟩; exact hy
    exact image_closure_subset_closure_image (continuous_shiftBy t) ⟨_,hx,rfl⟩
  obtain ⟨⟨k,y⟩,hy,z,he⟩ := h _ hh
  obtain rfl : j = k := congrArg Sigma.fst he
  refine ⟨_,⟨⟨j,y⟩,hy,rfl⟩,z,?_⟩
  have he' : (t j).val * x.val = Z.embedAt S j z * y.val := eq_of_heq (Sigma.mk.inj he).2
  apply congrArg (Sigma.mk j)
  change x.val = Z.embedAt S j z * ((t j).val⁻¹ * y.val)
  rw [← mul_assoc, ← mul_inv_eq_iff_eq_mul.mp (Z.conj_embedAt j (t j).val⁻¹ z),
    mul_assoc, ← he', inv_mul_cancel_left]

include t in
theorem ApproximatesSmooth.shift (hd : T.ApproximatesSmooth) (f : T.space)
    (hs : SmoothOnDomain Z S f.val) (hk : CompactSupportMod Z S f.val) :
    f.val ∘ shiftBy t ∈ closure (T.space : Set (Z.Domain S → ℂ)) := by
  refine hd _ ?_ (hs.shift t) (hk.shift t)
  intro j x z
  let b : Z.domain S j := ⟨Z.embedAt S j z,T.center_mem j z⟩
  have he : t j * b = b * t j := Subtype.ext (mul_inv_eq_iff_eq_mul.mp (Z.conj_embedAt j (t j).val z))
  change f.val ⟨j,t j * (b * x)⟩ = _
  rw [← mul_assoc, he, mul_assoc]
  exact T.equivariant f j (t j * x) z

end GeometricTests

namespace UnipotentSeries

variable (P : UnipotentSeries D B) (hb : UnipotentBoundedStatement.{u})

include P hb in
theorem exists_component_value (i : G.Index) :
    ∃ (f : T.space) (a : Z.domain S (G.indices S i)), f.val ⟨G.indices S i,a⟩ ≠ 0 := by
  have hu : (G.component i).Unipotent 1 := by
    intro n ρ
    rw [map_one, Matrix.GeneralLinearGroup.coe_one, sub_self]
    exact ⟨1,pow_one _⟩
  obtain ⟨b,_⟩ := UnipotentIndices.covers (S := S) hu
  let R := P.componentRatios i hb
  let e := D.orbital (UnipotentIndices.orbit b ζ hb T.arch).orbitalClass
  have h : ∃ f : T.space, D.invariant e f ≠ 0 := by
    by_contra! hz
    apply (D.A e.1).ne_zero e.2
    exact Subtype.ext (LinearMap.ext hz)
  obtain ⟨f,hf⟩ := h
  refine ⟨f,?_⟩
  by_contra! hz
  have hn : OrbitalLift.value (R.measure b) f ≠ 0 := by
    rw [(R.realizes b).value_eq]
    exact mul_ne_zero (R.ratio b).ne_zero hf
  apply hn
  unfold OrbitalLift.value orbitalIntegral twistedOrbitalIntegral
  apply MeasureTheory.integral_eq_zero_of_ae
  filter_upwards with q
  exact Quotient.inductionOn q fun g => hz _

include P hb in
theorem exists_nonzero (hd : T.ApproximatesSmooth)
    (hs : ∀ f : T.space, SmoothOnDomain Z S f.val ∧ CompactSupportMod Z S f.val)
    (i : G.Index) (a : Z.domain S (G.indices S i)) :
    ∃ f : T.space, ContinuousAt (fun x => f.val ⟨G.indices S i,x⟩) a ∧
      f.val ⟨G.indices S i,a⟩ ≠ 0 := by
  obtain ⟨f,y,hy⟩ := P.exists_component_value hb i
  let j := G.indices S i
  let t : ∀ k, Z.domain S k := Function.update (fun k => (1 : Z.domain S k)) j (y * a⁻¹)
  have ht : t j * a = y := by simp [t]
  by_contra! h
  have hsub : (T.space : Set (Z.Domain S → ℂ)) ⊆ {g | g ⟨j,a⟩ = 0} := by
    intro g hg
    exact h ⟨g,hg⟩ ((hs ⟨g,hg⟩).1.continuousAt j a)
  have hclosed : IsClosed {g : Z.Domain S → ℂ | g ⟨j,a⟩ = 0} :=
    isClosed_eq (continuous_apply _) continuous_const
  have he := closure_minimal hsub hclosed (hd.shift t f (hs f).1 (hs f).2)
  change f.val ⟨j,t j * a⟩ = 0 at he
  rw [ht] at he
  exact hy he

end UnipotentSeries
end Langlands.Stabilization.Geometric
