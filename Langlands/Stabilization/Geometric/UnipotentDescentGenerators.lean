import Langlands.Stabilization.Geometric.UnipotentNormalizedDescent
import Langlands.Stabilization.Geometric.UnipotentLinearPullbacks

/-! # Generators for comparison by normalized descent -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {W : GlobalCentralTorus G} {V : Finset (Place F)} {ζ : W.Character}
    {δ : ζ.RegularStableClass V} {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}
    {K : ArchCompact W V} {P : HaarFamily W V} {frame : V → HaarFrame.{0}}
    {hζ : ζ.IsUnitary} {N : D.RegularNormalization}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y]

namespace HaarFamily

/-- Finite linear combinations of differences from normalized descents,
with freedom to choose representatives in the stable quotient. -/
def descentSpan (P : HaarFamily W V) (K : ArchCompact W V) (frame : V → HaarFrame.{0})
    (hζ : ζ.IsUnitary) (N : D.RegularNormalization) (δ : ζ.RegularStableClass V) :
    Submodule ℂ T.space :=
  let L := P.measuredPlaces K frame hζ
  D.stablyNull ⊔ Submodule.span ℂ {t | ∃ (f g : L.fullSpace) (J : L.JointTest f)
    (J' : L.JointTest g) (hf : L.restrictHeight f ∈ T.space) (hg : L.restrictHeight g ∈ T.space)
    (σ : Equiv.Perm ↥(N.lifts δ).represented),
      (∀ i, CommonDescent J J' T.arch δ ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf (σ i))) ∧
      t = ⟨_,hf⟩ - ⟨_,hg⟩}

theorem descentSpan_le (hw : P.OnLifts N) :
    P.descentSpan K frame hζ N δ ≤ P.comparisonSpan K frame hζ N δ := by
  refine sup_le_sup_left (Submodule.span_mono ?_) _
  rintro _ ⟨f,g,J,J',hf,hg,σ,h,rfl⟩
  exact ⟨f,g,J,J',hf,hg,CommonDescent.paired hw σ h,rfl⟩

theorem sub_mem_descentSpan {f g : (P.measuredPlaces K frame hζ).fullSpace}
    {J : (P.measuredPlaces K frame hζ).JointTest f} {J' : (P.measuredPlaces K frame hζ).JointTest g}
    (σ : Equiv.Perm ↥(N.lifts δ).represented)
    (h : ∀ i, CommonDescent J J' T.arch δ ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf (σ i)))
    (hf : (P.measuredPlaces K frame hζ).restrictHeight f ∈ T.space)
    (hg : (P.measuredPlaces K frame hζ).restrictHeight g ∈ T.space)
    {s t : T.space} (hs : s - ⟨_,hf⟩ ∈ D.stablyNull) (ht : t - ⟨_,hg⟩ ∈ D.stablyNull) :
    s - t ∈ P.descentSpan K frame hζ N δ := by
  refine Submodule.mem_sup.mpr ⟨_,D.stablyNull.sub_mem hs ht,_,Submodule.subset_span
    ⟨f,g,J,J',hf,hg,σ,h,rfl⟩,?_⟩
  abel

end HaarFamily

/-- A spanning condition on the original test space for each regular class
in the chosen set. The complement is reached by weighted limits. -/
def DistributionBasis.ByDescent (D : DistributionBasis ζ V T) (d : Y → T.space) : Prop :=
  ∃ (N : D.RegularNormalization) (P : HaarFamily W V) (K : ArchCompact W V)
    (frame : V → HaarFrame.{0}) (hζ : ζ.IsUnitary) (R : Set (ζ.RegularStableClass V)),
    P.OnLifts N ∧ (∀ δ ∉ R, Nonempty (D.Approximation R δ)) ∧
    ∀ δ ∈ R, Submodule.span ℂ {y | d y ∈ P.descentSpan K frame hζ N δ} = ⊤

namespace DistributionBasis.ByDescent

variable {R : Set (ζ.RegularStableClass V)} {d : Y → T.space}

theorem of_tensors (hw : P.OnLifts N) (dense : ∀ δ ∉ R, Nonempty (D.Approximation R δ))
    {O : PlaceTests F} {S : Finset (Place F)}
    (π : O.At S →ₗ[ℂ] Y) (onto : Function.Surjective π)
    (h : ∀ δ ∈ R, ∀ x : ∀ i : ↥(blocks S), O.Local i,
      d (π (PiTensorProduct.tprod ℂ x)) ∈ P.descentSpan K frame hζ N δ) : D.ByDescent d := by
  refine ⟨N,P,K,frame,hζ,R,hw,dense,fun δ hδ => top_unique ?_⟩
  intro y hy
  clear hy
  obtain ⟨x,rfl⟩ := onto y
  induction x using PiTensorProduct.induction_on with
  | smul_tprod z x =>
    rw [map_smul]
    exact Submodule.smul_mem _ z (Submodule.subset_span (h δ hδ x))
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- Test the two maps on a pure pair, even when the fixed linear choice
of transfer takes the source tensor to a different representative. -/
theorem of_transfer {S : Setting F} {Z : GlobalCentralTorus S.G} {ξ : Z.Character}
    {B : Finset (Place F)} {U : GeometricTests ξ B} {E : DistributionBasis ξ B U}
    {c : ProperClass S B} (A : RealizedTransfer E c) {b : U.space → T.space}
    (hw : P.OnLifts N) (dense : ∀ δ ∉ R, Nonempty (D.Approximation R δ))
    (H : A.data.matrix.LocalTransfer) (hs : Function.Surjective A.src)
    {L : U.space →ₗ[ℂ] A.tests.space} (hL : ∀ f, A.Match f (L f))
    (l : A.tests.space →ₗ[ℂ] T.space) (r : U.space → T.space)
    (hl : A.basis.stablyNull ≤ D.stablyNull.comap l)
    (hb : ∀ f, b f = l (L f) - r f)
    (h : ∀ δ ∈ R, ∀ (x : ∀ i : ↥(blocks B), A.setup.source.Local i)
      (y : ∀ i : ↥(blocks B), A.setup.target.Local i),
      (∀ i : ↥(blocks B), A.data.matrix.family.MatchesLocal i (x i) (y i)) →
      l (A.tgt (PiTensorProduct.tprod ℂ y)) - r (A.src (PiTensorProduct.tprod ℂ x)) ∈
        P.descentSpan K frame hζ N δ) : D.ByDescent b := by
  refine of_tensors (K := K) (frame := frame) (hζ := hζ) (O := A.setup.source)
    (S := B) hw dense A.src hs ?_
  intro δ hδ x
  choose y hy using fun i : ↥(blocks B) => A.local_exists H i (x i)
  have he : l (L (A.src (PiTensorProduct.tprod ℂ x))) - l (A.tgt (PiTensorProduct.tprod ℂ y)) ∈
      D.stablyNull := by
    rw [← map_sub]
    exact hl (A.linear_match_pure hL x y hy)
  have hn : D.stablyNull ≤ P.descentSpan K frame hζ N δ := le_sup_left
  rw [hb,← sub_add_sub_cancel _ (l (A.tgt (PiTensorProduct.tprod ℂ y)))]
  exact Submodule.add_mem _ (hn he) (h δ hδ x y hy)

end DistributionBasis.ByDescent

namespace CoefficientSystem.Resolved.StableBlock.Common

open StableLeviLabel.OriginalTest

variable [DecidableEq (Place F)] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index) (s : Y → (U.label i).OriginalTest V)
    (t : Y → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ y, (s y).data = A.data i) (ht : ∀ y, (t y).data = E.data (C.change.matching.index i))

theorem null_of_descent (ls : LinearFamily s) (lt : LinearFamily t)
    (h : (C.target.data (C.left.change.matching.index i)).D.ByDescent (C.difference i s t hs ht))
    (y : Y) : C.Null i (s y) (t y) (hs y) (ht y) := by
  obtain ⟨N,P,K,frame,hζ,R,hw,dense,span⟩ := h
  exact C.null_of_comparisons i s t hs ht ls lt N P hw K frame hζ R dense _ span
    (fun _ _ _ ha => HaarFamily.descentSpan_le hw ha) y

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
