import Langlands.Stabilization.Geometric.UnipotentMixedDescent
import Langlands.Stabilization.Geometric.UnipotentFlagPullbacks

/-! # Testing mixed descent on matched pure tensors -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

open GeometricTests RegularOrbit

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace HaarFamily

variable {G : GlobalKGroup F} {W : GlobalCentralTorus G} {ζ : W.Character}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

/-- Compare the two height restrictions at a single regular class. Representatives
of the two stable tests may be chosen separately for each class. -/
def MixedPair (P : HaarFamily W V) (K : ArchCompact W V) (frame : V → HaarFrame.{0})
    (hζ : ζ.IsUnitary) (N : D.RegularNormalization) (δ : ζ.RegularStableClass V)
    (s t : T.space) : Prop :=
  let E := P.measuredPlaces K frame hζ
  ∃ (f g : E.fullSpace) (J : E.JointTest f) (J' : E.JointTest g)
    (hf : E.restrictHeight f ∈ T.space) (hg : E.restrictHeight g ∈ T.space)
    (σ : Equiv.Perm ↥(N.lifts δ).represented),
    (∀ i, MixedDescent J J' T.arch δ ((N.lifts δ).pointOf i) ((N.lifts δ).pointOf (σ i))) ∧
    s - ⟨_,hf⟩ ∈ D.stablyNull ∧ t - ⟨_,hg⟩ ∈ D.stablyNull

theorem MixedPair.mem {P : HaarFamily W V} {K : ArchCompact W V} {frame : V → HaarFrame.{0}}
    {hζ : ζ.IsUnitary} {N : D.RegularNormalization} {δ : ζ.RegularStableClass V} {s t : T.space}
    (h : P.MixedPair K frame hζ N δ s t) (hw : P.OnLifts N) :
    s - t ∈ P.comparisonSpan K frame hζ N δ := by
  obtain ⟨f,g,J,J',hf,hg,σ,hσ,hs,ht⟩ := h
  exact MixedDescent.mem_comparisonSpan hw σ hσ hf hg hs ht

end HaarFamily

namespace RealizedTransfer

variable {G : Setting F} {Z : GlobalCentralTorus G.G} {ξ : Z.Character}
    {T : GeometricTests ξ V} {D : DistributionBasis ξ V T} {c : ProperClass G V}
    (R : RealizedTransfer D c)

theorem span_source_pure (onto : Function.Surjective R.src) :
    Submodule.span ℂ (Set.range (fun x : ∀ j : ↥(blocks V), R.setup.source.Local j =>
      R.src (PiTensorProduct.tprod ℂ x))) = ⊤ := by
  refine top_unique fun f hf => ?_
  clear hf
  obtain ⟨x,rfl⟩ := onto f
  induction x using PiTensorProduct.induction_on with
  | smul_tprod z x =>
    rw [map_smul]
    exact Submodule.smul_mem _ z (Submodule.subset_span ⟨x,rfl⟩)
  | add x y hx hy =>
    rw [map_add]
    exact Submodule.add_mem _ hx hy

end RealizedTransfer

namespace CoefficientSystem.Resolved.StableBlock.Common

open StableLeviLabel.OriginalTest

variable [DecidableEq (Place F)] {S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index)

local notation "Ω" => C.target.data (C.left.change.matching.index i)

variable {G : Setting F} {Z : GlobalCentralTorus G.G} {ξ : Z.Character}
    {T : GeometricTests ξ V} {D : DistributionBasis ξ V T} {c : ProperClass G V}
    (R : RealizedTransfer D c)
    (s : T.space → (U.label i).OriginalTest V)
    (t : R.tests.space → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ f, (s f).data = A.data i) (ht : ∀ g, (t g).data = E.data (C.change.matching.index i))
    (ls : LinearFamily s) (st : StableFamily R.basis.stablyNull t)
    (onto : Function.Surjective R.src)
    (N : (C.target.data (C.left.change.matching.index i)).D.RegularNormalization)
    (P : HaarFamily (C.target.data (C.left.change.matching.index i)).Z V) (hw : P.OnLifts N)
    (K : ArchCompact (C.target.data (C.left.change.matching.index i)).Z V) (frame : V → HaarFrame.{0})
    (hζ : (C.target.data (C.left.change.matching.index i)).ζ.IsUnitary)
    (Q : Set ((C.target.data (C.left.change.matching.index i)).ζ.RegularStableClass V))
    (dense : ∀ δ ∉ Q, Nonempty ((C.target.data (C.left.change.matching.index i)).D.Approximation Q δ))

include ls st onto hw dense

/-- It suffices to choose one local match per pure source and regular class.
The fixed linear section may use other representatives. -/
theorem null_of_pure_matches {L : T.space →ₗ[ℂ] R.tests.space} (hL : ∀ f, R.Match f (L f))
    (test : ∀ δ ∈ Q, ∀ (x : ∀ j : ↥(blocks V), R.setup.source.Local j),
      ∃ y : ∀ j : ↥(blocks V), R.setup.target.Local j,
      (∀ j : ↥(blocks V), R.data.matrix.family.MatchesLocal j (x j) (y j)) ∧
      let f := R.src (PiTensorProduct.tprod ℂ x)
      let g := R.tgt (PiTensorProduct.tprod ℂ y)
      (C.pullRight i (t g) (ht g)).old.test (t g).test -
        (C.pullLeft i (s f) (hs f)).old.test (s f).test ∈ P.comparisonSpan K frame hζ N δ)
    (f : T.space) (g : R.tests.space) (h : R.Match f g) :
    C.Null i (s f) (t g) (hs f) (ht g) := by
  obtain ⟨l,hl,he⟩ := C.stable_right i t ht st
  have lt : LinearFamily (fun x => t (L x)) := by
    obtain ⟨p,hp,v,hv,_⟩ := st
    exact ⟨p,hp,v.comp L,fun x => hv (L x)⟩
  have move : ∀ a b, a - b ∈ R.basis.stablyNull →
      (C.pullRight i (t a) (ht a)).old.test (t a).test -
      (C.pullRight i (t b) (ht b)).old.test (t b).test ∈ (Ω).D.stablyNull := by
    intro a b hab
    rw [← he,← he,← map_sub]
    exact hl hab
  unfold Null
  rw [← sub_add_sub_cancel _ ((C.pullRight i (t (L f)) (ht (L f))).old.test (t (L f)).test)]
  refine Submodule.add_mem _ (move g (L f) (R.match_unique h (hL f))) ?_
  refine C.null_of_comparisons i s (fun x => t (L x)) hs (fun x => ht (L x)) ls lt
    N P hw K frame hζ Q dense (fun _ => _) (fun _ _ => R.span_source_pure onto) ?_ f
  rintro δ hδ _ ⟨x,rfl⟩
  obtain ⟨y,hy,hxy⟩ := test δ hδ x
  let b := R.tgt (PiTensorProduct.tprod ℂ y)
  have hn : (Ω).D.stablyNull ≤ P.comparisonSpan K frame hζ N δ := le_sup_left
  unfold difference
  rw [← sub_add_sub_cancel _ ((C.pullRight i (t b) (ht b)).old.test (t b).test)]
  exact Submodule.add_mem _ (hn (move _ _ (R.linear_match_pure hL x y hy))) hxy

/-- With local transfer, mixed descent on locally matched pure tensors
compares all matching tests after pullback to the common presentation. -/
theorem null_of_mixed (H : R.data.matrix.LocalTransfer)
    (test : ∀ δ ∈ Q, ∀ (x : ∀ j : ↥(blocks V), R.setup.source.Local j)
      (y : ∀ j : ↥(blocks V), R.setup.target.Local j),
      (∀ j : ↥(blocks V), R.data.matrix.family.MatchesLocal j (x j) (y j)) →
      let f := R.src (PiTensorProduct.tprod ℂ x)
      let g := R.tgt (PiTensorProduct.tprod ℂ y)
      P.MixedPair K frame hζ N δ ((C.pullRight i (t g) (ht g)).old.test (t g).test)
        ((C.pullLeft i (s f) (hs f)).old.test (s f).test))
    (f : T.space) (g : R.tests.space) (h : R.Match f g) :
    C.Null i (s f) (t g) (hs f) (ht g) := by
  obtain ⟨L,hL⟩ := R.linear_match H onto
  refine C.null_of_pure_matches i R s t hs ht ls st onto N P hw K frame hζ Q dense hL ?_ f g h
  intro δ hδ x
  choose y hy using fun j : ↥(blocks V) => R.local_exists H j (x j)
  exact ⟨y,hy,(test δ hδ x y hy).mem hw⟩

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
