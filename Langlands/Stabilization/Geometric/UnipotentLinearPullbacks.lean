import Langlands.Stabilization.Geometric.UnipotentLinearTests
import Langlands.Stabilization.Geometric.UnipotentHaarComparison
import Langlands.Stabilization.Geometric.GlobalWeylBlocks

/-! # Stable comparison of linear families in a common presentation -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V S : Finset (Place F)} {Y : Type} [AddCommGroup Y] [Module ℂ Y]

namespace StableLeviLabel.OriginalTest

variable {a : StableLeviLabel.{0,0,0,0} F S}

/-- A fixed presentation and a linear map to its old test space. -/
def LinearFamily (s : Y → a.OriginalTest V) : Prop :=
  ∃ (p : Presentation V S) (h : p.label = a) (l : Y →ₗ[ℂ] p.T.space),
    ∀ y, s y = ⟨p,h,l y⟩

theorem LinearFamily.move {s : Y → a.OriginalTest V} (h : LinearFamily s)
    {V' : Finset (Place F)} (e : V = V') :
    LinearFamily (fun y => (s y).move e) := by
  subst V'
  exact h

theorem LinearFamily.pull {s : Y → a.OriginalTest V} (h : LinearFamily s)
    {p u : Presentation V S} (E : p.TensorChange u)
    (hs : ∀ y, (s y).data = p) :
    ∃ l : Y →ₗ[ℂ] u.T.space, ∀ y, l y =
      (show (s y).data.TensorChange u from (hs y).symm ▸ E).old.test (s y).test := by
  obtain ⟨p',e,l,he⟩ := h
  have hp : p' = p := by simpa only [he] using hs 0
  subst p'
  have eq := funext he
  subst s
  exact ⟨E.old.test.toLinearMap.comp l,fun _ => rfl⟩

theorem pull_cast {p p' u : Presentation V S} (E : p.TensorChange u) (e : p' = p) :
    (show p'.TensorChange u from e.symm ▸ E) = (by rw [e]; exact E) := by
  subst p'
  rfl

end StableLeviLabel.OriginalTest

namespace CoefficientCase.Enlargement

variable {A : CoefficientCase.{0,0,0,0} F} (U : A.Enlargement S) (hr : U.Coverage)
    (hs : U.StableTensor) (hu : A.G.toMultipleGroup.IsQuasiSplit)
    {p : A.ζ.Part S} (hp : A.ζ.IsUnipotentPart S p)
    (i : U.atLevel.StableIndices p)

theorem original_linear (l : Y →ₗ[ℂ] A.T.space) :
    StableLeviLabel.OriginalTest.LinearFamily (fun y => U.originalTest hr hs hu hp i (l y)) :=
  ⟨U.present hr hs hu hp i,rfl,l,fun _ => rfl⟩

end CoefficientCase.Enlargement

namespace CoefficientCase.StableLevel.Sources.ProductData

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {R : StableLevel A p S} {L : R.Sources} {j : WithTop R.L.Index}

theorem distinguished_linear (U : L.ProductData X ⟨j,none⟩) (r : R.Restriction)
    (hs : (R.X.atLevi j).StableTensor) (i : U.block.Index) :
    StableLeviLabel.OriginalTest.LinearFamily
      (fun f => (U.distinguished (r.terms f) hs).atTest i) := by
  simp only [Family.atTest,distinguished,Enlargement.directFamily,Restriction.testAt]
  exact ((R.X.atLevi j).original_linear U.rows hs U.quasi U.identity i
    (r.atLevi j)).move (R.places_at j)

end CoefficientCase.StableLevel.Sources.ProductData

namespace CoefficientCase.IdentityAuxiliaries.LinearTests

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (L : H.LinearTests R K)

open Sources

theorem flag_linear (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    (z : H.FlagPosition R K) (h : FlagData X z) (i : (flagBlock z h).Index) :
    StableLeviLabel.OriginalTest.LinearFamily (fun f => flagTest (L.matched f) ht hs z h i) := by
  rcases z with ⟨e,j⟩ | j
  · simp only [flagTest,matched,StableLevel.Restriction.testAt]
    exact (((K e).X.atLevi j).original_linear h.rows (StableLevel.tensor_at (ht.stable e) j)
      h.quasi ((K e).partAt_unipotent j) i (((L.aux e).atLevi j).comp (L.transfer e))).move
        ((K e).places_at j)
  · simp only [flagTest,matched,StableLevel.Restriction.testAt]
    exact ((R.X.atLevi j).original_linear h.1.rows (StableLevel.tensor_at (hs h.2) j)
      h.1.quasi (R.partAt_unipotent j) i (L.base.atLevi j)).move (R.places_at j)

end CoefficientCase.IdentityAuxiliaries.LinearTests

namespace CoefficientSystem.Resolved.StableBlock.Common

open StableLeviLabel.OriginalTest

variable {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {U B : X.StableBlock S} {P : U.Presentations V} {E : B.Presentations V}
    (C : Common P E) (i : U.Index) (s : Y → (U.label i).OriginalTest V)
    (t : Y → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ y, (s y).data = P.data i) (ht : ∀ y, (t y).data = E.data (C.change.matching.index i))

local notation "Ω" => C.target.data (C.left.change.matching.index i)

def difference (y : Y) : (Ω).T.space :=
  (C.pullRight i (t y) (ht y)).old.test (t y).test - (C.pullLeft i (s y) (hs y)).old.test (s y).test

theorem linear_difference (ls : LinearFamily s) (lt : LinearFamily t) :
    ∃ l : Y →ₗ[ℂ] (Ω).T.space, ∀ y, l y = C.difference i s t hs ht y := by
  obtain ⟨l,hl⟩ := ls.pull (C.left.tensor i) hs
  let T' : (E.data (C.change.matching.index i)).TensorChange (Ω) := by
    rw [← C.index i]
    exact C.right.tensor _
  obtain ⟨r,hr⟩ := lt.pull T' ht
  refine ⟨r - l,fun y => ?_⟩
  rw [LinearMap.sub_apply,hl,hr,pull_cast T' (ht y)]
  rfl

theorem null_of_generators (ls : LinearFamily s) (lt : LinearFamily t)
    (u : Set Y) (hu : Submodule.span ℂ u = ⊤)
    (h : ∀ y ∈ u, C.Null i (s y) (t y) (hs y) (ht y)) (y : Y) :
    C.Null i (s y) (t y) (hs y) (ht y) := by
  obtain ⟨l,hl⟩ := C.linear_difference i s t hs ht ls lt
  have he : Submodule.span ℂ u ≤ (Ω).D.stablyNull.comap l :=
    Submodule.span_le.mpr fun a ha => (show l a ∈ (Ω).D.stablyNull by rw [hl]; exact h a ha)
  change C.difference i s t hs ht y ∈ (Ω).D.stablyNull
  rw [← hl]
  exact he (hu.symm ▸ Submodule.mem_top)

theorem null_of_comparisons (ls : LinearFamily s) (lt : LinearFamily t)
    (N : (Ω).D.RegularNormalization) (H : HaarFamily (Ω).Z V) (hw : H.OnLifts N)
    (K : GeometricTests.ArchCompact (Ω).Z V) (frame : V → HaarFrame.{0}) (hζ : (Ω).ζ.IsUnitary)
    (R : Set ((Ω).ζ.RegularStableClass V)) (dense : ∀ d ∉ R, Nonempty ((Ω).D.Approximation R d))
    (u : (Ω).ζ.RegularStableClass V → Set Y) (hu : ∀ d ∈ R, Submodule.span ℂ (u d) = ⊤)
    (h : ∀ d ∈ R, ∀ y ∈ u d, C.difference i s t hs ht y ∈ H.comparisonSpan K frame hζ N d)
    (y : Y) : C.Null i (s y) (t y) (hs y) (ht y) := by
  obtain ⟨l,hl⟩ := C.linear_difference i s t hs ht ls lt
  refine HaarFamily.null_of_comparisons (K := K) (frame := frame) (hζ := hζ)
    (t := C.difference i s t hs ht y) hw dense fun d hd => ?_
  have he : Submodule.span ℂ (u d) ≤ (H.comparisonSpan K frame hζ N d).comap l := by
    refine Submodule.span_le.mpr fun a ha => ?_
    change l a ∈ H.comparisonSpan K frame hζ N d
    rw [hl]
    exact h d hd a ha
  rw [← hl]
  exact he (by rw [hu d hd]; exact Submodule.mem_top)

end CoefficientSystem.Resolved.StableBlock.Common
end Langlands.Stabilization.Geometric
