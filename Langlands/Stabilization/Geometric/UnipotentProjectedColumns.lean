import Langlands.Stabilization.Geometric.UnipotentPositionFactors
import Langlands.Stabilization.Geometric.UnipotentBlockPositions

/-! # Comparison of columns by transport at the original places -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] {S : Finset (Place F)}

namespace OriginalFactor

/-- Compare original factors using stable representatives and normalized
changes of presentation. The projected indices need not be elliptic. -/
inductive Compared : OriginalFactor F → OriginalFactor F → Prop
  | common {x y : OriginalFactor F} {t : Option (StableFactor F)}
      (hx : x.Represents t) (hy : y.Represents t) : Compared x y
  | change {x y : OriginalFactor F} {G H : GlobalKGroup F} {V : Finset (Place F)}
      {Z : GlobalCentralTorus G} {Y : GlobalCentralTorus H} {ζ : Z.Character} {ξ : Y.Character}
      {T : GeometricTests ζ V} {U : GeometricTests ξ V}
      {D : DistributionBasis ζ V T} {E : DistributionBasis ξ V U}
      (P : Descent.BasisTransport D E) (d : ↥D.Δ) (f : T.space) (g : U.space)
      (hx : x.Represents (some ⟨⟨G,Z,ζ,V,T,D⟩,f,d⟩))
      (hy : y.Represents (some ⟨⟨H,Y,ξ,V,U,E⟩,g,P.stableIndex d⟩))
      (ht : P.test f - g ∈ E.stablyNull) : Compared x y
  | symm {x y : OriginalFactor F} (h : Compared x y) : Compared y x
  | trans {x y z : OriginalFactor F} (h : Compared x y) (k : Compared y z) : Compared x z

theorem Compared.eval_eq {x y : OriginalFactor F} (h : x.Compared y) : x.eval = y.eval := by
  induction h with
  | common hx hy => exact hx.eval_eq.trans hy.eval_eq.symm
  | @change x y G H V Z Y ζ ξ T U D E P d f g hx hy ht =>
    have he : E.endoscopic (P.stableIndex d).val (P.test f - g) = 0 := (P.stableIndex d).property ht
    rw [map_sub,sub_eq_zero,P.stableIndex_eval] at he
    exact hx.eval_eq.trans (he.trans hy.eval_eq.symm)
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

end OriginalFactor

namespace CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks

variable [DecidableEq (Place F)] {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}
    {D : H.OrbitPositions R K} (B : D.Blocks L X) (q : FinitePlace F)
    {f : A.T.space} (T : H.Matched R K f)

/-- Transport on the original factors at the classified positions. For an
invisible reference index only a nonzero added flag integral needs a comparison. -/
structure Projected where
  product : ∀ (z : D.E.LeviPositions) (i : ↥(B.refData z.1).visible),
    ((B.product z).factor T.base ((B.levi z).matching.index i.val)).Compared
      ((B.refData z.1).factor T.base i.val)
  flag : ∀ (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index) (l : D.E.Label z.1.1),
    i ∈ (B.refData z.1.1).visible ∨ H.indexStable R K (B.selection.flagAt z i l) ≠ 0 →
    (Sources.flagFactor T (D.group z) (B.flag z) ((B.group z).matching.index i)).Compared
      ((B.refData z.1.1).factor T.base i)
  offProduct : ∀ a, L.base.position (L.base.parameters a) ∉ Set.range D.levi →
    Nonempty (RamifiedIntegral q (R.indexRow a).value) ∨ (T.base.indexFactor a).Represents none
  offFlag : ∀ a, L.position (L.flagParameters a) ∉ Set.range D.group →
    H.indexStable R K a = 0 ∨ (T.indexFactor a).Represents none

def projectedTests : Set A.T.space := {f | ∃ T : H.Matched R K f, Nonempty (B.Projected q T)}

variable {B q T} (J : B.Projected q T) (hp : A.ζ.IsUnipotentPart A.V p) (ht : H.TestLaws R K)

include J hp ht in
theorem Projected.product_eval (b : D.E.Class) (i : ↥(B.refData b).visible) (w : D.E.Product b) :
    (R.indexVector (B.selection.geometry.product ⟨⟨b,i⟩,w⟩)).val f =
      ((B.refData b).factor T.base i.val).eval := by
  let z : D.E.LeviPositions := ⟨b,w.2⟩
  let j : ↥(B.product z).visible := ⟨(B.levi z).matching.index i.val,(B.visibility z _).mp i.property⟩
  rw [T.base.index_eval ht.supported]
  exact (congrArg OriginalFactor.eval ((B.product z).factor_selected T.base hp j)).trans
    (J.product z i).eval_eq

include J hp ht in
theorem Projected.flag_eval (z : D.E.GroupPositions) (i : (B.refData z.1.1).block.Index)
    (l : D.E.Label z.1.1)
    (h : i ∈ (B.refData z.1.1).visible ∨ H.indexStable R K (B.selection.flagAt z i l) ≠ 0) :
    (H.flagVector R K (B.selection.flagAt z i l)).val f =
      ((B.refData z.1.1).factor T.base i).eval := by
  rw [T.index_eval ht]
  exact (congrArg OriginalFactor.eval (Sources.flagFactor_selected T L hp (D.group z) (B.flag z)
    ((B.group z).matching.index i))).trans (J.flag z i l h).eval_eq

include hp ht in
theorem projected_columns (hs : Submodule.span ℂ (B.projectedTests q) = ⊤) :
    B.selection.geometry.Columns q := by
  have ext (x y : A.D.U p) (h : ∀ (f : A.T.space) (T : H.Matched R K f),
      B.Projected q T → x.val f = y.val f) : x = y := by
    apply Subtype.ext
    apply LinearMap.ext_on hs
    rintro f ⟨T,⟨J⟩⟩
    exact h f T J
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨b,i⟩ w j
    rw [← R.repr_indexVector,← R.repr_indexVector]
    exact congrArg (fun x => (A.D.B p).repr x j) (ext _ _ fun _ _ P =>
      (P.product_eval hp ht b i w).trans (P.product_eval hp ht b i (D.E.productBase b)).symm)
  · rintro ⟨⟨b,i⟩,e⟩ ⟨l,w⟩ j
    rw [← H.repr_flagVector,← R.repr_indexVector]
    exact congrArg (fun x => (A.D.B p).repr x j) (ext _ _ fun _ _ P =>
      (P.flag_eval hp ht ⟨⟨b,e⟩,w⟩ i.val l (.inl i.property)).trans
        (P.product_eval hp ht b i (D.E.productBase b)).symm)
  · intro a ha
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hz : R.indexVector a = 0 := by
      apply ext
      intro f T P
      exact (T.base.index_eval ht.supported a).trans
        ((P.offProduct a (mt (B.selection.product_mem a).mpr ha)).resolve_left hn).eval_eq
    intro j
    rw [← R.repr_indexVector,hz,map_zero]
    rfl
  · intro a ha
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hz : H.flagVector R K a = 0 := by
      apply ext
      intro f T P
      rcases (B.selection.outside_flag a).mp ha with h | ⟨z,i,l,hi,rfl⟩
      · exact (T.index_eval ht a).trans ((P.offFlag a h).resolve_left hn).eval_eq
      · exact (P.flag_eval hp ht z i l (.inr hn)).trans
          ((B.refData z.1.1).factor_invisible T.base i hi).eval_eq
    intro j
    rw [← H.repr_flagVector,hz,map_zero]
    rfl

end CoefficientCase.IdentityAuxiliaries.OrbitPositions.Blocks
end Langlands.Stabilization.Geometric
