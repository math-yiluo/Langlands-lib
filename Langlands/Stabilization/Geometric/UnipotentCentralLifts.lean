import Langlands.Stabilization.Geometric.UnipotentRationalJordan
import Langlands.Stabilization.Geometric.UnipotentOrbitProof
import Langlands.Stabilization.Geometric.Descent.DiagonalLifts
import Langlands.Stabilization.Geometric.Descent.UnipotentIndices

/-! # Pure unipotent lifts and their full conjugacy classes -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

namespace CentralExtension

variable {F : Type u} [Field F] [CharZero F] {H G : MultipleGroup F}
    (q : CentralExtension H G) (j : H.Index)

theorem eq_of_unipotent {x y : (H.component j).points}
    (hx : (H.component j).Unipotent x) (hy : (H.component j).Unipotent y)
    (h : rationalPoints.map (q.map j) x = rationalPoints.map (q.map j) y) : x = y := by
  obtain ⟨z, hz, -⟩ := (q.componentQuotient j).same_section x y h
  have he := q.kernel.hasSemisimplePart_embed j z hy.hasSemisimplePart_one
  rw [hz, mul_one] at he
  rw [he.unique hx.hasSemisimplePart_one, one_mul] at hz
  exact hz.symm

/-- Taking the unipotent factor of any rational lift gives the same lift. -/
def unipotents : {x // (H.component j).Unipotent x} ≃
    {x // (G.component (q.index j)).Unipotent x} :=
  Equiv.ofBijective (fun x => ⟨rationalPoints.map (q.map j) x.val, x.property.map (q.map j)⟩) <| by
    constructor
    · intro x y h
      exact Subtype.ext (q.eq_of_unipotent j x.property y.property (congrArg Subtype.val h))
    · intro x
      obtain ⟨y, hy⟩ := (q.componentQuotient j).surjective x.val
      refine ⟨⟨_, (H.component j).unipotentFactor_unipotent y⟩, Subtype.ext ?_⟩
      change rationalPoints.map (q.map j) ((H.component j).unipotentFactor y) = x.val
      rw [Component.map_unipotentFactor (C := H.component j) (D := G.component (q.index j)),
        hy, Component.unipotentFactor_eq x.property.hasSemisimplePart_one, inv_one, one_mul]

theorem unipotent_isConj_iff {x y : (H.component j).points}
    (hx : (H.component j).Unipotent x) (hy : (H.component j).Unipotent y) :
    IsConj (rationalPoints.map (q.map j) x) (rationalPoints.map (q.map j) y) ↔
      IsConj x y := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    obtain ⟨u, rfl⟩ := (q.componentQuotient j).surjective g
    refine isConj_iff.mpr ⟨u, q.eq_of_unipotent j (hx.conj u) hy ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hg
  · intro h
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨rationalPoints.map (q.map j) g, by rw [map_mul, map_mul, map_inv]⟩

end CentralExtension

namespace GlobalCentralExtension

open Descent

variable {F : Type u} [Field F] [NumberField F] {H G : GlobalKGroup F}
    (q : GlobalCentralExtension H G) (S : Finset (Place F)) (i : H.Index)

private theorem conj_tuple {j k : G.Indices S} {x y : G.ComponentPoints S j}
    {x' y' : G.ComponentPoints S k} (h : j = k) (hx : HEq x x') (hy : HEq y y') :
    IsConj x' y' ↔ IsConj x y := by
  subst k
  rw [eq_of_heq hx, eq_of_heq hy]

/-- Projection detects conjugacy of diagonal unipotent tuples, including
when the local indices agree with the rational ones only after transport. -/
theorem rationalUnipotent_isConj_iff {x y : (H.component i).points}
    (hx : (H.component i).Unipotent x) (hy : (H.component i).Unipotent y) :
    IsConj (G.rationalAt S (q.index i) (rationalPoints.map (q.map i) x))
      (G.rationalAt S (q.index i) (rationalPoints.map (q.map i) y)) ↔
        IsConj (H.rationalAt S i x) (H.rationalAt S i y) := by
  refine (conj_tuple S (q.indicesAt_indices S i) (Sigma.mk.inj (q.quotientAt_eq S i x)).2
    (Sigma.mk.inj (q.quotientAt_eq S i y)).2).trans ?_
  have hv (v : S) : IsConj (q.quotientAt S i x v) (q.quotientAt S i y v) ↔
      IsConj (H.rationalAt S i x v) (H.rationalAt S i y v) :=
    (q.localExtension v.val).unipotent_isConj_iff (H.indices S i v)
      (hx.localize ((H.localization v.val).component i))
      (hy.localize ((H.localization v.val).component i))
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    choose u hu using fun v => isConj_iff.mp ((hv v).mp (isConj_iff.mpr ⟨g v, congrFun hg v⟩))
    exact isConj_iff.mpr ⟨u, funext hu⟩
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h
    exact isConj_iff.mpr ⟨q.pointsAt S (H.indices S i) g, by
      unfold quotientAt
      rw [← hg, map_mul, map_mul, map_inv]⟩

open UnipotentIndices in
/-- Projection of full classes represented by rational unipotents. -/
def unipotentIndices : ↥(UnipotentIndices H S i) ≃ ↥(UnipotentIndices G S (q.index i)) :=
  Equiv.ofBijective (fun c =>
    ⟨ConjClasses.mk (G.rationalAt S (q.index i) (rationalPoints.map (q.map i) (rep c))),
      _, (unipotent c).map (q.map i), rfl⟩) <| by
    constructor
    · intro c d h
      apply (UnipotentIndices.eq_iff c d).mpr
      exact (q.rationalUnipotent_isConj_iff S i (unipotent c) (unipotent d)).mp
        (ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h))
    · intro c
      obtain ⟨y, hy⟩ := (q.toCentralExtension.unipotents i).surjective ⟨rep c, unipotent c⟩
      have he : rationalPoints.map (q.map i) y.val = rep c := congrArg Subtype.val hy
      obtain ⟨d, hd⟩ := UnipotentIndices.covers (H := H) (S := S) (l := i) y.property
      refine ⟨d, Subtype.ext ?_⟩
      exact (ConjClasses.mk_eq_mk_iff_isConj.mpr
        ((q.rationalUnipotent_isConj_iff S i (unipotent d) y.property).mpr hd.symm)).trans
        (by rw [he, mk_rep c])

end GlobalCentralExtension

end Langlands.Stabilization.Geometric
