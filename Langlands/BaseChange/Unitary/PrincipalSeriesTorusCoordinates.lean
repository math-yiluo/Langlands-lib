import Langlands.BaseChange.Unitary.SimilitudeRootSigns
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Valuation coordinates and the Weyl action for matrix tori

See `PrincipalSeriesTorusCoordinates.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart

open Langlands.Group.RelativeWeyl

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] {C : SimilitudeModel S n} {G : Type*} [Group G] [TopologicalSpace G]
  {B : PrincipalSeries.BorelData G} (M : C.MatrixChart B)

/-- The diagonal torus is commutative in a matrix chart. -/
private abbrev torusCommGroup : CommGroup ↥B.borel.M :=
  { (inferInstance : Group ↥B.borel.M) with
    mul_comm := fun t u => Subtype.ext ((Subgroup.mem_centralizer_iff.mp
      (M.model.M_le_centralizer u.property)) _ t.property) }

/-- Identify the torus modulo its level with a finite free lattice and choose a section. -/
def torusCoordinates (q : ℕ) (hq : 1 < q) : PrincipalSeries.TorusCoordinates B := by
  letI : CommGroup ↥B.borel.M := M.torusCommGroup
  let f : Additive B.borel.M →ₗ[ℤ] (C.unitary.W → Fin n → ℤ) :=
    AddMonoidHom.toIntLinearMap
      { toFun := fun t w i => C.diagonalOrd (M.incl (Additive.toMul t)) w i
        map_zero' := by
          funext w i
          change C.diagonalOrd (M.incl 1) w i = 0
          rw [map_one, C.diagonalOrd_one_apply]
        map_add' := by
          intro t u
          funext w i
          change C.diagonalOrd (M.incl (t.toMul * u.toMul)) w i = _
          rw [map_mul, C.diagonalOrd_mul_apply]
          rfl }
  let b : Σ r : ℕ, Module.Basis (Fin r) ℤ f.range := Module.basisOfFiniteTypeTorsionFree'
  let e := b.2.equivFun
  let hs := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let s := Classical.choose hs
  refine
    { rank := b.1
      q := q
      one_lt_q := hq
      valuation := (e.toLinearMap.comp f.rangeRestrict).toAddMonoidHom.toMultiplicativeRight
      uniformizer := (s.comp e.symm.toLinearMap).toAddMonoidHom.toMultiplicativeLeft
      valuation_uniformizer := ?_
      ker_valuation := ?_ }
  · intro τ
    have h := LinearMap.congr_fun (Classical.choose_spec hs) (e.symm τ.toAdd)
    change f.rangeRestrict (s (e.symm τ.toAdd)) = e.symm τ.toAdd at h
    change Multiplicative.ofAdd (e (f.rangeRestrict (s (e.symm τ.toAdd)))) = τ
    rw [h, e.apply_symm_apply, ofAdd_toAdd]
  · ext t
    rw [MonoidHom.mem_ker, M.mem_torusLevel_iff, C.mem_K_iff_diagonalOrd]
    change Multiplicative.ofAdd (e (f.rangeRestrict (Additive.ofMul t))) = 1 ↔ _
    rw [ofAdd_eq_one, ← e.map_zero, e.injective.eq_iff]
    constructor
    · intro h w i
      exact congrFun (congrFun (congrArg Subtype.val h) w) i
    · intro h
      exact Subtype.ext (funext fun w => funext (h w))

@[simp]
theorem torusCoordinates_q (q : ℕ) (hq : 1 < q) : (M.torusCoordinates q hq).q = q :=
  rfl

/-- Conjugation of the torus moves the diagonal orders along the Weyl permutation. -/
theorem diagonalOrd_torusAction (x : B.W) (t : B.borel.M) (w : C.unitary.W) (i : Fin n) :
    C.diagonalOrd (M.incl (torusAction B.borel.M x t)) w (M.model.weylPerm x w i) =
      C.diagonalOrd (M.incl t) w i := by
  rw [C.diagonalOrd_eq_ord, C.diagonalOrd_eq_ord, ← M.toHom_incl, ← M.toHom_incl,
    M.model.toHom_torusAction_apply]

variable (T : PrincipalSeries.TorusCoordinates B)

/-- Two torus elements have the same lattice valuation precisely when their orders agree. -/
theorem valuation_eq_iff_diagonalOrd_eq (t u : B.borel.M) :
    T.valuation t = T.valuation u ↔ ∀ w i, C.diagonalOrd (M.incl t) w i =
      C.diagonalOrd (M.incl u) w i := by
  constructor
  · intro h w i
    rw [← M.latticeOrd_valuation T t, ← M.latticeOrd_valuation T u, h]
  · intro h
    apply Multiplicative.toAdd.injective
    apply M.latticeOrd_injective T
    intro w i
    rw [M.latticeOrd_valuation T t, M.latticeOrd_valuation T u, h]

include M in
/-- Conjugation on the torus followed by valuation depends only on the initial valuation. -/
theorem valuation_torusAction_eq (x : B.W) {t u : B.borel.M} (h : T.valuation t = T.valuation u) :
    T.valuation (torusAction B.borel.M x t) = T.valuation (torusAction B.borel.M x u) := by
  apply (M.valuation_eq_iff_diagonalOrd_eq T _ _).mpr
  intro w i
  obtain ⟨j, rfl⟩ := (M.model.weylPerm x w).surjective i
  rw [M.diagonalOrd_torusAction, M.diagonalOrd_torusAction]
  exact (M.valuation_eq_iff_diagonalOrd_eq T t u).mp h w j

/-- Conjugation evaluated on the chosen section of the torus valuation. -/
private def latticeMap (x : B.W) : Multiplicative T.Lattice →* Multiplicative T.Lattice :=
  T.valuation.comp ((torusAction B.borel.M x).toMonoidHom.comp T.uniformizer)

include M in
private theorem latticeMap_valuation (x : B.W) (t : B.borel.M) :
    latticeMap T x (T.valuation t) = T.valuation (torusAction B.borel.M x t) :=
  M.valuation_torusAction_eq T x (T.valuation_uniformizer (T.valuation t))

include M in
private theorem latticeMap_mul (x y : B.W) (τ : Multiplicative T.Lattice) :
    latticeMap T (x * y) τ = latticeMap T x (latticeMap T y τ) := by
  change T.valuation (torusAction B.borel.M (x * y) (T.uniformizer τ)) =
    latticeMap T x (T.valuation (torusAction B.borel.M y (T.uniformizer τ)))
  rw [M.latticeMap_valuation, map_mul, MulAut.mul_apply]

private theorem latticeMap_one (τ : Multiplicative T.Lattice) : latticeMap T 1 τ = τ := by
  change T.valuation (torusAction B.borel.M 1 (T.uniformizer τ)) = τ
  rw [map_one, MulAut.one_apply, T.valuation_uniformizer]

/-- The action of the relative Weyl group on the torus valuation lattice. -/
def latticeAction : B.W →* MulAut (Multiplicative T.Lattice) where
  toFun x :=
    { toFun := latticeMap T x
      invFun := latticeMap T x⁻¹
      left_inv := fun τ => by rw [← M.latticeMap_mul, inv_mul_cancel, latticeMap_one]
      right_inv := fun τ => by rw [← M.latticeMap_mul, mul_inv_cancel, latticeMap_one]
      map_mul' := (latticeMap T x).map_mul }
  map_one' := MulEquiv.ext (latticeMap_one T)
  map_mul' x y := MulEquiv.ext (M.latticeMap_mul T x y)

/-- The torus valuation intertwines conjugation and the action on the lattice. -/
theorem latticeAction_valuation (x : B.W) (t : B.borel.M) :
    M.latticeAction T x (T.valuation t) = T.valuation (torusAction B.borel.M x t) :=
  M.latticeMap_valuation T x t

/-- The lattice action moves the orders along the corresponding Weyl permutation. -/
theorem latticeOrd_latticeAction (x : B.W) (τ : T.Lattice) (w : C.unitary.W) (i : Fin n) :
    M.latticeOrd T w (M.model.weylPerm x w i)
      (M.latticeAction T x (Multiplicative.ofAdd τ)).toAdd = M.latticeOrd T w i τ := by
  rw [show Multiplicative.ofAdd τ = T.valuation (T.atUniformizer τ) from
        (T.valuation_uniformizer _).symm,
    M.latticeAction_valuation, M.latticeOrd_valuation, M.diagonalOrd_torusAction,
    M.latticeOrd_apply]

end Langlands.BaseChange.Unitary.SimilitudeModel.MatrixChart
