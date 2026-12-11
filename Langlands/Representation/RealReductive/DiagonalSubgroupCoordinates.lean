import Langlands.Representation.RealReductive.DiagonalSubgroupMonomials
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Separation.Connected

/-! # Character coordinates for a connected diagonal subgroup -/

set_option autoImplicit false

noncomputable section

open Multiplicative

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι]

/-- The monomial relations of a connected diagonal subgroup are saturated. -/
theorem mem_diagonalRelations_of_zsmul_mem {H : Subgroup (ι → ℂˣ)}
    (hH : IsPreconnected (H : Set (ι → ℂˣ))) {a : ι → ℤ} {n : ℤ} (hn : n ≠ 0)
    (ha : n • a ∈ diagonalRelations H) : a ∈ diagonalRelations H := by
  intro z hz
  let e (x : ι → ℂˣ) := dualTorusEvaluation x (ofAdd a)
  have he : Continuous e :=
    continuous_finsetProd Finset.univ fun i _ => (continuous_apply i).zpow (a i)
  have hroot (x : ι → ℂˣ) (hx : x ∈ H) : e x ∈ rootsOfUnity n.natAbs ℂ := by
    rw [mem_rootsOfUnity, pow_natAbs_eq_one]
    have h := ha x hx
    rw [ofAdd_zsmul, map_zpow] at h
    exact h
  have : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr hn⟩
  have : Finite (rootsOfUnity n.natAbs ℂ) :=
    Finite.of_equiv _ (rootsOfUnityEquivNthRoots (R := ℂ) (k := n.natAbs)).symm
  have hfinite : (e '' (H : Set (ι → ℂˣ))).Finite :=
    (Set.toFinite (rootsOfUnity n.natAbs ℂ : Set ℂˣ)).subset fun _ ⟨x, hx, h⟩ =>
      h ▸ hroot x hx
  have hs : (e '' (H : Set (ι → ℂˣ))).Subsingleton :=
    Set.not_nontrivial_iff.mp fun h => (hH.image e he.continuousOn).infinite_of_nontrivial h hfinite
  have h := hs ⟨z, hz, rfl⟩ ⟨1, H.one_mem, rfl⟩
  simpa [e, dualTorusEvaluation] using h

local notation "L" H => (ι → ℤ) ⧸ diagonalRelations H

/-- The quotient of the exponent lattice by the relations of a connected
diagonal subgroup is torsion-free. -/
theorem diagonalRelations_quotient_isTorsionFree {H : Subgroup (ι → ℂˣ)}
    (hH : IsPreconnected (H : Set (ι → ℂˣ))) : Module.IsTorsionFree ℤ (L H) := by
  refine Module.IsTorsionFree.of_smul_eq_zero fun n x hx => or_iff_not_imp_left.mpr fun hn => ?_
  obtain ⟨a, rfl⟩ := (diagonalRelations H).mkQ_surjective x
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  exact (Submodule.Quotient.mk_eq_zero _).2 (mem_diagonalRelations_of_zsmul_mem hH hn hx)

private def latticeEvalLinear (z : ι → ℂˣ) : (ι → ℤ) →ₗ[ℤ] Additive ℂˣ :=
  (MonoidHom.toAdditive (dualTorusEvaluation z)).toIntLinearMap

private theorem latticeEvalLinear_basisFun [DecidableEq ι] (z : ι → ℂˣ) (i : ι) :
    latticeEvalLinear z (Pi.basisFun ℤ ι i) = Additive.ofMul (z i) := by
  change Additive.ofMul (dualTorusEvaluation z (ofAdd (Pi.basisFun ℤ ι i))) = _
  congr 1
  simp [dualTorusEvaluation, Pi.basisFun_apply, Pi.single_apply, Finset.prod_ite_eq']

variable {κ : Type*} [Fintype κ] [DecidableEq ι]

/-- A basis of the character quotient gives a monomial parametrization of
the diagonal subgroup. The exponents in each coordinate are the basis
coordinates of the image of the corresponding standard character. -/
def diagonalSubgroupParam (H : Subgroup (ι → ℂˣ)) (b : Module.Basis κ ℤ (L H)) :
    (κ → ℂˣ) →* (ι → ℂˣ) where
  toFun t i := dualTorusEvaluation t (ofAdd (b.equivFun ((diagonalRelations H).mkQ
    (Pi.basisFun ℤ ι i))))
  map_one' := funext fun _ => by simp [dualTorusEvaluation]
  map_mul' x y := funext fun _ => by simp [dualTorusEvaluation, mul_zpow, Finset.prod_mul_distrib]

private theorem latticeEvalLinear_param (H : Subgroup (ι → ℂˣ))
    (b : Module.Basis κ ℤ (L H)) (t : κ → ℂˣ) :
    latticeEvalLinear (diagonalSubgroupParam H b t) =
      ((latticeEvalLinear t).comp b.equivFun.toLinearMap).comp (diagonalRelations H).mkQ := by
  apply (Pi.basisFun ℤ ι).ext
  intro i
  rw [latticeEvalLinear_basisFun]
  rfl

omit [DecidableEq ι] in
private theorem basisEquivFun_apply_basis [DecidableEq κ] (H : Subgroup (ι → ℂˣ))
    (b : Module.Basis κ ℤ (L H)) (i : κ) : b.equivFun (b i) = Pi.basisFun ℤ κ i := by
  ext j
  simp [Module.Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]

theorem diagonalSubgroupParam_evaluation (H : Subgroup (ι → ℂˣ))
    (b : Module.Basis κ ℤ (L H)) (t : κ → ℂˣ) (a : ι → ℤ) :
    dualTorusEvaluation (diagonalSubgroupParam H b t) (ofAdd a) =
      dualTorusEvaluation t (ofAdd (b.equivFun ((diagonalRelations H).mkQ a))) :=
  congrArg Additive.toMul (DFunLike.congr_fun (latticeEvalLinear_param H b t) a)

/-- A monomial lifting a basis character recovers its parameter coordinate. -/
theorem diagonalSubgroupParam_coordinate [DecidableEq κ] (H : Subgroup (ι → ℂˣ))
    (b : Module.Basis κ ℤ (L H)) {a : ι → ℤ} {i : κ} (ha : (diagonalRelations H).mkQ a = b i)
    (t : κ → ℂˣ) :
    dualTorusEvaluation (diagonalSubgroupParam H b t) (ofAdd a) = t i := by
  rw [diagonalSubgroupParam_evaluation, ha, basisEquivFun_apply_basis]
  exact congrArg Additive.toMul (latticeEvalLinear_basisFun t i)

theorem diagonalSubgroupParam_range (H : Subgroup (ι → ℂˣ))
    (hrel : ∀ z, z ∈ H ↔ ∀ a ∈ diagonalRelations H, dualTorusEvaluation z (ofAdd a) = 1)
    (b : Module.Basis κ ℤ (L H)) :
    (diagonalSubgroupParam H b).range = H := by
  classical
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine (hrel _).2 fun a ha => ?_
    rw [diagonalSubgroupParam_evaluation,
      show (diagonalRelations H).mkQ a = 0 from (Submodule.Quotient.mk_eq_zero _).2 ha,
      map_zero, ofAdd_zero, map_one]
  · intro hz
    let f : (L H) →ₗ[ℤ] Additive ℂˣ := (diagonalRelations H).liftQ (latticeEvalLinear z) (by
      intro a ha
      exact (hrel z).mp hz a ha)
    let t (i : κ) := (f (b i)).toMul
    have hlin : (latticeEvalLinear t).comp b.equivFun.toLinearMap = f := by
      refine b.ext fun i => ?_
      change latticeEvalLinear t (b.equivFun (b i)) = f (b i)
      rw [basisEquivFun_apply_basis, latticeEvalLinear_basisFun]
      rfl
    refine ⟨t, funext fun i => ?_⟩
    have he := DFunLike.congr_fun (latticeEvalLinear_param H b t) (Pi.basisFun ℤ ι i)
    rw [latticeEvalLinear_basisFun, hlin] at he
    change Additive.ofMul (diagonalSubgroupParam H b t i) =
      latticeEvalLinear z (Pi.basisFun ℤ ι i) at he
    rw [latticeEvalLinear_basisFun] at he
    exact congrArg Additive.toMul he

/-- A connected diagonal subgroup recovered by its monomial relations has
coordinates in a finite product of complex unit groups. Both the parametrization
and its inverse are given by integral monomials. -/
theorem exists_diagonalSubgroupCoordinates (H : Subgroup (ι → ℂˣ))
    (hH : IsPreconnected (H : Set (ι → ℂˣ)))
    (hrel : ∀ z, z ∈ H ↔ ∀ a ∈ diagonalRelations H, dualTorusEvaluation z (ofAdd a) = 1) :
    ∃ (r : ℕ) (C : (Fin r → ℂˣ) →* (ι → ℂˣ)) (lift : Fin r → (ι → ℤ))
      (weights : ι → Fin r → ℤ),
      Function.Injective C ∧ C.range = H ∧
      (∀ t i, dualTorusEvaluation (C t) (ofAdd (lift i)) = t i) ∧
      ∀ t i, C t i = dualTorusEvaluation t (ofAdd (weights i)) := by
  classical
  have := diagonalRelations_quotient_isTorsionFree hH
  let b := Module.finBasis ℤ (L H)
  choose lift hlift using fun i => (diagonalRelations H).mkQ_surjective (b i)
  let weights i := b.equivFun ((diagonalRelations H).mkQ (Pi.basisFun ℤ ι i))
  refine ⟨_, diagonalSubgroupParam H b, lift, weights, ?_, diagonalSubgroupParam_range H hrel b,
    fun t i => diagonalSubgroupParam_coordinate H b (hlift i) t, fun _ _ => rfl⟩
  intro t u htu
  funext i
  rw [← diagonalSubgroupParam_coordinate H b (hlift i) t, htu,
    diagonalSubgroupParam_coordinate H b (hlift i) u]

end Langlands.RealReductive
