import Langlands.AbelianScheme.ComplexPeriodTorsion
import Langlands.AbelianScheme.Tate.Scalars
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The profinite completion of the period lattice -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.AbelianScheme

open GroupScheme Global

local notation "P" => (fun _ : ℕ => True)
local notation "ZR" => ProfiniteIntegerRing

namespace ComplexExponential

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A)

/-- The diagonal map from the period lattice to actual full Tate torsion. -/
def periodTateMap : u.periodLattice →ₗ[ℤ] GroupScheme.Tate.Full A.toGrp complexTest :=
  (GroupScheme.Tate.lift A.toGrp complexTest P (fun n => u.periodTorsionMap n.val n.property.1)
    (fun n m h => u.transition_periodTorsionMap n.property.1 m.property.1 h)).toIntLinearMap

@[simp]
theorem evaluation_periodTateMap (n : GroupScheme.Tate.Index P) (v : u.periodLattice) :
    GroupScheme.Tate.evaluation A.toGrp complexTest P n (u.periodTateMap v) =
      u.periodTorsionMap n.val n.property.1 v := rfl

/-- The diagonal period map extended to the full profinite integers. -/
def integralPeriodMap : ZR ⊗[ℤ] u.periodLattice →ₗ[ZR] GroupScheme.Tate.Full A.toGrp complexTest :=
  u.periodTateMap.liftBaseChange ZR

private def residueCoordinates {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ u.periodLattice)
    (n : GroupScheme.Tate.Index P) : (ι → ZMod n.val) →ₗ[ZMod n.val] GroupScheme.Tate.Level A.toGrp complexTest n.val :=
  Fintype.linearCombination _ (fun i => u.periodTorsionMap n.val n.property.1 (b i))

private theorem residueCoordinates_intCast {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ u.periodLattice) (n : GroupScheme.Tate.Index P) (s : ι → ℤ) :
    u.residueCoordinates b n (fun i => (s i : ZMod n.val)) =
      u.periodTorsionMap n.val n.property.1 (b.equivFun.symm s) := by
  rw [Module.Basis.equivFun_symm_apply, map_sum]
  simp only [residueCoordinates, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul,
    map_zsmul]

private theorem residueCoordinates_bijective {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ u.periodLattice) (n : GroupScheme.Tate.Index P) :
    Function.Bijective (u.residueCoordinates b n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    choose s hs using fun i => ZMod.intCast_surjective (x i)
    rw [← show (fun i => (s i : ZMod n.val)) = x from funext hs,
      residueCoordinates_intCast] at hx
    obtain ⟨w, hw⟩ := (u.periodTorsionMap_eq_zero_iff n.val n.property.1 _).mp hx
    have hs' : n.val • b.equivFun w = s := by rw [← map_nsmul, hw, b.equivFun.apply_symm_apply]
    funext i
    rw [← hs i, ← congrFun hs' i]
    change ((n.val • b.equivFun w i : ℤ) : ZMod n.val) = 0
    simp
  · intro x
    obtain ⟨v, rfl⟩ := u.periodTorsionMap_surjective n.val n.property.1 x
    exact ⟨fun i => (b.equivFun v i : ZMod n.val), by
      rw [residueCoordinates_intCast, LinearEquiv.symm_apply_apply]⟩

private theorem residueCoordinates_transition {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ u.periodLattice) (n m : GroupScheme.Tate.Index P) (h : n.val ∣ m.val)
    (a : ι → ZMod m.val) :
    GroupScheme.Tate.transition A.toGrp complexTest h (u.residueCoordinates b m a) =
      u.residueCoordinates b n (fun i => ZMod.castHom h _ (a i)) := by
  choose s hs using fun i => ZMod.intCast_surjective (a i)
  rw [← show (fun i => (s i : ZMod m.val)) = a from funext hs]
  simp only [map_intCast, residueCoordinates_intCast]
  exact u.transition_periodTorsionMap n.property.1 m.property.1 h _

private theorem evaluation_integralPeriodMap {ι : Type} [Fintype ι]
    (b : Module.Basis ι ℤ u.periodLattice) (n : GroupScheme.Tate.Index P) (v : ZR ⊗[ℤ] u.periodLattice) :
    GroupScheme.Tate.evaluation A.toGrp complexTest P n (u.integralPeriodMap v) =
      u.residueCoordinates b n (fun i => GroupScheme.Tate.fullReduction P n ((b.baseChange ZR).equivFun v i)) := by
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [integralPeriodMap, LinearMap.liftBaseChange_tmul, GroupScheme.Tate.evaluation_full_smul,
      evaluation_periodTateMap, Module.Basis.equivFun_apply, Module.Basis.baseChange_repr_tmul]
    have h (z : ℤ) : GroupScheme.Tate.fullReduction P n (z • a) = (z : ZMod n.val) * GroupScheme.Tate.fullReduction P n a := by
      rw [zsmul_eq_mul, map_mul, map_intCast]
    simp only [h, mul_comm _ (GroupScheme.Tate.fullReduction P n a)]
    change GroupScheme.Tate.fullReduction P n a • u.periodTorsionMap n.val n.property.1 v =
      u.residueCoordinates b n (GroupScheme.Tate.fullReduction P n a • (fun i => (b.repr v i : ZMod n.val)))
    rw [map_smul, residueCoordinates_intCast]
    simp
  | add v w hv hw =>
    simp only [map_add, hv, hw, Pi.add_apply]
    rw [← map_add]
    rfl

private theorem integralPeriodMap_bijective : Function.Bijective u.integralPeriodMap := by
  let b := Module.finBasis ℤ u.periodLattice
  constructor
  · intro v w h
    apply (b.baseChange ZR).equivFun.injective
    funext i
    apply ResidueLimit.ext
    intro n
    let j : GroupScheme.Tate.Index P := ⟨n.val, n.property, trivial⟩
    have h' := congrArg (GroupScheme.Tate.evaluation A.toGrp complexTest P j) h
    rw [evaluation_integralPeriodMap u b j v, evaluation_integralPeriodMap u b j w] at h'
    exact congrFun ((u.residueCoordinates_bijective b j).1 h') i
  · intro x
    let c (n : GroupScheme.Tate.Index P) := LinearEquiv.ofBijective (u.residueCoordinates b n)
      (u.residueCoordinates_bijective b n)
    let r (i : Fin (Module.finrank ℤ u.periodLattice)) : ZR :=
      ⟨fun n => (c ⟨n.val, n.property, trivial⟩).symm
          (GroupScheme.Tate.evaluation A.toGrp complexTest P ⟨n.val, n.property, trivial⟩ x) i, by
        intro n m h
        let j : GroupScheme.Tate.Index P := ⟨n.val, n.property, trivial⟩
        let k : GroupScheme.Tate.Index P := ⟨m.val, m.property, trivial⟩
        have h' := u.residueCoordinates_transition b j k h
          ((c k).symm (GroupScheme.Tate.evaluation A.toGrp complexTest P k x))
        change GroupScheme.Tate.transition A.toGrp complexTest h
          (c k ((c k).symm (GroupScheme.Tate.evaluation A.toGrp complexTest P k x))) = _ at h'
        rw [LinearEquiv.apply_symm_apply,
          GroupScheme.Tate.evaluation_transition A.toGrp complexTest P j k h x] at h'
        have he : c j (fun i => ZMod.castHom h _
              ((c k).symm (GroupScheme.Tate.evaluation A.toGrp complexTest P k x) i)) =
            c j ((c j).symm (GroupScheme.Tate.evaluation A.toGrp complexTest P j x)) := by
          rw [LinearEquiv.apply_symm_apply]
          exact h'.symm
        exact congrFun ((c j).injective he) i⟩
    refine ⟨(b.baseChange ZR).equivFun.symm r, Subtype.ext (funext fun n => ?_)⟩
    change GroupScheme.Tate.evaluation A.toGrp complexTest P n
      (u.integralPeriodMap ((b.baseChange ZR).equivFun.symm r)) =
        GroupScheme.Tate.evaluation A.toGrp complexTest P n x
    rw [evaluation_integralPeriodMap u b n, LinearEquiv.apply_symm_apply]
    exact (c n).apply_symm_apply _

/-- The full integral Tate module is the scalar extension of the actual period lattice. -/
def integralPeriodEquiv : ZR ⊗[ℤ] u.periodLattice ≃ₗ[ZR] GroupScheme.Tate.Full A.toGrp complexTest :=
  LinearEquiv.ofBijective u.integralPeriodMap u.integralPeriodMap_bijective

@[simp]
theorem integralPeriodEquiv_tmul (a : ZR) (v : u.periodLattice) :
    u.integralPeriodEquiv (a ⊗ₜ[ℤ] v) = a • u.periodTateMap v := rfl

end ComplexExponential

namespace ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {A B : AbelianScheme ComplexBase}

/-- The diagonal period map commutes with the integral Tate map of a homomorphism. -/
theorem periodTateMap_naturality (f : A ⟶ B) (v : (u.obj A).periodLattice) :
    GroupScheme.Tate.map complexTest P (groupHom f) ((u.obj A).periodTateMap v) =
      (u.obj B).periodTateMap (u.periodMap f v) := by
  apply Subtype.ext
  funext n
  change GroupScheme.Tate.evaluation B.toGrp complexTest P n
    (GroupScheme.Tate.map complexTest P (groupHom f) ((u.obj A).periodTateMap v)) =
      GroupScheme.Tate.evaluation B.toGrp complexTest P n ((u.obj B).periodTateMap (u.periodMap f v))
  rw [GroupScheme.Tate.evaluation_map, ComplexExponential.evaluation_periodTateMap,
    ComplexExponential.evaluation_periodTateMap, u.periodTorsionMap_naturality]

/-- The period comparison commutes with the integral Tate map induced by a homomorphism. -/
theorem integralPeriodEquiv_naturality (f : A ⟶ B) (v : ZR ⊗[ℤ] (u.obj A).periodLattice) :
    GroupScheme.Tate.fullLinearMap complexTest P (groupHom f) ((u.obj A).integralPeriodEquiv v) =
      (u.obj B).integralPeriodEquiv ((u.periodMap f).baseChange ZR v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a v =>
    simp only [LinearMap.baseChange_tmul, ComplexExponential.integralPeriodEquiv_tmul, map_smul]
    exact congrArg (a • ·) (u.periodTateMap_naturality f v)
  | add v w hv hw => simp only [map_add, hv, hw]

end ComplexExponentialSystem
end Langlands.AbelianScheme
