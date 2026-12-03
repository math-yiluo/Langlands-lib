import Langlands.AbelianScheme.ComplexExponentialStatement
import Langlands.AbelianScheme.Tate.FullSeparation

/-! # The finite-level comparison from the period lattice to Tate torsion -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The actual identity test over the complex base. -/
abbrev complexTest : Over ComplexBase := Over.mk (𝟙 ComplexBase)

/-- The full period lattice in the chosen coordinates of the algebraic Lie space. -/
abbrev ComplexExponential.periodLattice {A : AbelianScheme ComplexBase}
    (u : ComplexExponential A) : Submodule ℤ (Fin u.dimension → ℂ) :=
  u.exp.ker.toIntSubmodule

namespace ComplexExponential

variable {A : AbelianScheme ComplexBase} (u : ComplexExponential A)

private theorem nsmul_inv_nat_smul (n : ℕ) (hn : 0 < n) (x : Fin u.dimension → ℂ) :
    n • ((n : ℂ)⁻¹ • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    one_smul]

private theorem inv_nat_smul_nsmul (n : ℕ) (hn : 0 < n) (x : Fin u.dimension → ℂ) :
    (n : ℂ)⁻¹ • (n • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'),
    one_smul]

/-- At level `n`, send a period `v` to the actual section `exp(v/n)`. -/
def periodTorsionMap (n : ℕ) (hn : 0 < n) :
    u.periodLattice →+ Tate.Level A.toGrp complexTest n where
  toFun v := Additive.ofMul ⟨(u.exp ((n : ℂ)⁻¹ • (v : Fin u.dimension → ℂ))).toMul,
    (Tate.mem_levelGroup A.toGrp complexTest n _).mpr (by
      change n • u.exp ((n : ℂ)⁻¹ • (v : Fin u.dimension → ℂ)) = (0 : ComplexPoints A)
      rw [← map_nsmul, nsmul_inv_nat_smul u n hn]
      exact v.property)⟩
  map_zero' := by
    apply Tate.toSection_injective A.toGrp complexTest n
    change u.exp ((n : ℂ)⁻¹ • (0 : Fin u.dimension → ℂ)) = 0
    rw [smul_zero, map_zero]
  map_add' v w := by
    apply Tate.toSection_injective A.toGrp complexTest n
    change u.exp ((n : ℂ)⁻¹ • ((v : Fin u.dimension → ℂ) + w)) =
      u.exp ((n : ℂ)⁻¹ • (v : Fin u.dimension → ℂ)) +
        u.exp ((n : ℂ)⁻¹ • (w : Fin u.dimension → ℂ))
    rw [smul_add, map_add]

@[simp]
theorem toSection_periodTorsionMap (n : ℕ) (hn : 0 < n) (v : u.periodLattice) :
    Tate.toSection A.toGrp complexTest n (u.periodTorsionMap n hn v) =
      u.exp ((n : ℂ)⁻¹ • (v : Fin u.dimension → ℂ)) := rfl

/-- Every actual torsion point lifts to a period after multiplication by `n`
in the universal cover. -/
theorem periodTorsionMap_surjective (n : ℕ) (hn : 0 < n) :
    Function.Surjective (u.periodTorsionMap n hn) := by
  let : TopologicalSpace (ComplexPoints A) := complexPointTopology A
  intro x
  obtain ⟨v, hv⟩ := u.quotient.surjective (Tate.toSection A.toGrp complexTest n x)
  have hvn : u.exp (n • v) = 0 := by
    rw [map_nsmul, hv]
    exact (Tate.mem_levelGroup A.toGrp complexTest n x.toMul.val).mp x.toMul.property
  refine ⟨⟨n • v, hvn⟩, Tate.toSection_injective A.toGrp complexTest n ?_⟩
  rw [toSection_periodTorsionMap]
  change u.exp ((n : ℂ)⁻¹ • (n • v)) = _
  rw [inv_nat_smul_nsmul u n hn, hv]

/-- The kernel is exactly `n` times the period lattice. -/
theorem periodTorsionMap_eq_zero_iff (n : ℕ) (hn : 0 < n) (v : u.periodLattice) :
    u.periodTorsionMap n hn v = 0 ↔ ∃ w : u.periodLattice, n • w = v := by
  constructor
  · intro h
    have hv : u.exp ((n : ℂ)⁻¹ • (v : Fin u.dimension → ℂ)) = 0 := by
      rw [← toSection_periodTorsionMap u n hn v, h, map_zero]
    refine ⟨⟨_, hv⟩, Subtype.ext ?_⟩
    exact nsmul_inv_nat_smul u n hn v
  · rintro ⟨w, rfl⟩
    apply Tate.toSection_injective A.toGrp complexTest n
    rw [toSection_periodTorsionMap, map_zero]
    change u.exp ((n : ℂ)⁻¹ • (n • (w : Fin u.dimension → ℂ))) = 0
    rw [inv_nat_smul_nsmul u n hn]
    exact w.property

/-- Divisibility transitions on the actual torsion levels agree with the
maps defined by the periods. -/
theorem transition_periodTorsionMap {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h : n ∣ m)
    (v : u.periodLattice) :
    Tate.transition A.toGrp complexTest h (u.periodTorsionMap m hm v) =
      u.periodTorsionMap n hn v := by
  apply Tate.toSection_injective A.toGrp complexTest n
  rw [Tate.toSection_transition, toSection_periodTorsionMap, toSection_periodTorsionMap,
    ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hc : ((m / n : ℕ) : ℂ) * (n : ℂ) = (m : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel h
  have hd : ((m / n : ℕ) : ℂ) * (m : ℂ)⁻¹ = (n : ℂ)⁻¹ := calc
    _ = ((m / n : ℕ) : ℂ) / (m : ℂ) := (div_eq_mul_inv _ _).symm
    _ = 1 / (n : ℂ) :=
      (div_eq_div_iff (Nat.cast_ne_zero.mpr hm.ne') (Nat.cast_ne_zero.mpr hn.ne')).mpr
        (by rw [hc, one_mul])
    _ = _ := one_div _
  rw [hd]

end ComplexExponential

namespace ComplexExponentialSystem

variable (u : ComplexExponentialSystem) {A B : AbelianScheme ComplexBase}

/-- The actual Lie differential in the chosen coordinates. -/
def coordinateDifferential (f : A ⟶ B) :
    (Fin (u.obj A).dimension → ℂ) →ₗ[ℂ] (Fin (u.obj B).dimension → ℂ) :=
  (u.obj B).coordinates.symm.toLinearMap.comp
    ((complexLieFunctor.map f).hom.comp (u.obj A).coordinates.toLinearMap)

/-- The Lie differential restricts to the actual period lattices by
naturality of the exponential. -/
def periodMap (f : A ⟶ B) : (u.obj A).periodLattice →ₗ[ℤ] (u.obj B).periodLattice :=
  (((u.coordinateDifferential f).restrictScalars ℤ).comp
    (u.obj A).periodLattice.subtype).codRestrict (u.obj B).periodLattice (fun v => by
      change (u.obj B).exp ((u.obj B).coordinates.symm ((complexLieFunctor.map f).hom
        ((u.obj A).coordinates v))) = 0
      rw [u.naturality, show (u.obj A).exp v = 0 from v.property, map_zero])

/-- The finite period comparison commutes with the Tate map of the same
abelian-scheme homomorphism. -/
theorem periodTorsionMap_naturality (f : A ⟶ B) (n : ℕ) (hn : 0 < n)
    (v : (u.obj A).periodLattice) :
    Tate.levelMap complexTest (groupHom f) n ((u.obj A).periodTorsionMap n hn v) =
      (u.obj B).periodTorsionMap n hn (u.periodMap f v) := by
  apply Tate.toSection_injective B.toGrp complexTest n
  change complexPointMap f ((u.obj A).exp ((n : ℂ)⁻¹ •
    (v : Fin (u.obj A).dimension → ℂ))) =
      (u.obj B).exp ((n : ℂ)⁻¹ • u.coordinateDifferential f v)
  rw [← u.naturality]
  exact congrArg (u.obj B).exp ((u.coordinateDifferential f).map_smul _ _)

end ComplexExponentialSystem
end Langlands.AbelianScheme
