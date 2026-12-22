import Langlands.Endoscopy.Rigid.LiftLevel
import Langlands.GroupScheme.Rational.FiniteQuotientCompactness

/-! # The restriction to `u` of a Kaletha family is determined by `Ȳ_{+,tor}` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- A field carrying a local invariant in the sense of `IsLocalInvariant` has characteristic
zero. -/
theorem IsLocalInvariant.charZero [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (h : IsLocalInvariant F K inv) : CharZero F := by
  cases h with
  | nonarchimedean v t hF h0 => exact h0
  | archimedean hF =>
    rcases hF with hR | hC
    · obtain ⟨e⟩ := hR
      exact e.toRingHom.charZero
    · obtain ⟨e⟩ := hC
      exact e.toRingHom.charZero

/-- For a valid object `[Z → S]`, the group `Z(K)` is finite. -/
theorem finite_pointSubgroup (X : TorusObject F) (hX : X.IsValid K) :
    Finite (pointSubgroup K X.z) := by
  have := hX.finite
  have : Finite (X.Z.affinePoints (CommAlgCat.of F K)) :=
    AlgebraicGeometry.PointTopology.finite_ringPoint_of_isFinite F X.Z.X K
  rw [pointSubgroup]
  exact Set.Finite.to_subtype (by rw [MonoidHom.coe_range]; exact Set.finite_range _)

/-- Two families with Kaletha's properties have the same restriction to `u`: if `a` and `b`
represent `ι(ȳ)` and `ι'(ȳ)`, then `a|_u = b|_u`. -/
theorem restrictCocycle_eq_of_isKalethaTorusFamily [IsSepClosure F K]
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) {W : UExtension F K} {iota iota' : TorusFamily W}
    (hiota : IsKalethaTorusFamily inv W iota) (hiota' : IsKalethaTorusFamily inv W iota')
    (X : TorusObject F) (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q)
    (a b : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z))
    (ha : RigidH1.mk W a = iota X hX y) (hb : RigidH1.mk W b = iota' X hX y) :
    restrictCocycle W a = restrictCocycle W b := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have := hinv.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have := finite_pointSubgroup X hX
  obtain ⟨ybar, i, hy, hN, hnorm, hrange⟩ := exists_lift_level X.q hX.isTorus_bar y
  have h₁ := hiota.lifts X hX y ybar i hy hN hnorm hrange a ha
  have h₂ := hiota'.lifts X hX y ybar i hy hN hnorm hrange b hb
  have hZ : pointSubgroup K X.z ≤ Subgroup.center (affinePoints X.S.toGrp (CommAlgCat.of F K)) :=
    fun g _ => Subgroup.mem_center_iff.mpr fun h => mul_comm h g
  have hZσ := smul_mem_pointSubgroup (K := K) X.z
  exact correspondsAt_unique X.q (pointSubgroup K X.z) (fun g hg => (hX.ker g).mp hg)
    (restrictCocycle_smul W hZ hZσ a) (restrictCocycle_smul W hZ hZσ b) h₁ h₂

end Langlands.Endoscopy.Rigid
