import Langlands.Endoscopy.GenericIntertwining.LeftCocycleFromFactors
import Langlands.Endoscopy.GenericIntertwining.LiftScalarProof

/-! # The lift discrepancy on normalized sections -/

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General LiftScalar

universe u v i r t x d

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E F : Parabolic G}
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The positive half modulus of every parabolic is trivial on torsion. -/
theorem Parabolic.half_of_pow_eq_one (Q : Parabolic G) {g : Q.P}
    {n : ℕ} (hn : n ≠ 0) (hg : g ^ n = 1) : Q.half.toMonoidHom g = 1 := by
  let δ := Jacquet.positiveHalfCharacter
    (HaarModulus.closedRestrictCharacter Q.N Q.closed Q.P Q.split.le_normalizer)
  have hd : (δ g : NNReal) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le hn).mp
    rw [← Units.val_pow_eq_pow_val, ← map_pow, hg, map_one, Units.val_one]
  apply Units.ext
  change (Jacquet.complexCharacter δ g : ℂ) = (1 : ℂ)
  rw [Jacquet.complexCharacter_apply, hd, NNReal.coe_one, Complex.ofReal_one]

/-- Translation of a normalized section by a torsion element of its Levi. -/
theorem Parabolic.eval_torsion (Q : Parabolic G) (π : Representation ℂ Q.M V)
    {m : Q.M} {n : ℕ} (hn : n ≠ 0) (hm : m ^ n = 1) (f : Q.sections π) (g : G) :
    Q.eval π f ((m : G) * g) = π m (Q.eval π f g) := by
  let q := Subgroup.inclusion Q.split.levi_le m
  have hq : q ^ n = 1 := by
    dsimp only [q]
    rw [← map_pow, hm, map_one]
  have hproj : Q.split.projection q = m := Q.split.projection_levi m
  have ht : Q.eval π f ((m : G) * g) = (Q.half.toMonoidHom q : ℂ) •
      π (Q.split.projection q) (Q.eval π f g) := f.1.2 q g
  rw [ht, Q.half_of_pow_eq_one hn hq, Units.val_one, one_smul, hproj]

namespace LiftProduct

variable {a : Lift D E} {b : Lift E F} {w : Lift D F} (p : LiftProduct a b w)
  (π : Representation ℂ D.M V)

theorem correction_of_pow_eq_one {n : ℕ} (hn : n ≠ 0) (hz : p.z⁻¹ ^ n = 1) (v : V) :
    p.correction π v = π p.z⁻¹ v := by
  have hz' : p.discrepancy⁻¹ ^ n = 1 := by
    rw [discrepancy, ← map_inv, ← map_pow, hz, map_one]
  change (D.half.toMonoidHom p.discrepancy⁻¹ : ℂ) •
    π (D.split.projection p.discrepancy⁻¹) v = _
  have hproj : D.split.projection p.discrepancy = p.z := D.split.projection_levi p.z
  rw [D.half_of_pow_eq_one hn hz', Units.val_one, one_smul, map_inv, hproj]

/-- A scalar comparison on the inducing representation suffices for every
triple of parabolics transported by these lifts. -/
theorem leftCocycle_of_scalar {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M}
    {Q'' : LeviParabolic F.M} (h₁ : a.Transports Q Q') (h₂ : b.Transports Q' Q'')
    (h : w.Transports Q Q'') {κ₁ κ₂ κ : ℂ} {n : ℕ} (hn : n ≠ 0) (hz : p.z⁻¹ ^ n = 1)
    (hκ : ∀ v : V, κ • π p.z⁻¹ v = (κ₁ * κ₂) • v) :
    p.LeftCocycle h₁ h₂ h π κ₁ κ₂ κ := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change κ • Q.toParabolic.eval π f (w.rep⁻¹ * g) =
    κ₂ • κ₁ • Q.toParabolic.eval π f (a.rep⁻¹ * (b.rep⁻¹ * g))
  have he := Q.toParabolic.eval_torsion π hn hz f (a.rep⁻¹ * (b.rep⁻¹ * g))
  rw [p.rep, mul_inv_rev, mul_inv_rev, mul_assoc, mul_assoc, ← Subgroup.coe_inv,
    he, hκ, mul_comm κ₁, mul_smul]

end LiftProduct

theorem leftCocycle_of_liftScalar (hscalar : LiftScalarStatement.{i,r,t,x,d}) :
    LeftCocycleFromFactorsStatement.{u,v,i,r,t,x,d} := by
  intro G _ _ _ _ D E F a b w p Q Q' Q'' h₁ h₂ h V _ _ π I R T X W _ _ _ _ _ _ _
    A C evalNegOne H he hs hπ
  apply p.leftCocycle_of_scalar π h₁ h₂ h (by decide : 2 ≠ 0) (he.symm ▸ hs)
  intro v
  rw [he, hπ, ← mul_smul, ← Units.val_mul, ← Units.val_mul, hscalar A C H]

theorem leftCocycleFromFactors : LeftCocycleFromFactorsStatement :=
  leftCocycle_of_liftScalar liftScalar

end Langlands.Endoscopy.GenericIntertwining
