import Langlands.Covering.KazhdanPatterson.KPTraceSectionExpansion
import Langlands.Covering.KazhdanPatterson.KPFixedCentreDegreeResidues
import Langlands.Representation.Clifford.TwistSeparation
import Langlands.Representation.Twist.AlgebraProof

/-! # Scalar conjugation and the period of Hilbert symbol twists -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6000
namespace Langlands.KazhdanPatterson.KPTracePlace
open HarmonicAnalysis GeneralLinear
open NormalizedTwoCocycle.Extension (projection inl sectionMap)
open scoped Classical commutatorElement
attribute [local instance] trivialCoefficientAction
variable {r n : ℕ} [NeZero n] {c : ℤ} (p : KPTracePlace r n c)
local notation "D" => kpCenterDegree (r+1) n c

/-- Character of power classes obtained by fixing the first argument of the symbol. -/
def symbolClass (u : p.Fˣ) : p.PowerDual :=
  QuotientGroup.lift _ (p.ε.val.comp (p.H u)) (by
    rintro _ ⟨b, rfl⟩
    change p.ε.val (p.H u (b ^ n)) = 1
    rw [map_pow, show p.H u b ^ n = 1 from Subtype.ext (p.H u b).property, map_one])

theorem symbolClass_apply (u : p.Fˣ) (j : ℕ) (x : p.E) :
    ((p.symbolClass u ^ j).comp p.detClass) x = p.ε.val (p.H u (determinant (projection p.G x))) ^ j := by
  rw [MonoidHom.comp_apply, MonoidHom.pow_apply]
  rfl

omit [NeZero n] in
private theorem gcd_power {A : Type} [CommGroup A] (z : A) (hz : z ^ n = 1) :
    (z ^ (Int.gcdB (n : ℤ) (((r+1 : ℕ) : ℤ) * (2*c+1) - 1))) ^
      (((r+1 : ℕ) : ℤ) * (2*c+1) - 1) = z ^ D := by
  rw [kpCenterDegree, show ((r+1 : ℕ) : ℤ) - 1 + 2 * (r+1 : ℕ) * c =
    ((r+1 : ℕ) : ℤ) * (2*c+1) - 1 by ring, ← zpow_natCast z (Int.gcd _ _),
    Int.gcd_eq_gcd_ab, zpow_add, zpow_mul z (n : ℤ), zpow_natCast, hz, one_zpow,
    one_mul, mul_comm _ (Int.gcdB _ _), zpow_mul]

/-- Increasing the Hilbert-symbol exponent by the center degree is realized by
conjugation by a lift of a scalar. -/
theorem symbolTwist_equiv (u : p.Fˣ) (a : p.Term) (j : ℕ) :
    Nonempty ((twist ((p.symbolClass u ^ j).comp p.detClass) a.L.obj.representation).Equiv
      (twist ((p.symbolClass u ^ (j + D)).comp p.detClass) a.L.obj.representation)) := by
  let b := Int.gcdB (n : ℤ) (((r+1 : ℕ) : ℤ) * (2*c+1) - 1)
  let g : p.E := sectionMap p.G (scalar (u ^ b))
  let χ := (p.symbolClass u ^ D).comp p.detClass
  let ρ := twist ((p.symbolClass u ^ j).comp p.detClass) a.L.obj.representation
  have hc (x : p.E) : ρ (g * x * g⁻¹) = (χ x : ℂ) • ρ x := by
    have he : ⁅g, x⁆ = inl p.G (p.H u (determinant (projection p.G x)) ^ D) := by
      rw [commutator_scalar_lift p.H c p.G p.diagonal (hilbertParameter_skew p.hζ p.hH) n p.hn
        (fun z => Subtype.ext z.property) (u ^ b) g x rfl, map_zpow p.H, MonoidHom.zpow_apply]
      exact congrArg (inl p.G) (gcd_power (r := r) (c := c) _ (Subtype.ext (p.H u (determinant x.right)).property))
    rw [commutatorElement_def, mul_inv_eq_iff_eq_mul] at he
    rw [he, map_mul]
    ext v
    rw [Module.End.mul_apply, LinearMap.smul_apply, show χ x = _ from p.symbolClass_apply u D x,
      ← map_pow p.ε.val]
    exact p.detClass_genuine a (p.symbolClass u ^ j) _ _
  have h := Clifford.equivTwistOfConj ρ g χ hc
  have hx : χ * ((p.symbolClass u ^ j).comp p.detClass) =
      (p.symbolClass u ^ (j + D)).comp p.detClass := by
    ext x
    rw [MonoidHom.mul_apply, show χ x = _ from p.symbolClass_apply u D x,
      symbolClass_apply, symbolClass_apply, add_comm j D, pow_add]
  unfold ρ at h
  rw [twist_twist, hx] at h
  exact ⟨h⟩

def symbolTrace (u : p.Fˣ) (a : p.Term) (f : SchwartzBruhat p.E) (j : ℕ) : ℂ :=
  Character.distribution p.ν (twist ((p.symbolClass u ^ j).comp p.detClass) a.L.obj.representation)
    (p.detClass_admissible a _) f

theorem symbolTrace_periodic (u : p.Fˣ) (a : p.Term) (f : SchwartzBruhat p.E) :
    Function.Periodic (p.symbolTrace u a f) D := by
  intro j
  obtain ⟨h⟩ := p.symbolTwist_equiv u a j
  unfold symbolTrace
  rw [Character.distribution_eq_of_equiv p.ν _ _ h.symm]

private theorem sum_period {d : ℕ} (f : ℕ → ℂ) (h : Function.Periodic f d) (k : ℕ) :
    ∑ j ∈ Finset.range (k*d), f j = (k : ℂ) * ∑ j ∈ Finset.range d, f j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Nat.cast_succ, add_mul, one_mul]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun j _ => (congrArg f (add_comm _ _)).trans
      (h.nat_mul k j))

def SymbolPeriodStatement : Prop :=
  ∀ (u : p.Fˣ) (a : p.Term) (f : SchwartzBruhat p.E),
    Function.Periodic (p.symbolTrace u a f) D ∧
    (n : ℂ)⁻¹ * ∑ j ∈ Finset.range n, p.symbolTrace u a f j =
      (D : ℂ)⁻¹ * ∑ j ∈ Finset.range D, p.symbolTrace u a f j

theorem symbolPeriod : p.SymbolPeriodStatement := by
  intro u a f
  have h := p.symbolTrace_periodic u a f
  refine ⟨h,?_⟩
  have e := sum_period _ h (n / D)
  have hd := kpCenterDegree_dvd (r+1) n c
  rw [Nat.div_mul_cancel hd] at e
  rw [e, ← mul_assoc]
  congr 1
  apply mul_right_cancel₀ (show (D : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr
    (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne')
  rw [mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hd, inv_mul_cancel₀ (by exact_mod_cast NeZero.ne n),
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hd (NeZero.pos n)).ne')]

end Langlands.KazhdanPatterson.KPTracePlace
