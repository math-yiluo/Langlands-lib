import Langlands.Representation.NormalizedIntertwining.NonzeroLongestIntertwinerImage
import Langlands.Representation.Classification.LanglandsData
import Langlands.Representation.Twist.UnitaryModCenterProof

/-!
# Square-integrable Langlands data from complex twists

For irreducible, unitarizable, square-integrable blocks `δ_i` of a block shape `B`
and `s ∈ ℂ^r` with `Re(s_1) ≥ ⋯ ≥ Re(s_r)`, the twisted blocks `δ_i ⊗ |det|^{s_i}`
form square-integrable Langlands data with exponents `Re(s_i)`, whose induced
representation is `I(δ, s)`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.QuotientImage

open GeneralLinear

universe uF uV uG uW

section Unitary

variable {G : Type uG} [Group G] {V : Type uW} [AddCommGroup V] [Module ℂ V]

/-- A twist by a character of absolute value one keeps an invariant positive form. -/
def unitaryTwistForm {ρ : Representation ℂ G V} (b : InvariantPositiveForm ρ)
    (χ : G →* ℂˣ) (hχ : ∀ g, ‖(χ g : ℂ)‖ = 1) : InvariantPositiveForm (twist χ ρ) where
  toInnerProductCore := b.toInnerProductCore
  invariant g v w := by
    change b.inner ((χ g : ℂ) • ρ g v) ((χ g : ℂ) • ρ g w) = b.inner v w
    have hr : ∀ (c : ℂ) (x y : V), b.inner x (c • y) = c * b.inner x y := by
      intro c x y
      rw [← b.conj_inner_symm x (c • y), b.smul_left, map_mul,
        Complex.conj_conj, b.conj_inner_symm]
    rw [b.smul_left, hr, b.invariant, ← mul_assoc, Complex.conj_mul',
      hχ g, Complex.ofReal_one, one_pow, one_mul]

end Unitary

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The character `|det|^{it}` has absolute value one. -/
theorem norm_determinantComplexPower_imaginary (k : ℕ) (t : ℝ)
    (g : GeneralLinear k F.Carrier) :
    ‖(T.determinantComplexPower k ((t : ℂ) * Complex.I) g : ℂ)‖ = 1 := by
  rw [T.determinantComplexPower_apply]
  have hpos : (0 : ℝ) < ((T.determinantNorm k g : NNReal) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (T.determinantNorm k g).ne_zero)
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
  simp

/-- Removing `|det|^{Re s}` from `|det|^s` leaves `|det|^{i Im s}`. -/
theorem realPowerTwist_twist_determinantComplexPower {W : Type uW}
    [AddCommGroup W] [Module ℂ W] (k : ℕ) (s : ℂ)
    (ρ : Representation ℂ (GeneralLinear k F.Carrier) W) :
    realPowerTwist (T.determinantNorm k) (-s.re) (twist (T.determinantComplexPower k s) ρ) =
      twist (T.determinantComplexPower k ((s.im : ℂ) * Complex.I)) ρ := by
  rw [realPowerTwist, twist_twist, ← T.determinantComplexPower_ofReal,
    ← T.determinantComplexPower_add]
  congr 2
  apply Complex.ext <;> simp

variable {N : ℕ} {B : BlockShape N}

/-- The twisted blocks of `I(δ, s)` as square-integrable Langlands data. -/
def squareIntegrableDatum (δ : Blocks.{uF, max uF uV} T B)
    (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re) :
    T.SquareIntegrableLanglandsDatum.{max uF uV, uF} N where
    shape := B
    blocks := twistedBlocks T B δ s
    irreducible := fun i => by
      let := T.topology
      exact (SmoothRep.isIrreducible_twist_iff _ (T.isOpen_ker_determinantComplexPower _ _)
        (δ i)).mpr (hδ i).1
    essentiallySquareIntegrable := fun i => by
      let := T.topology
      have := T.generalLinearTopologicalGroup (B.size i)
      refine ⟨(s i).re, ?_⟩
      change T.IsSquareIntegrable (realPowerTwist (T.determinantNorm (B.size i)) (-(s i).re)
        (twist (T.determinantComplexPower (B.size i) (s i)) (δ i).representation))
      rw [realPowerTwist_twist_determinantComplexPower]
      intro μ _
      let := T.centralQuotientMeasurableSpace (B.size i)
      have := T.centralQuotientBorelSpace (B.size i)
      exact isSquareIntegrableModCenter_unitaryTwist _
        (T.isOpen_ker_determinantComplexPower _ _)
        (norm_determinantComplexPower_imaginary T _ _) μ ((hδ i).2.2.2 μ)
    unitaryExponent := fun i =>
      letI := T.topology
      { exponent := (s i).re
        form := by
          change InvariantPositiveForm (realPowerTwist (T.determinantNorm (B.size i))
            (-(s i).re) (twist (T.determinantComplexPower (B.size i) (s i))
              (δ i).representation))
          rw [realPowerTwist_twist_determinantComplexPower]
          exact unitaryTwistForm (Classical.choice (hδ i).2.2.1) _
            (norm_determinantComplexPower_imaginary T _ _) }
    antitone := hs

theorem squareIntegrableDatum_induced (δ : Blocks.{uF, max uF uV} T B)
    (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re) :
    (squareIntegrableDatum T δ hδ s hs).induced = induced T B δ s := rfl

theorem squareIntegrableDatum_exponent (δ : Blocks.{uF, max uF uV} T B)
    (hδ : IsUnitarySquareIntegrableBlocks.{uF, uV} T δ)
    (s : Fin B.length → ℂ) (hs : Antitone fun i => (s i).re) (i : Fin B.length) :
    (squareIntegrableDatum T δ hδ s hs).exponent i = (s i).re := rfl

end Langlands.NormalizedIntertwining.QuotientImage
