import Langlands.Endoscopy.GeometricTransfer.RawNormalization

/-! # Absolute scalars in the LS and corrected KS conventions -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate
namespace Langlands.Endoscopy.GeometricTransfer.RawNormalization

open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer HaarLine Transfer
open scoped SimultaneousTransfer.PointInstances

universe u

/-- Evaluations of the four terms preceding the discriminant in the
 quasi-split ordinary LS product. -/
structure OrdinaryTerms (P : Type u) where
  I : P → ℂˣ
  II : P → ℂˣ
  III₁ : P → ℂˣ
  III₂ : P → ℂˣ

def OrdinaryTerms.product {P : Type u} (B : OrdinaryTerms P) (x : P) : ℂˣ :=
  B.I x * B.II x * B.III₁ x * B.III₂ x

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y) (b : A.N.Pairs Y.E → ℂˣ) (e : ℂˣ)

def twistUnit : ℂˣ := Units.mk0 A.N.twistRoot (Complex.ofReal_ne_zero.mpr
  (Real.sqrt_pos.mpr ((LocalField.residueNormalizedAbsoluteValue F).pos A.N.nonzero)).ne')

/-- The change of absolute scalar also accounts for the common twist
 determinant in the MW row. -/
def scale : ℂˣ := by
  classical
  exact if hn : Nonempty (A.N.Pairs Y.E) then
    e * b (Classical.choice hn) * (twistUnit A * A.A.Δ (Classical.choice hn))⁻¹ else 1

variable (hb : A.A.relative.IsFactor b)

include hb in
theorem scale_pair (x : A.N.Pairs Y.E) :
    e * b x = scale A b e * (twistUnit A * A.A.Δ x) := by
  classical
  have hn : Nonempty (A.N.Pairs Y.E) := ⟨x⟩
  let r := Classical.choice hn
  have he := hb x r
  rw [← A.A.ratio] at he
  unfold scale
  rw [dite_eq_left hn]
  change _ = e * b r * (twistUnit A * A.A.Δ r)⁻¹ * (twistUnit A * A.A.Δ x)
  have hxb : b x = A.A.Δ x * (A.A.Δ r)⁻¹ * b r := by
    rw [← he, inv_mul_cancel_right]
  rw [hxb, mul_inv]
  calc
    _ = (twistUnit A)⁻¹ * twistUnit A * (e * (A.A.Δ x * (A.A.Δ r)⁻¹ * b r)) := by
      rw [inv_mul_cancel, one_mul]
    _ = _ := by ac_rfl

include hb in
theorem scale_one (ha : Nonempty (A.N.Pairs Y.E) → ∃ x, e * b x = twistUnit A * A.A.Δ x) :
    scale A b e = 1 := by
  classical
  by_cases hn : Nonempty (A.N.Pairs Y.E)
  · obtain ⟨x, hx⟩ := ha hn
    apply mul_right_cancel (b := twistUnit A * A.A.Δ x)
    rw [← scale_pair A b e hb x, hx, one_mul]
  · simp [scale, hn]

include hb in
theorem coefficient_eq (δ : Regular Y.φ) (p : Regular X.α) :
    coefficient A.N Y.E b e δ p = (scale A b e : ℂ) * rawFactor A.A δ p := by
  classical
  unfold coefficient rawFactor
  by_cases hp : p.val ∈ A.N.locus Y.E δ
  · have h := congrArg Units.val (scale_pair A b e hb ⟨(δ, p.val), hp⟩)
    simp only [Units.val_mul] at h
    simp only [NormData.extend, dite_eq_left hp, h]
    rw [mul_assoc (scale A b e : ℂ)]
    rfl
  · simp [NormData.extend, hp]

include hb in
theorem transferSum_eq (δ : Regular Y.φ) (R : A.N.Representatives Y.E δ)
    (f : SchwartzBruhat (rationalPoints X.G)) :
    transferSum X.D (coefficient A.N Y.E b e) δ R f =
      (scale A b e : ℂ) * transferSum X.D (rawFactor A.A) δ R f := by
  unfold transferSum
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [coefficient_eq A b e hb, mul_assoc]

variable [CharZero F] (h : StableDiscriminant Y) (hd : A.rows.Determines)
    {L : X.tests.Q →ₗ[ℂ] Y.tests.Q} (hl : A.rows.IsTransfer L)

include hb h hd hl in
theorem comparison (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    MatchesWith A.N X.D Y.S (coefficient A.N Y.E b e) f g ↔
      Y.tests.classOf g = (scale A b e : ℂ) • L (X.tests.classOf f) := by
  have eq (δ : A.N.rows Y.E) (R : A.N.Representatives Y.E δ.val) :
      Y.tests.eval δ.val ((scale A b e : ℂ) • L (X.tests.classOf f)) =
        sqrtDiscriminant Y.θ (Y.E.project δ.val.val) *
          transferSum X.D (coefficient A.N Y.E b e) δ.val R f := by
    erw [map_smul, hl f δ]
    rw [smul_eq_mul, raw_row A δ R, transferSum_eq A b e hb, mul_left_comm]
  constructor
  · intro hm
    apply hd.eq_of_eval_eq
    intro δ
    exact (stable_row h δ.val (Y.S.representatives δ.val) g).trans
      ((congrArg (_ * ·) ((hm.2 δ).2 (A.reps δ) _)).trans (eq δ (A.reps δ)).symm)
  · intro he
    refine ⟨A.measures, fun δ => ⟨⟨A.reps δ⟩, ?_⟩⟩
    intro R T
    apply mul_left_cancel₀ (Y.E.discriminant_ne_zero δ.val)
    exact (stable_row h δ.val T g).symm.trans
      ((congrArg (Y.tests.eval δ.val) he).trans (eq δ R))

include hb h hd hl in
theorem measured_comparison (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    MatchesWith A.N X.D Y.S (coefficient A.N Y.E b e) f g ↔
      Y.tests.classOf g ⊗ₜ[ℂ] vector Y.S.dg = (scale A b e : ℂ) •
        withMes X.D.dg Y.S.dg L (X.tests.classOf f ⊗ₜ[ℂ] vector X.D.dg) := by
  rw [comparison A b e hb h hd hl, withMes_vector, TensorProduct.smul_tmul']
  constructor
  · exact fun he => congrArg (fun x => x ⊗ₜ[ℂ] vector Y.S.dg) he
  · intro he
    have ho := congrArg (testCoord Y.S.dg Y.tests.Q) he
    simpa [testCoord] using ho

/-- Agreement of the LS root term and of the remaining relative product
 with the two pieces of the MW bifactor. -/
structure OrdinaryComparison (C : OrdinaryTerms (A.N.Pairs Y.E)) : Prop where
  roots : ∀ x, (A.A.relative.roots x).deltaII = C.II x
  pairing : ∀ x r, (A.A.relative.cycles x r).deltaImp =
    (C.I x * C.III₁ x * C.III₂ x) * (C.I r * C.III₁ r * C.III₂ r)⁻¹

omit [CharZero F] in
theorem ordinary_ratio (C : OrdinaryTerms (A.N.Pairs Y.E)) (hc : OrdinaryComparison A C) :
    A.A.relative.IsFactor C.product := by
  intro x r
  rw [Bifactor.relative, hc.roots, hc.roots, hc.pairing]
  have he (p) : C.product p = C.II p * (C.I p * C.III₁ p * C.III₂ p) := by
    rw [OrdinaryTerms.product, mul_comm (C.I p)]
    simp only [mul_assoc]
  rw [he, he r, mul_inv (C.II r)]
  exact mul_mul_mul_comm _ _ _ _

include h hd hl in
theorem ordinary_comparison (C : OrdinaryTerms (A.N.Pairs Y.E)) (hc : OrdinaryComparison A C)
    (f : SchwartzBruhat (rationalPoints X.G)) (g : Y.E.testSpace Y.S.χ) :
    MatchesWith A.N X.D Y.S (coefficient A.N Y.E C.product e) f g ↔
      Y.tests.classOf g = (scale A C.product e : ℂ) • L (X.tests.classOf f) :=
  comparison A C.product e (ordinary_ratio A C hc) h hd hl f g

variable (B : FactorTerms (A.N.Pairs Y.E))

/-- The root part is `II` and the inverse pairing gives the ratio of the
 inverses of `newI * III`. -/
structure PrimeTerms : Prop where
  roots : ∀ x, (A.A.relative.roots x).deltaII = B.II x
  pairing : ∀ x r, (A.A.relative.cycles x r).deltaImp =
    (B.newI x * B.III x)⁻¹ * (B.newI r * B.III r)

omit [CharZero F] in
theorem prime_ratio (hp : PrimeTerms A B) : A.A.relative.IsFactor B.prime := by
  intro x r
  rw [Bifactor.relative, hp.roots, hp.roots, hp.pairing, FactorTerms.prime,
    FactorTerms.prime, mul_inv _ (B.II r), inv_inv]
  ac_rfl

omit [CharZero F] in
theorem corrected_inverse (x : A.N.Pairs Y.E) : B.renormalized x = (B.prime x)⁻¹ := by
  rw [FactorTerms.renormalized, FactorTerms.prime, mul_inv _ (B.II x), inv_inv]
  ac_rfl

omit [CharZero F] in
theorem corrected_coefficient (δ : Regular Y.φ) (p : Regular X.α) :
    coefficient A.N Y.E B.renormalized e δ p =
      (A.N.extend Y.E B.prime δ p.val)⁻¹ ^ 2 * coefficient A.N Y.E B.prime e δ p := by
  classical
  by_cases hp : p.val ∈ A.N.locus Y.E δ
  · simp only [coefficient, NormData.extend, dite_eq_left hp, corrected_inverse, Units.val_inv_eq_inv_val]
    have hn := (B.prime ⟨(δ, p.val), hp⟩).ne_zero
    field_simp
  · simp [coefficient, NormData.extend, hp]

include h hd hl in
theorem prime_comparison (hp : PrimeTerms A B) (f : SchwartzBruhat (rationalPoints X.G))
    (g : Y.E.testSpace Y.S.χ) :
    MatchesPrime A.N X.D Y.S B e f g ↔
      Y.tests.classOf g = (scale A B.prime e : ℂ) • L (X.tests.classOf f) :=
  comparison A B.prime e (prime_ratio A B hp) h hd hl f g

include h hd hl in
theorem renormalized_comparison (hc : Transfer.ConventionsStatement.{u}) (hp : PrimeTerms A B)
    {a : rationalPoints X.G → ℂˣ} {v : rationalPoints Y.J → ℂˣ}
    (hw : CompatibleWeights A.N X.D Y.S B a v) :
    ∃ (U : SchwartzBruhat (rationalPoints X.G) ≃ SchwartzBruhat (rationalPoints X.G))
        (V : Y.E.testSpace Y.S.χ ≃ Y.E.testSpace (inverseStable Y.S).χ),
      (∀ f x, U f x = (a x : ℂ) * conj (f x)) ∧
      (∀ g y, (V g).val y = ((e : ℂ) / conj (e : ℂ)) * (v y : ℂ) * conj (g.val y)) ∧
      ∀ f g, MatchesD A.N X.D Y.S B e (U f) (V g) ↔
        Y.tests.classOf g = (scale A B.prime e : ℂ) • L (X.tests.classOf f) := by
  obtain ⟨U, V, hu, hv, he⟩ := ((hc X.G Y.H Y.J X.α Y.θ Y.φ A.N X.D Y.E Y.S B).2.2.2.2.2
    a v hw e).1
  exact ⟨U, V, hu, hv, fun f g => (he f g).symm.trans (prime_comparison A e h hd hl B hp f g)⟩

end Langlands.Endoscopy.GeometricTransfer.RawNormalization
