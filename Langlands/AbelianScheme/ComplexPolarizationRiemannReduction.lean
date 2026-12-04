import Langlands.AbelianScheme.ComplexAmpleWeilFormStatement
import Langlands.AbelianScheme.ComplexRiemannFormRealizationStatement
import Langlands.AbelianScheme.Tate.WeilFiniteGeometricNondegeneracyProof
import Langlands.AlgebraicGeometry.Picard.FiniteWeilTransitionProof
import Langlands.AlgebraicGeometry.Picard.PolarizationDiagonalMumfordProof
import Langlands.AlgebraicGeometry.Picard.DualAbelianBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.PolarizationBaseChangeProof
import Langlands.AlgebraicGeometry.Picard.FieldBaseChangeAmpleProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.AlgebraicallyClosedFieldPolarizationDivisionProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.PolarizationFibreAffine
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicPolarizationLocus.PolarizationCriterion
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.AlgebraicGeometry.PointTopology.RationalSchemePoints
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # Complex polarizations from the analytic Weil-form statements

The comparison `ComplexPolarizationRiemannStatement` follows from
`ComplexAmpleWeilFormStatement` and `ComplexRiemannFormRealizationStatement`.
The algebraic inputs are the description of polarizations over `ℂ` as Mumford
maps of ample bundles, the uniqueness of a Weil form, and the fact that the
finite Weil values determine a homomorphism into the dual. -/

noncomputable section

open AlgebraicGeometry CategoryTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.PointTopology
open PolarizedFiniteLevel

/-! ### Roots of unity -/

theorem complex_exp_two_pi_I_int_div (ε : ℤ) (n : ℕ) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (ε : ℂ) / n) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) ^ ε := by
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-- An integer is determined by its powers of the primitive roots `exp(2πi/n)`. -/
theorem eq_of_forall_complex_exp_zpow_eq {a b : ℤ}
    (h : ∀ n : ℕ, 0 < n → Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) ^ a =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) ^ b) : a = b := by
  have key : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ a - b := by
    intro n hn
    have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
    have hne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I / n) ≠ 0 := Complex.exp_ne_zero _
    rw [← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hne, h n hn, div_self (zpow_ne_zero _ hne)]
  by_contra hab
  have hk : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hd := Int.natAbs_dvd_natAbs.mpr (key ((a - b).natAbs + 1) (Nat.succ_pos _))
  rw [Int.natAbs_natCast] at hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr hk) hd
  omega

/-! ### Uniqueness of Weil forms -/

section WeilForm

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (W : DualWitness A)

/-- Two Weil forms of one homomorphism agree after multiplication by their signs. -/
theorem IsComplexWeilForm.sign_mul_eq {σ τ : ℤ} {lam : A ⟶ W.dual P}
    {E E' : LinearMap.BilinForm ℤ u.periodLattice}
    (hE : IsComplexWeilForm P u W σ lam E) (hE' : IsComplexWeilForm P u W τ lam E')
    (x y : u.periodLattice) : σ * E x y = τ * E' x y := by
  apply eq_of_forall_complex_exp_zpow_eq
  intro n hn
  have h := (hE n hn x y).symm.trans (hE' n hn x y)
  rw [complex_exp_two_pi_I_int_div, complex_exp_two_pi_I_int_div, ← zpow_mul, ← zpow_mul] at h
  exact h

/-- For a sign `σ = ± 1`, a homomorphism has at most one Weil form. -/
theorem IsComplexWeilForm.unique {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) {lam : A ⟶ W.dual P}
    {E E' : LinearMap.BilinForm ℤ u.periodLattice}
    (hE : IsComplexWeilForm P u W σ lam E) (hE' : IsComplexWeilForm P u W σ lam E') :
    E = E' := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> decide
  ext x y
  exact mul_left_cancel₀ hσ0 (hE.sign_mul_eq P u W hE' x y)

end WeilForm

/-! ### Riemann forms are determined by their integral forms -/

section RiemannForm

variable {d : ℕ} {Λ : Submodule ℤ (Fin d → ℂ)} [DiscreteTopology Λ] [IsZLattice ℝ Λ]

/-- The real form of a Riemann form is the only real bilinear form extending its
integral form, since a basis of the lattice is a real basis. -/
theorem ComplexRiemannForm.realForm_eq (R : ComplexRiemannForm Λ)
    (B : LinearMap.BilinForm ℝ (Fin d → ℂ))
    (hB : ∀ v w : Λ, B v w = (R.integralForm v w : ℝ)) : R.realForm = B := by
  let b := Module.Basis.ofZLatticeBasis ℝ Λ (Module.Free.chooseBasis ℤ Λ)
  have hb : ∀ i, b i ∈ Λ := fun i => by
    rw [Module.Basis.ofZLatticeBasis_apply]
    exact ((Module.Free.chooseBasis ℤ Λ) i).2
  refine LinearMap.BilinForm.ext_basis b fun i j => ?_
  rw [show b i = ((⟨b i, hb i⟩ : Λ) : Fin d → ℂ) from rfl,
    show b j = ((⟨b j, hb j⟩ : Λ) : Fin d → ℂ) from rfl, R.integral_agreement, hB]

theorem ComplexRiemannForm.ext_integralForm {R R' : ComplexRiemannForm Λ}
    (h : R.integralForm = R'.integralForm) : R = R' := by
  have hr : R.realForm = R'.realForm :=
    R.realForm_eq R'.realForm fun v w => by rw [R'.integral_agreement, h]
  cases R
  cases R'
  cases h
  cases hr
  rfl

/-- A positive Riemann form and the negative of another one cannot share their
integral forms on a nonzero space; on the zero space all forms agree. -/
theorem ComplexRiemannForm.integralForm_eq_of_neg {R R' : ComplexRiemannForm Λ}
    (h : ∀ v w : Λ, R'.integralForm v w = -R.integralForm v w) :
    R.integralForm = R'.integralForm := by
  have hr : R.realForm = -R'.realForm :=
    R.realForm_eq (-R'.realForm) fun v w => by
      rw [LinearMap.BilinForm.neg_apply, R'.integral_agreement, h, Int.cast_neg, neg_neg]
  by_cases hz : ∀ x : Fin d → ℂ, x = 0
  · ext v w
    have hv : v = 0 := Subtype.ext (hz v)
    subst hv
    simp
  · obtain ⟨x, hx⟩ := not_forall.mp hz
    have h1 := R.positive x hx
    have h2 := R'.positive x hx
    rw [hr, LinearMap.BilinForm.neg_apply] at h1
    linarith

end RiemannForm

/-! ### Density of the rational periods -/

/-- The vectors with a positive multiple in a full lattice are dense. -/
theorem dense_setOf_natCast_smul_mem {d : ℕ} (Λ : Submodule ℤ (Fin d → ℂ))
    [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    Dense {v : Fin d → ℂ | ∃ n : ℕ, 0 < n ∧ (n : ℂ) • v ∈ Λ} := by
  let b := Module.Basis.ofZLatticeBasis ℝ Λ (Module.Free.chooseBasis ℤ Λ)
  have hspan : Submodule.span ℤ (Set.range b) = Λ :=
    Module.Basis.ofZLatticeBasis_span ℝ Λ (Module.Free.chooseBasis ℤ Λ)
  rw [Metric.dense_iff]
  intro v r hr
  obtain ⟨k, hk⟩ := exists_nat_gt ((∑ i, ‖b i‖) / r)
  have hk0 : 0 < k := by
    have : 0 ≤ (∑ i, ‖b i‖) / r :=
      div_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _) hr.le
    exact_mod_cast this.trans_lt hk
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  let w : Fin d → ℂ := (k : ℝ) • v
  let q : Fin d → ℂ := (k : ℝ)⁻¹ • ((ZSpan.floor b w : Fin d → ℂ))
  refine ⟨q, ?_, k, hk0, ?_⟩
  · have hvq : v - q = (k : ℝ)⁻¹ • ZSpan.fract b w := by
      rw [ZSpan.fract_apply, smul_sub]
      simp only [w, q, smul_smul, inv_mul_cancel₀ hkR.ne', one_smul]
    rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub, hvq, norm_smul, Real.norm_eq_abs,
      abs_inv, abs_of_pos hkR]
    calc (k : ℝ)⁻¹ * ‖ZSpan.fract b w‖ ≤ (k : ℝ)⁻¹ * ∑ i, ‖b i‖ := by
          gcongr
          exact ZSpan.norm_fract_le b w
      _ < r := by
          rw [inv_mul_lt_iff₀ hkR]
          exact (div_lt_iff₀ hr).mp hk
  · have hq : (k : ℂ) • q = (ZSpan.floor b w : Fin d → ℂ) := by
      rw [Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℝ]
      simp only [q, smul_smul, mul_inv_cancel₀ hkR.ne', one_smul]
    rw [hq]
    exact hspan.le (ZSpan.floor b w).2

/-! ### Finite Weil values determine the homomorphism -/

theorem continuous_complexPointMap {A B : AbelianScheme ComplexBase} (f : A ⟶ B) :
    @Continuous _ _ (complexPointTopology A) (complexPointTopology B) (complexPointMap f) :=
  continuous_rationalSchemePointMap ℂ (groupHom f).hom.hom

theorem complexPoints_t2Space (B : AbelianScheme ComplexBase) :
    @T2Space (ComplexPoints B) (complexPointTopology B) := by
  let := rationalSchemeTopology ℂ B.X
  let := schemePointTopology ℂ B.X ℂ
  have : T2Space (RingPoint ℂ B.X ℂ) := t2Space_schemePointTopology ℂ ℂ B.X
  exact (rationalSchemePointHomeomorph ℂ B.X).isEmbedding.t2Space

/-- Homomorphisms of complex abelian schemes are determined by their maps on complex
points, since the source is reduced and of finite type and the target is separated. -/
theorem complexPointMap_injective' {A B : AbelianScheme ComplexBase} {g g' : A ⟶ B}
    (h : complexPointMap g = complexPointMap g') : g = g' := by
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ
      A.X.left A.X.hom
  have hh : (groupHom g).hom.hom = (groupHom g').hom.hom :=
    GroupScheme.hom_ext_rationalPoints fun z =>
      congrArg Additive.toMul (DFunLike.congr_fun h (Additive.ofMul z))
  exact Additive.toMul.injective (Grp.hom_ext _ _ hh)

section Injectivity

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (W : DualWitness A)

/-- Equal finite Weil values at every level force equal torsion images. -/
theorem levelMap_eq_of_complexPolarizationWeilValue_eq {lam mu : A ⟶ W.dual P}
    (h : ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
      complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
        W.inverseBundle W.evaluation lam n hn x y =
      complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
        W.inverseBundle W.evaluation mu n hn x y)
    (n : ℕ) (hn : 0 < n) (y : u.periodLattice) :
    GroupScheme.Tate.levelMap complexTest (groupHom lam) n (u.periodTorsionMap n hn y) =
      GroupScheme.Tate.levelMap complexTest (groupHom mu) n (u.periodTorsionMap n hn y) := by
  let B := finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
    W.evaluation n complexTest
  let a := GroupScheme.Tate.levelMap complexTest (groupHom lam) n (u.periodTorsionMap n hn y)
  let c := GroupScheme.Tate.levelMap complexTest (groupHom mu) n (u.periodTorsionMap n hn y)
  have hval : ∀ x : u.periodLattice, B (u.periodTorsionMap n hn x) a =
      B (u.periodTorsionMap n hn x) c := by
    intro x
    have hx := h n hn x y
    apply Additive.toMul.injective
    apply Subtype.ext
    apply Units.ext
    exact (Scheme.ΓSpecIso (CommRingCat.of ℂ)).commRingCatIsoToRingEquiv.injective hx
  have hzero : ∀ z, B z (a - c) = 0 := by
    intro z
    obtain ⟨x, rfl⟩ := u.periodTorsionMap_surjective n hn z
    rw [map_sub, hval x, sub_self]
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hnd := (geometricFiniteWeilNondegeneracy.{0} P.preservation P.square P.universality
    P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
    relativeFiniteWeilTransition ComplexBase A W.hasDual W.geometry W.inverseBundle
    W.evaluation ℂ (𝟙 ComplexBase) n hnC).2 (a - c) hzero
  exact sub_eq_zero.mp hnd

/-- Equal finite Weil values at every level force equal homomorphisms. -/
theorem eq_of_complexPolarizationWeilValue_eq {lam mu : A ⟶ W.dual P}
    (h : ∀ (n : ℕ) (hn : 0 < n) (x y : u.periodLattice),
      complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
        W.inverseBundle W.evaluation lam n hn x y =
      complexPolarizationWeilValue P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability A u W.hasDual W.geometry
        W.inverseBundle W.evaluation mu n hn x y) : lam = mu := by
  let := complexPointTopology A
  let := complexPointTopology (W.dual P)
  have : T2Space (ComplexPoints (W.dual P)) := complexPoints_t2Space _
  have htors : ∀ (n : ℕ) (hn : 0 < n) (y : u.periodLattice),
      complexPointMap lam (u.exp ((n : ℂ)⁻¹ • (y : Fin u.dimension → ℂ))) =
        complexPointMap mu (u.exp ((n : ℂ)⁻¹ • (y : Fin u.dimension → ℂ))) := by
    intro n hn y
    have := congrArg (GroupScheme.Tate.toSection (W.dual P).toGrp complexTest n)
      (levelMap_eq_of_complexPolarizationWeilValue_eq P u W h n hn y)
    exact this
  have hfun : (fun v => complexPointMap lam (u.exp v)) = fun v => complexPointMap mu (u.exp v) := by
    refine Continuous.ext_on (dense_setOf_natCast_smul_mem u.periodLattice)
      ((continuous_complexPointMap lam).comp u.quotient.continuous)
      ((continuous_complexPointMap mu).comp u.quotient.continuous) ?_
    rintro v ⟨n, hn, hv⟩
    have hvn : v = (n : ℂ)⁻¹ • (((⟨(n : ℂ) • v, hv⟩ : u.periodLattice)) : Fin u.dimension → ℂ) := by
      change v = (n : ℂ)⁻¹ • ((n : ℂ) • v)
      rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
    change complexPointMap lam (u.exp v) = complexPointMap mu (u.exp v)
    rw [hvn]
    exact htors n hn _
  apply complexPointMap_injective'
  refine DFunLike.ext _ _ fun p => ?_
  obtain ⟨v, rfl⟩ := u.quotient.surjective p
  exact congrFun hfun v

/-- A Weil form with a fixed sign determines the homomorphism. -/
theorem IsComplexWeilForm.injective {σ : ℤ} {lam mu : A ⟶ W.dual P}
    {E : LinearMap.BilinForm ℤ u.periodLattice}
    (hlam : IsComplexWeilForm P u W σ lam E) (hmu : IsComplexWeilForm P u W σ mu E) :
    lam = mu :=
  eq_of_complexPolarizationWeilValue_eq P u W fun n hn x y =>
    (hlam n hn x y).trans (hmu n hn x y).symm

end Injectivity

/-! ### Polarizations over the complex numbers -/

section Polarization

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (W : DualWitness A)

/-- Over `ℂ` every polarization is the Mumford map of an ample line bundle. -/
theorem exists_isAmple_eq_lineBundleMumford (lam : A ⟶ W.dual P)
    (hlam : W.IsPolarization P lam) :
    ∃ L : LineBundle A.X.left, L.IsAmple ∧ lam = lineBundleMumford P A W L := by
  let D := poincareDiagonalBundle A W.hasDual (W.parameterMap P lam)
  have hDa : D.IsAmple := W.diagonalBundle_isAmple_overField P lam hlam
  obtain ⟨U, evU, M, evM, hmap⟩ := polarizationDiagonalMumford P.preservation P.square
    P.universality P.composition P.unitCoherence P.associativity P.comparison P.symmetry
    P.stability ComplexBase A W.hasDual W.geometry W.inverseBundle W.evaluation lam hlam
  have hD : lineBundleMumford P A W D = 2 • lam := by
    apply Grp.hom_ext
    exact (lineBundleMumford_parameterMap_eq P A W D U evU M evM).trans hmap
  have h2 : HasAmpleMumfordPresentation P.preservation P.square A W.hasDual
      (groupHom (2 • lam)).hom.hom := by
    have h := hasAmpleMumfordPresentation_lineBundleMumford P A W D hDa
    rw [hD] at h
    exact h
  obtain ⟨L, B, evB, M', ev', hL, hmapL⟩ :=
    algebraicallyClosedFieldPolarizationDivision P ℂ A W lam 2 two_pos h2
  refine ⟨L, hL, W.parameterMap_injective P ?_⟩
  exact hmapL.trans (lineBundleMumford_parameterMap_eq P A W L B evB M' ev').symm

/-- The Mumford map of an ample line bundle over `ℂ` is a polarization. -/
theorem isPolarization_lineBundleMumford_of_isAmple (L : LineBundle A.X.left)
    (hL : L.IsAmple) : W.IsPolarization P (lineBundleMumford P A W L) :=
  isPolarization_of_nsmul_mumford P A algebraicallyClosedFieldPolarizationDivision W _ 1
    one_pos L (fun K _ _ t => fieldBaseChangeAmple ℂ K t A.X.left A.X.hom L hL) (one_nsmul _)

end Polarization

/-! ### The comparison -/

section Comparison

variable (P : Prerequisites.{0}) {A : AbelianScheme ComplexBase} (u : ComplexExponential A)
  (W : DualWitness A)

/-- The comparison for one complex abelian scheme, from the two analytic inputs
for it with a common sign `σ = ± 1`: Weil forms of ample bundles with sign `σ`
are positive Riemann forms, and every positive Riemann form is a Weil form of
an ample bundle with some sign `± 1`. -/
theorem complexPolarizationRiemannAt_of (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hample : ∀ L : LineBundle A.X.left, L.IsAmple →
      ∃ R : ComplexRiemannForm u.periodLattice,
        IsComplexWeilForm P u W σ (lineBundleMumford P A W L) R.integralForm)
    (hreal : ∀ R : ComplexRiemannForm u.periodLattice,
      ∃ L : LineBundle A.X.left, L.IsAmple ∧
        (IsComplexWeilForm P u W 1 (lineBundleMumford P A W L) R.integralForm ∨
          IsComplexWeilForm P u W (-1) (lineBundleMumford P A W L) R.integralForm)) :
    ComplexPolarizationRiemannAt P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability P.square P.universality A u
      W.hasDual W.geometry W.inverseBundle W.evaluation σ := by
  have hR : ∀ lam : {lam : A ⟶ W.dual P // W.IsPolarization P lam},
      ∃ R : ComplexRiemannForm u.periodLattice,
        IsComplexWeilForm P u W σ lam.1 R.integralForm := by
    intro lam
    obtain ⟨L, hL, hlam⟩ := exists_isAmple_eq_lineBundleMumford P W lam.1 lam.2
    rw [hlam]
    exact hample L hL
  let e : {lam : A ⟶ W.dual P // W.IsPolarization P lam} →
      ComplexRiemannForm u.periodLattice := fun lam => (hR lam).choose
  have he : ∀ lam, IsComplexWeilForm P u W σ lam.1 (e lam).integralForm :=
    fun lam => (hR lam).choose_spec
  have hinj : Function.Injective e := by
    intro lam mu h
    apply Subtype.ext
    refine IsComplexWeilForm.injective P u W (he lam) ?_
    rw [h]
    exact he mu
  have hsurj : Function.Surjective e := by
    intro R
    obtain ⟨L, hL, hW⟩ := hreal R
    let lam : {lam : A ⟶ W.dual P // W.IsPolarization P lam} :=
      ⟨lineBundleMumford P A W L, isPolarization_lineBundleMumford_of_isAmple P W L hL⟩
    refine ⟨lam, ComplexRiemannForm.ext_integralForm ?_⟩
    have hE : IsComplexWeilForm P u W σ (lineBundleMumford P A W L) (e lam).integralForm :=
      he lam
    rcases hW with h1 | h1
    · have hs := fun x y => hE.sign_mul_eq P u W h1 x y
      rcases hσ with rfl | rfl
      · ext x y
        have := hs x y
        linarith
      · exact ComplexRiemannForm.integralForm_eq_of_neg fun x y => by
          have := hs x y
          linarith
    · have hs := fun x y => hE.sign_mul_eq P u W h1 x y
      rcases hσ with rfl | rfl
      · exact ComplexRiemannForm.integralForm_eq_of_neg fun x y => by
          have := hs x y
          linarith
      · ext x y
        have := hs x y
        linarith
  exact ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, fun lam n hn x y => he lam n hn x y⟩

end Comparison

/-- The algebraic part of the comparison of complex polarizations with positive
Riemann forms: the analytic description of the Weil values of ample bundles,
`ComplexAmpleWeilFormStatement`, and the realization of positive Riemann forms by
ample bundles, `ComplexRiemannFormRealizationStatement`, together give
`ComplexPolarizationRiemannStatement`. -/
def ComplexPolarizationRiemannReductionStatement : Prop :=
  ComplexAmpleWeilFormStatement → ComplexRiemannFormRealizationStatement →
    ComplexPolarizationRiemannStatement

theorem complexPolarizationRiemannReduction : ComplexPolarizationRiemannReductionStatement := by
  rintro ⟨σ, hσ, hample⟩ hreal
  refine ⟨σ, hσ, ?_⟩
  intro preservation composition unitCoherence associativity comparison symmetry stability
    square universality A u hA geometry MA evaluation
  let P : Prerequisites.{0} := ⟨preservation, square, universality, stability, composition,
    unitCoherence, associativity, comparison, symmetry, dualAbelianBaseChange,
    polarizationBaseChange⟩
  let W : DualWitness A := ⟨hA, geometry, MA, evaluation⟩
  exact complexPolarizationRiemannAt_of P u W σ hσ (hample P A u W) (hreal P A u W)

end Langlands.AbelianScheme
