import Langlands.Shimura.Unitary.KottwitzSplitChartRegularParts
import Langlands.Shimura.Unitary.CentralExchangeSplitting
import Langlands.Shimura.Unitary.KottwitzFrobeniusPlaces
import Langlands.TraceFormula.UnitDiscriminantCosetProof

/-!
# The group of a split chart over `ℚ_p` is a product of general linear groups

When every place of `E` above `p` splits in `K` (`IsSplitAbovePrime E K p`), the places of `K`
above `p` fall into conjugate pairs, and the group `G(ℚ_p)` of an unramified chart is
`Π_{w upper} GL_n(K_w) × ℚ_p^×`, one place `w` from each pair (`basePointsEquiv`). As a
consequence, at a regular semisimple element the stable class is one conjugacy class
(`stableClassIsConjugacyClassAt_of_split`). See the paired Markdown.
-/

noncomputable section

open NumberField IsDedekindDomain
open scoped TensorProduct

set_option autoImplicit false

universe u v w uU

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified Langlands.Global Langlands.Global.AdelicFunctoriality

section Places

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {p : ℕ} [Fact p.Prime]

variable (E) in
/-- The place of `E` below a place of `K` above `p`. -/
def placeBelowSplit (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    FinitePlacesAbove E (rationalPrimePlace p) :=
  ⟨⟨w.1.asIdeal.under (𝓞 E), inferInstance, Ideal.under_ne_bot (𝓞 E) w.1.ne_bot⟩, ⟨by
    change (rationalPrimePlace p).asIdeal = (w.1.asIdeal.under (𝓞 E)).under (𝓞 ℚ)
    rw [Ideal.under_under]
    exact w.2.over⟩⟩

omit [NumberField E] in
/-- The conjugate place of the chart is Harris's conjugate place. -/
theorem placeConj_val_eq_conjPlace (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    letI : IsCMField K := IsCMField.ofCMExtension E K
    (placeConj (E := E) (rationalPrimePlace p) w).1 = Harris.conjPlace K w.1 := by
  let _ : IsCMField K := IsCMField.ofCMExtension E K
  apply HeightOneSpectrum.ext
  ext x
  exact Iff.rfl

/-- At a prime all of whose places in `E` split in `K`, no place of `K` above it is its
own conjugate. -/
theorem placeConj_ne_of_isSplitAbovePrime (h : IsSplitAbovePrime E K p)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    placeConj (E := E) (rationalPrimePlace p) w ≠ w := by
  let _ : IsCMField K := IsCMField.ofCMExtension E K
  intro heq
  have hlies : w.1.asIdeal.LiesOver (placeBelowSplit E w).1.asIdeal := ⟨rfl⟩
  have hne := FiniteUnitary.ne_conjPlace_of_isSplitPlace (placeBelowSplit E w).1
    (h (placeBelowSplit E w)) w.1
  apply hne
  rw [← placeConj_val_eq_conjPlace (E := E), heq]

variable (K p) in
/-- A fixed numbering of the places of `K` above `p`. -/
def placeIndex : FinitePlacesAbove K (rationalPrimePlace p) ≃
    Fin (Nat.card (FinitePlacesAbove K (rationalPrimePlace p))) :=
  Finite.equivFin _

variable (E) in
/-- The upper places: those numbered before their conjugate. At a split prime they contain
exactly one place of each conjugate pair. -/
def IsUpperPlace (w : FinitePlacesAbove K (rationalPrimePlace p)) : Prop :=
  placeIndex K p w < placeIndex K p (placeConj (E := E) (rationalPrimePlace p) w)

instance : DecidablePred (IsUpperPlace (K := K) (p := p) E) :=
  fun _ => inferInstanceAs (Decidable (_ < _))

/-- At a split prime, the conjugate of a place is upper exactly when the place is not. -/
theorem isUpperPlace_placeConj_iff (h : IsSplitAbovePrime E K p)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    IsUpperPlace E (placeConj (E := E) (rationalPrimePlace p) w) ↔ ¬ IsUpperPlace E w := by
  unfold IsUpperPlace
  rw [placeConj_placeConj]
  have hne : placeIndex K p (placeConj (E := E) (rationalPrimePlace p) w) ≠ placeIndex K p w :=
    fun h' => placeConj_ne_of_isSplitAbovePrime h w ((placeIndex K p).injective h')
  constructor
  · intro h1 h2
    exact lt_asymm h1 h2
  · intro h1
    exact lt_of_le_of_ne (not_lt.mp h1) hne

end Places

section Algebra

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable (c : UnramifiedChart σ (rationalPrimePlace p) n)

variable (E K n p) in
/-- The matrix algebras `M_n(K_w)` at the upper places `w`. -/
abbrev UpperMatrices :=
  ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
    Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)

variable (E) in
/-- The central idempotent of the matrix product that is `1` at the upper places. -/
def upperIndicator : MatrixProduct K (rationalPrimePlace p) n :=
  fun w => if IsUpperPlace E w then 1 else 0

variable (E) in
/-- Extension by zero from the upper places. -/
def upperExtend (y : UpperMatrices E K n p) : MatrixProduct K (rationalPrimePlace p) n :=
  fun w => if h : IsUpperPlace E w then y ⟨w, h⟩ else 0

variable (E) in
/-- Restriction to the upper places. -/
def upperRestrict : MatrixProduct K (rationalPrimePlace p) n →+* UpperMatrices E K n p :=
  RingHom.pi fun w => Pi.evalRingHom _ w.1

omit [NumberField E] in
theorem upperExtend_mul (y z : UpperMatrices E K n p) :
    upperExtend E (y * z) = upperExtend E y * upperExtend E z := by
  funext w
  simp only [upperExtend, Pi.mul_apply]
  split_ifs <;> simp

omit [NumberField E] in
theorem upperRestrict_upperExtend (y : UpperMatrices E K n p) :
    upperRestrict E (upperExtend E y) = y := by
  funext w
  simp [upperRestrict, upperExtend, w.2, RingHom.pi_apply, Pi.evalRingHom_apply]

omit [NumberField E] in
theorem upperExtend_upperRestrict (x : MatrixProduct K (rationalPrimePlace p) n) :
    upperExtend E (upperRestrict E x) = upperIndicator E * x := by
  funext w
  simp only [upperExtend, upperRestrict, upperIndicator, Pi.mul_apply]
  split_ifs <;> simp [RingHom.pi_apply, Pi.evalRingHom_apply]

omit [NumberField E] in
theorem upperIndicator_mul_self :
    upperIndicator (K := K) (p := p) (n := n) E * upperIndicator E = upperIndicator E := by
  funext w
  simp only [upperIndicator, Pi.mul_apply]
  split_ifs <;> simp

omit [NumberField E] in
theorem upperIndicator_mul_comm (x : MatrixProduct K (rationalPrimePlace p) n) :
    upperIndicator E * x = x * upperIndicator E := by
  funext w
  simp only [upperIndicator, Pi.mul_apply]
  split_ifs <;> simp

omit [IsScalarTower E K A] in
/-- The transported involution exchanges the upper indicator with its complement. -/
theorem transportedInvolution_upperIndicator (h : IsSplitAbovePrime E K p) :
    transportedInvolution σ c.charts (upperIndicator E) = 1 - upperIndicator E := by
  funext w k l
  rw [c.involution_eq]
  by_cases hw : IsUpperPlace E w
  · have hc : ¬ IsUpperPlace E (placeConj (E := E) (rationalPrimePlace p) w) := by
      rw [isUpperPlace_placeConj_iff h]
      exact not_not.mpr hw
    simp [upperIndicator, hw, hc]
  · have hc : IsUpperPlace E (placeConj (E := E) (rationalPrimePlace p) w) :=
      (isUpperPlace_placeConj_iff h w).mpr hw
    by_cases hkl : k = l
    · subst hkl
      simp [upperIndicator, hw, hc]
    · have hkl' : Fin.rev l ≠ Fin.rev k := fun h' => hkl (Fin.rev_injective h').symm
      simp [upperIndicator, hw, hc, hkl, hkl']

/-- The splitting of the similitudes of a split chart by the upper indicator. -/
def chartSplitting (h : IsSplitAbovePrime E K p) :
    AlgebraInvolution.CentralExchangeSplitting
      (σ.rationalInvolution.baseChange (BaseField p)) (UpperMatrices E K n p) where
  idempotent := (chartEquiv c.charts).symm (upperIndicator E)
  idempotent_mul_self := by
    apply (chartEquiv c.charts).injective
    rw [map_mul, RingEquiv.apply_symm_apply, upperIndicator_mul_self]
  idempotent_mul_comm x := by
    apply (chartEquiv c.charts).injective
    rw [map_mul, map_mul, RingEquiv.apply_symm_apply, upperIndicator_mul_comm]
  involution_idempotent := by
    apply (chartEquiv c.charts).injective
    have h1 := transportedInvolution_upperIndicator c h
    rw [transportedInvolution] at h1
    rw [h1, map_sub, map_one, RingEquiv.apply_symm_apply]
  projection := (upperRestrict E).comp (chartEquiv c.charts).toRingHom
  lift y := (chartEquiv c.charts).symm (upperExtend E y)
  lift_mul y z := by rw [upperExtend_mul, map_mul]
  projection_lift y := by
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, upperRestrict_upperExtend]
  lift_projection x := by
    apply (chartEquiv c.charts).injective
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      RingEquiv.apply_symm_apply, upperExtend_upperRestrict, map_mul]

/-- At a split prime the group of the chart is `Π_{w upper} GL_n(K_w) × ℚ_p^×`: a point is
sent to its matrix coordinates at the upper places and to its multiplier. -/
def basePointsEquiv (h : IsSplitAbovePrime E K p) :
    LocalPoints σ (rationalPrimePlace p) ≃* (UpperMatrices E K n p)ˣ × (BaseField p)ˣ :=
  (chartSplitting c h).similitudesEquiv

omit [IsScalarTower E K A] in
theorem basePointsEquiv_fst_val (h : IsSplitAbovePrime E K p)
    (g : LocalPoints σ (rationalPrimePlace p))
    (w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w}) :
    ((basePointsEquiv c h g).1 : UpperMatrices E K n p) w =
      chartEquiv c.charts (g.1.1 : BaseField p ⊗[ℚ] A) w.1 :=
  rfl

omit [IsScalarTower E K A] in
theorem basePointsEquiv_snd (h : IsSplitAbovePrime E K p)
    (g : LocalPoints σ (rationalPrimePlace p)) :
    (basePointsEquiv c h g).2 = g.1.2 :=
  rfl

end Algebra

section Conjugacy

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}

omit [IsScalarTower E K A] in
/-- The geometric matrix components of a base point are its chart components, mapped by
the place embeddings. -/
theorem pointMatrices_baseGeometricPoints (C : GeometricChart c θ)
    (x : LocalPoints σ (rationalPrimePlace p)) (i : K →+* ℂ) :
    pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) (baseGeometricPoints x) i =
      (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) (harrisPlace p θ i)).map
        (C.placeEmbedding i) := by
  unfold pointMatrices
  rw [AlgebraInvolution.changeCoefficients_id]
  exact C.extendsChart (x.1.1 : BaseField p ⊗[ℚ] A) i

omit [IsScalarTower E K A] in
/-- Geometric conjugation preserves the characteristic polynomials of the geometric matrix
components. -/
theorem charpoly_pointMatrices_of_conj (C : GeometricChart c θ) (g y y' : GeometricPoints σ p)
    (hg : g⁻¹ * y' * g = y) (i : K →+* ℂ) :
    (pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y' i).charpoly =
      (pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y i).charpoly := by
  let ev : (PadicAlgCl p ⊗[ℚ] A) →* Matrix (Fin n) (Fin n) (PadicAlgCl p) :=
    ((Pi.evalRingHom _ i).comp C.coordinates.toRingHom).toMonoidHom
  let M : (Matrix (Fin n) (Fin n) (PadicAlgCl p))ˣ := Units.map ev g.1.1
  have hy : pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y i =
      (M⁻¹ : (Matrix (Fin n) (Fin n) (PadicAlgCl p))ˣ).val *
        pointMatrices C (AlgHom.id ℚ (PadicAlgCl p)) y' i * M.val := by
    rw [← hg]
    simp only [pointMatrices, AlgebraInvolution.changeCoefficients_id, AlgHom.id_apply]
    change ev (((g⁻¹ * y' * g).1.1 : (PadicAlgCl p ⊗[ℚ] A)ˣ) : PadicAlgCl p ⊗[ℚ] A) = _
    rw [show ((g⁻¹ * y' * g).1.1 : (PadicAlgCl p ⊗[ℚ] A)ˣ) = (g.1.1)⁻¹ * y'.1.1 * g.1.1 from rfl,
      Units.val_mul, Units.val_mul, map_mul, map_mul]
    rfl
  rw [hy]
  simp [Matrix.coe_units_inv]

omit [IsScalarTower E K A] in
/-- Stably conjugate base points have chart components with the same characteristic
polynomial at every place above `p`. -/
theorem charpoly_chart_of_isStablyConjugate (C : GeometricChart c θ)
    {x y : LocalPoints σ (rationalPrimePlace p)} (hxy : IsStablyConjugate x y)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (chartEquiv c.charts (y.1.1 : BaseField p ⊗[ℚ] A) w).charpoly =
      (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly := by
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ w
  obtain ⟨g, hg⟩ := hxy
  have h := charpoly_pointMatrices_of_conj C g _ _ hg i
  rw [pointMatrices_baseGeometricPoints, pointMatrices_baseGeometricPoints,
    Matrix.charpoly_map, Matrix.charpoly_map] at h
  exact Polynomial.map_injective _ (C.placeEmbedding i).injective h

/-- A regular semisimple base point has separable chart components at every place above
`p`. -/
theorem separable_chart_of_isRegularSemisimple (C : GeometricChart c θ)
    {x : LocalPoints σ (rationalPrimePlace p)} (hx : IsRegularSemisimple C x)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable := by
  obtain ⟨i, rfl⟩ := KottwitzDual.harrisPlace_surjective p θ w
  have h := hx i
  rw [pointMatrices_baseGeometricPoints, Matrix.charpoly_map] at h
  exact (Polynomial.separable_map (C.placeEmbedding i)).mp h

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Stably conjugate base points have the same multiplier. -/
theorem multiplier_eq_of_isStablyConjugate {x y : LocalPoints σ (rationalPrimePlace p)}
    (hxy : IsStablyConjugate x y) : (y.1.2 : BaseField p) = x.1.2 := by
  obtain ⟨g, hg⟩ := hxy
  have h2 : g.1.2⁻¹ * (baseGeometricPoints y).1.2 * g.1.2 = (baseGeometricPoints x).1.2 :=
    congrArg (fun z : GeometricPoints σ p => z.1.2) hg
  rw [mul_comm g.1.2⁻¹, mul_assoc, inv_mul_cancel, mul_one] at h2
  exact (baseEmbedding p).toRingHom.injective (congrArg Units.val h2)

/-- **Part 1 at a split prime.** At a regular semisimple element `gamma` of the group of
a split chart, any two elements stably conjugate to `gamma` are conjugate. -/
theorem stableClassIsConjugacyClassAt_of_split (hsplit : IsSplitAbovePrime E K p)
    (C : GeometricChart c θ) (gamma : LocalPoints σ (rationalPrimePlace p))
    (hreg : IsRegularSemisimple C gamma) : StableClassIsConjugacyClassAt gamma := by
  intro x x' hx hx'
  classical
  have hconj : ∀ w : {w : FinitePlacesAbove K (rationalPrimePlace p) // IsUpperPlace E w},
      ∃ z : GL (Fin n) (w.1.1.adicCompletion K),
        chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1 *
            (z : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) =
          (z : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) *
            chartEquiv c.charts (x'.1.1 : BaseField p ⊗[ℚ] A) w.1 := by
    intro w
    apply Langlands.TraceFormula.exists_units_conj_of_charpoly_separable
    · rw [charpoly_chart_of_isStablyConjugate C hx' w.1,
        charpoly_chart_of_isStablyConjugate C hx w.1]
    · rw [charpoly_chart_of_isStablyConjugate C hx w.1]
      exact separable_chart_of_isRegularSemisimple C hreg w.1
  choose z hz using hconj
  let u : (UpperMatrices E K n p)ˣ :=
    { val := fun w => (z w : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K))
      inv := fun w => ((z w)⁻¹ : GL (Fin n) (w.1.1.adicCompletion K))
      val_inv := by
        funext w
        exact Units.mul_inv (z w)
      inv_val := by
        funext w
        exact Units.inv_mul (z w) }
  refine ⟨(basePointsEquiv c hsplit).symm (u, 1), Subgroup.mem_top _, ?_⟩
  apply (basePointsEquiv c hsplit).injective
  rw [MonoidHom.id_apply, map_mul, map_mul, map_inv, MulEquiv.apply_symm_apply]
  apply Prod.ext
  · apply Units.ext
    funext w
    rw [Prod.fst_mul, Prod.fst_mul, Prod.fst_inv, Units.val_mul, Units.val_mul, Pi.mul_apply,
      Pi.mul_apply, basePointsEquiv_fst_val, basePointsEquiv_fst_val]
    change (((z w)⁻¹ : GL (Fin n) (w.1.1.adicCompletion K)) :
        Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) *
        chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w.1 *
        (z w : Matrix (Fin n) (Fin n) (w.1.1.adicCompletion K)) = _
    rw [mul_assoc, hz w, ← mul_assoc, Units.inv_mul, one_mul]
  · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, mul_one,
      basePointsEquiv_snd, basePointsEquiv_snd]
    exact Units.ext ((multiplier_eq_of_isStablyConjugate hx).trans
      (multiplier_eq_of_isStablyConjugate hx').symm)

end Conjugacy

end Langlands.Shimura.KottwitzLocal
