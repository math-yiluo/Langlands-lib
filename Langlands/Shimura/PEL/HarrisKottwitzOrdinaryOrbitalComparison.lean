import Langlands.Shimura.PEL.HarrisKottwitzGeometricStabilization
import Langlands.Shimura.PEL.HarrisRankTwoStableConjugacy

/-! # Geometric comparison when the real stable classes are ordinary classes -/

open MeasureTheory NumberField

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.BaseChange Langlands.TraceFormula Langlands.QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "s" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points s ℝ
local notation "Gq" => (s).similitudes
local notation "G₁" => normOne s
local notation "Gf" => (s).FiniteAdelicPoints
local notation "H" => QuotientPoints s
local notation "Γ" => rationalSubgroup s
local notation "γr" γ:max => (s).diagonalPoints ℝ γ
local notation "γf" γ:max => (s).finiteAdelicDiagonal γ
local notation "prodHaar" μ:max mf:max =>
  Measure.map (fun x : G₁ × Gf => (x : H)) (Measure.prod μ mf)

private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

/-- A family of rational representatives with their compatible geometric
measures. It can be used for any test whose support meets only these classes. -/
structure RationalGeometricRepresentatives (τ : AlgebraInvolution ℚ A)
    (μ : Measure (QuotientPoints τ)) where
  count : ℕ
  rep : Fin count → τ.similitudes
  distinct : ∀ i j, IsConj (rep i) (rep j) → i = j
  measures : ∀ i, TwistedGeometricMeasures (rationalSubgroup τ) (MonoidHom.id _)
    (rationalPoint τ (rep i)) μ

/-- Attach a test function to fixed rational representatives and measures. -/
def RationalGeometricRepresentatives.geometricSide {τ : AlgebraInvolution ℚ A}
    {μ : Measure (QuotientPoints τ)} (r : RationalGeometricRepresentatives τ μ)
    {f : τ.Points ℝ → ℂ} {φ : τ.FiniteAdelicPoints → ℂ}
    (h : ∀ γ : τ.similitudes,
      (∃ z, orbitTest τ f φ γ (z⁻¹ * rationalPoint τ γ * z) ≠ 0) →
        ∃ i, IsConj (r.rep i) γ) :
    GeometricSide τ μ f φ where
  count := r.count
  rep := r.rep
  distinct := r.distinct
  covers := h
  centralizerMeasure i := (r.measures i).centralizer
  rightInvariant i := (r.measures i).rightInvariant
  finiteOnCompacts i := (r.measures i).finiteOnCompacts
  openPos i := (r.measures i).openPos
  quotientMeasure i := (r.measures i).orbital
  rationalQuotientMeasure i := (r.measures i).rational
  compatible i := (r.measures i).orbital_compatible
  rationalCompatible i := (r.measures i).rational_compatible

set_option maxHeartbeats 1300000 in
/-- Equality of the ordinary real orbital integrals at the rational
representatives gives equality of the rational geometric sides with a common
finite test. The two sides can use the union of their rational classes,
with identical measures at each representative. -/
theorem GeometricSide.value_eq_of_ordinaryOrbitalIntegrals
    [SecondCountableTopology Gf] [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]
    (hD : D.IsDivision) (μ : Measure G₁) [μ.IsHaarMeasure]
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant]
    {f₁ f₂ : G → ℂ} {φ : Gf → ℂ}
    (S₁ : GeometricSide s (prodHaar μ mf) f₁ φ)
    (S₂ : GeometricSide s (prodHaar μ mf) f₂ φ)
    (hOrd : ∀ γ : Gq, ∀ O : OrbitalMeasures D C μ (γr γ) 1,
      orbitalIntegral (normalized s (γr γ)) O.quotient (orbitalTest D (γr γ) f₁) =
        orbitalIntegral (normalized s (γr γ)) O.quotient (orbitalTest D (γr γ) f₂)) :
    S₁.value = S₂.value := by
  classical
  let Q := Quotient (IsConj.setoid Gq)
  let q (γ : Gq) : Q := Quotient.mk _ γ
  let J := (Finset.univ.image fun i => q (S₁.rep i)) ∪
    (Finset.univ.image fun i => q (S₂.rep i))
  let e := (Fintype.equivFin {j : Q // j ∈ J}).symm
  have hbase (j : {j : Q // j ∈ J}) : ∃ γ : Gq, q γ = j.val ∧
      Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id H) (rationalPoint s γ)
        (prodHaar μ mf)) := by
    rcases Finset.mem_union.mp j.property with h | h
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨S₁.rep i, hi, ⟨S₁.termMeasures i⟩⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact ⟨S₂.rep i, hi, ⟨S₂.termMeasures i⟩⟩
  choose rep hrep hmeasure using hbase
  let R : RationalGeometricRepresentatives s (prodHaar μ mf) :=
    { count := Fintype.card {j : Q // j ∈ J}
      rep := fun i => rep (e i)
      distinct := fun i j h => e.injective (Subtype.ext
        ((hrep (e i)).symm.trans ((Quotient.sound h).trans (hrep (e j)))))
      measures := fun i => Classical.choice (hmeasure (e i)) }
  have covers (f : G → ℂ) (S : GeometricSide s (prodHaar μ mf) f φ)
      (hs : ∀ i, q (S.rep i) ∈ J) (γ : Gq)
      (h : ∃ z, orbitTest s f φ γ (z⁻¹ * rationalPoint s γ * z) ≠ 0) :
      ∃ i, IsConj (R.rep i) γ := by
    obtain ⟨i, hi⟩ := S.covers γ h
    let a : {j : Q // j ∈ J} := ⟨q (S.rep i), hs i⟩
    have hq : q (rep (e (e.symm a))) = q γ := by
      rw [e.apply_symm_apply, hrep a]
      exact Quotient.sound hi
    exact ⟨e.symm a, Quotient.exact hq⟩
  let T₁ := R.geometricSide (covers f₁ S₁
    (fun i => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let T₂ := R.geometricSide (covers f₂ S₂
    (fun i => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne s
  let ep : G₁ × Gf ≃ₜ* H := ⟨MulEquiv.refl _, continuous_id, continuous_id⟩
  let : (prodHaar μ mf : Measure H).IsMulLeftInvariant :=
    isMulLeftInvariant_map (μ := μ.prod mf) ep.toMonoidHom.toMulHom
      ep.continuous.measurable ep.surjective
  have hv₁ := GeometricSide.value_eq D C (μH := (prodHaar μ mf : Measure H)) S₁ T₁
  have hv₂ := GeometricSide.value_eq D C (μH := (prodHaar μ mf : Measure H)) S₂ T₂
  rw [hv₁, hv₂,
    GeometricSide.value_eq_sum_term, GeometricSide.value_eq_sum_term]
  refine Finset.sum_congr rfl fun i _ => ?_
  let γ := R.rep i
  have hγ := isSemisimple_diagonalPoints_of_division D C hD γ
  obtain ⟨O⟩ := nonempty_normalized_orbitalMeasures D C μ (γr γ) hγ
  obtain ⟨ν, _, _, νf, hf⟩ := exists_finiteOrbitalMeasures_of_compact s γ mf
  obtain ⟨_, _, _, _, _, hterm⟩ :=
    exists_rationalCovolume_mul_orbitalIntegral_of_isConj D C γ μ mf hγ
      (IsConj.refl _) zero_lt_one O O ν νf hf (R.measures i)
  change (R.measures i).term (orbitTest s f₁ φ γ) =
    (R.measures i).term (orbitTest s f₂ φ γ)
  rw [hterm f₁ φ, hterm f₂ φ, hOrd γ O]

/-- In rank two at a single real place each stable sum has one term.
Equal stable orbital integrals with a common finite test therefore
give equal geometric sides. -/
theorem GeometricSide.value_eq_of_stableOrbitalIntegrals_rankTwo
    [SecondCountableTopology Gf] [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]
    (hD : D.IsDivision) (hn : n = 2) (hplace : ∀ τ, τ = C.distinguished)
    (μ : Measure G₁) [μ.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    [mf.IsMulRightInvariant]
    {f₁ f₂ : G → ℂ} {φ : Gf → ℂ}
    (S₁ : GeometricSide s (prodHaar μ mf) f₁ φ)
    (S₂ : GeometricSide s (prodHaar μ mf) f₂ φ)
    (hstable : ∀ x : G, IsSemisimple D C x → ∀ M : StableClassMeasures D C μ x,
      M.densityScale = 1 → stableOrbitalIntegral D C M f₁ = stableOrbitalIntegral D C M f₂) :
    S₁.value = S₂.value := by
  refine GeometricSide.value_eq_of_ordinaryOrbitalIntegrals D C hD μ mf S₁ S₂ ?_
  intro γ O
  let x := γr γ
  have hx := isSemisimple_diagonalPoints_of_division D C hD γ
  let M : StableClassMeasures D C μ x :=
    { densityScale := 1
      densityScale_pos := zero_lt_one
      size := 1
      representatives := fun _ => x
      semisimple := fun _ => hx
      inStableClass := fun _ => IsConj.refl _
      distinct := fun i j hij => absurd (Subsingleton.elim i j) hij
      exhaustive := fun y hy =>
        ⟨0, isConj_of_isStablyConjugate_rankTwo D C hn hplace hx hy⟩
      orbital := fun _ => O
      compactForm := fun he => Classical.choice (nonempty_normalized_compactFormMeasure D C x he) }
  have h := hstable x hx M rfl
  change (∑ _ : Fin 1, centralizerSign D C x *
      orbitalIntegral (normalized s x) O.quotient (orbitalTest D x f₁)) =
    (∑ _ : Fin 1, centralizerSign D C x *
      orbitalIntegral (normalized s x) O.quotient (orbitalTest D x f₂)) at h
  rw [Fin.sum_univ_one, Fin.sum_univ_one] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

end Langlands.Shimura.KottwitzGlobal
