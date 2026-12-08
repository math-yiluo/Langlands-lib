import Langlands.Shimura.PEL.HarrisKottwitzCentralizerCovolume
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzDivisionCentralizerSign
import Langlands.Shimura.PEL.HarrisKottwitzGeometricClassFiber
import Langlands.Shimura.PEL.HarrisKottwitzGeometricInvariance
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration

/-! # Stabilization of the Harris geometric trace expansion at infinity -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal Langlands.BaseChange Langlands.CentralSimple Langlands.Global
  Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "Gq" => (s).similitudes
local notation "G" => AlgebraInvolution.Points s ℝ
local notation "Gf" => (s).FiniteAdelicPoints
local notation "G₁" => normOne s
local notation "H" => QuotientPoints s
local notation "Γ" => rationalSubgroup s
local notation "γr" γ:max => (s).diagonalPoints ℝ γ
local notation "γf" γ:max => (s).finiteAdelicDiagonal γ
local notation "Cf" γ:max => twistedCentralizer (MonoidHom.id Gf) (γf γ)
local notation "prodHaar" μ:max mf:max =>
  Measure.map (fun x : G₁ × Gf => (x : H)) (Measure.prod μ mf)

private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

/-- The indices in the rational expansion with the given stable real class
and ordinary finite adelic class. -/
def GeometricSide.stableFiniteFiber {m : Measure H} {f : G → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s m f φ) (x : G) (y : Gf) : Finset (Fin S.count) :=
  Finset.univ.filter fun i => IsStablyConjugate D (γr (S.rep i)) x ∧ IsConj (γf (S.rep i)) y

omit [IsScalarTower E F A] in
@[simp]
theorem GeometricSide.mem_stableFiniteFiber {m : Measure H} {f : G → ℂ} {φ : Gf → ℂ}
    (S : GeometricSide s m f φ) (x : G) (y : Gf) (i : Fin S.count) :
    i ∈ S.stableFiniteFiber D x y ↔
      IsStablyConjugate D (γr (S.rep i)) x ∧ IsConj (γf (S.rep i)) y := by
  simp [GeometricSide.stableFiniteFiber]

private theorem sum_stableFiniteFiber_eq_sum_realFiniteFibers {m : Measure H}
    {f : G → ℂ} {φ : Gf → ℂ} {μ : Measure G₁} (S : GeometricSide s m f φ)
    {x : G} (M : StableClassMeasures D C μ x) (y : Gf) :
    (∑ i ∈ S.stableFiniteFiber D x y, S.term i) =
      ∑ k, ∑ i ∈ S.realFiniteFiber D (M.representatives k) y, S.term i := by
  let t (k : Fin M.size) := S.realFiniteFiber D (M.representatives k) y
  have hd : (↑(Finset.univ : Finset (Fin M.size)) : Set (Fin M.size)).PairwiseDisjoint t := by
    intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h₁ := ((S.mem_realFiniteFiber D (M.representatives j) y i).mp hi).1
    have h₂ := ((S.mem_realFiniteFiber D (M.representatives k) y i).mp hj).1
    exact M.distinct hjk (h₁.symm.trans h₂)
  have ht : Finset.univ.biUnion t = S.stableFiniteFiber D x y := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, t,
      GeometricSide.mem_stableFiniteFiber, GeometricSide.mem_realFiniteFiber]
    constructor
    · rintro ⟨k, hr, hf⟩
      exact ⟨(isStablyConjugate_of_isConj D hr).trans (M.inStableClass k).symm, hf⟩
    · rintro ⟨hr, hf⟩
      obtain ⟨k, hk⟩ := M.exhaustive _ hr.symm
      exact ⟨k, hk.symm, hf⟩
  rw [← ht, Finset.sum_biUnion hd]

set_option maxHeartbeats 2400000 in
/-- The contribution of a single stable real and ordinary finite class is a fixed
coefficient times the real stable orbital integral. The coefficient uses the finite
test, a common covolume and the common number of rational classes per ordinary real class. -/
theorem exists_coefficient_sum_stableFiniteFiber
    [SecondCountableTopology G₁] [SecondCountableTopology Gf] [DiscreteTopology Γ]
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    (hD : D.IsDivision) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (γ : Gq) (μ : Measure G₁) [μ.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    (M : StableClassMeasures D C μ (γr γ)) (hM : M.densityScale = 1)
    (μf : Measure (Cf γ)) [hμf : μf.IsHaarMeasure] [hμfr : μf.IsMulRightInvariant]
    (νf : Measure (LeftQuotient (Cf γ))) (hf : IsCompatible (Cf γ) mf μf νf)
    (d : TwistedGeometricMeasures Γ (MonoidHom.id H) (rationalPoint s γ) (prodHaar μ mf))
    (φ : Gf → ℂ) :
    ∃ a : ℂ, ∀ (f : G → ℂ) (S : GeometricSide s (prodHaar μ mf) f φ),
      (∑ i ∈ S.stableFiniteFiber D (γr γ) (γf γ), S.term i) =
        a * stableOrbitalIntegral D C M f := by
  let O (η : Gq) : OrbitalMeasures D C μ (γr η) M.densityScale := by
    rw [hM]
    exact Classical.choice (nonempty_normalized_orbitalMeasures D C μ _
      (isSemisimple_diagonalPoints_of_division D C hD η))
  obtain ⟨μ₁, _, hμ₁, ν, hν, _⟩ :=
    exists_rationalCovolume_mul_orbitalIntegral_of_isConj D C γ μ mf
      (isSemisimple_diagonalPoints_of_division D C hD γ) (IsConj.refl _)
      M.densityScale_pos (O γ) (O γ) μf νf hf d
  let σγ := centralizerSign D C (γr γ)
  let Iφ := orbitalIntegral (γf γ) νf φ
  let w := ((ν Set.univ).toReal : ℂ) * Iφ
  let m := Nat.card (D.RationalClassesAtRealAndFinite (γr γ) (γf γ))
  have hsquare : σγ * σγ = 1 := by
    simp only [σγ, centralizerSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]
  have hc : IsClosed (Cf γ : Set Gf) := isClosed_twistedCentralizer_id (γf γ)
  let : LocallyCompactSpace (Cf γ) := hc.locallyCompactSpace
  let : SecondCountableTopology (Cf γ) := TopologicalSpace.Subtype.secondCountableTopology _
  refine ⟨(m : ℂ) * w * σγ, fun f S => ?_⟩
  let I (k : Fin M.size) := orbitalIntegral (normalized s (M.representatives k))
    (M.orbital k).quotient (orbitalTest D (M.representatives k) f)
  have hterm (k : Fin M.size) (i : Fin S.count)
      (hi : i ∈ S.realFiniteFiber D (M.representatives k) (γf γ)) :
      S.term i = w * I k := by
    obtain ⟨hr, hfin⟩ := (S.mem_realFiniteFiber D (M.representatives k) (γf γ) i).mp hi
    let η := S.rep i
    have hstable : IsStablyConjugate D (γr γ) (γr η) :=
      (M.inStableClass k).trans (isStablyConjugate_of_isConj D hr.symm)
    obtain ⟨z, hz⟩ := isConj_iff.mp hfin.symm
    let x := z⁻¹
    have hx : twistedConj (MonoidHom.id Gf) x (γf γ) = γf η := by
      simpa only [x, twistedConj, MonoidHom.id_apply, inv_inv] using hz
    let ec := centralizerConjOfEq x (γf γ) (γf η) hx
    let eq := centralizerQuotientConjOfEq x (γf γ) (γf η) hx
    let μfη := μf.map ec
    let νfη := νf.map eq
    let : μfη.IsHaarMeasure := ec.isHaarMeasure_map μf
    let : μfη.IsMulRightInvariant := isMulRightInvariant_map ec μf
    have hfη : IsCompatible (Cf η) mf μfη νfη :=
      isCompatible_centralizerQuotientConjOfEq x (γf γ) (γf η) hx mf μf νf hf
    obtain ⟨μ₁η, _, hμ₁η, νη, hνη, heta⟩ :=
      exists_rationalCovolume_mul_orbitalIntegral_of_isConj D C η μ mf
        (M.semisimple k) hr.symm M.densityScale_pos (M.orbital k) (O η)
        μfη νfη hfη (S.termMeasures i)
    have hmass := rationalCentralizerCovolume_eq_of_finiteConj D C hcovol horders hD
      γ η hstable x hx μ (O γ) (O η) μ₁ μ₁η hμ₁ hμ₁η μf ν νη hν hνη
    have hOI : orbitalIntegral (γf η) νfη φ = Iφ :=
      orbitalIntegral_centralizerQuotientConjOfEq x (γf γ) (γf η) hx νf φ
    calc
      S.term i = (((νη Set.univ).toReal : ℂ) * orbitalIntegral (γf η) νfη φ) * I k :=
        heta f φ
      _ = w * I k := by rw [← hmass, hOI]
  rw [sum_stableFiniteFiber_eq_sum_realFiniteFibers D C S M]
  unfold stableOrbitalIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsign : centralizerSign D C (M.representatives k) = σγ :=
    (centralizerSign_eq_of_isStablyConjugate_diagonalPoints D C hD γ (M.inStableClass k)).symm
  rw [hsign]
  change _ = (m * w * σγ) * (σγ * I k)
  rw [show (m * w * σγ) * (σγ * I k) = m * (w * I k) by
    calc
      _ = (m * (w * I k)) * (σγ * σγ) := by ac_rfl
      _ = _ := by rw [hsquare, mul_one]]
  calc
    _ = ∑ _ ∈ S.realFiniteFiber D (M.representatives k) (γf γ), w * I k :=
      Finset.sum_congr rfl (hterm k)
    _ = (m : ℂ) * (w * I k) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      by_cases hI : I k = 0
      · simp [hI]
      by_cases hφ : Iφ = 0
      · simp [w, hφ]
      have hcard := S.card_realFiniteFiber D (M.representatives k) (γf γ)
        (M.orbital k).quotient νf hI hφ
      have hclasses := Nat.card_congr
        (D.rationalClassesAtRealAndFiniteEquiv C hD hrank hrep (M.inStableClass k) (γf γ))
      rw [hcard, ← hclasses]

private def stableFiniteClassSetoid : Setoid Gq where
  r γ η := IsStablyConjugate D (γr γ) (γr η) ∧ IsConj (γf γ) (γf η)
  iseqv :=
    ⟨fun _ => ⟨IsConj.refl _, IsConj.refl _⟩,
      fun h => ⟨h.1.symm, h.2.symm⟩, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩

set_option maxHeartbeats 2400000 in
/-- Equality of real stable orbital integrals implies equality of the rational geometric
expansions with the same finite test. The regrouping uses a finite union of the class pairs
appearing in either expansion. -/
theorem GeometricSide.value_eq_of_stableOrbitalIntegrals
    [SecondCountableTopology Gf] [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]
    (hcovol : UnitarySimilitudeInnerTwistCovolumeStatement)
    (horders : SimilitudeCongruenceVolumeOrderIndependenceStatement)
    (hrep : NumberFieldUnitaryConjugateRepresentativesStatement.{0})
    (hD : D.IsDivision) (hrank : 3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished)
    (μ : Measure G₁) [μ.IsHaarMeasure] (mf : Measure Gf) [mf.IsHaarMeasure]
    [mf.IsMulRightInvariant]
    {f₁ f₂ : G → ℂ} {φ : Gf → ℂ}
    (S₁ : GeometricSide s (prodHaar μ mf) f₁ φ)
    (S₂ : GeometricSide s (prodHaar μ mf) f₂ φ)
    (hstable : ∀ x : G, IsSemisimple D C x → ∀ M : StableClassMeasures D C μ x,
      M.densityScale = 1 → stableOrbitalIntegral D C M f₁ = stableOrbitalIntegral D C M f₂) :
    S₁.value = S₂.value := by
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne s
  let Q := Quotient (stableFiniteClassSetoid D)
  let q (γ : Gq) : Q := Quotient.mk _ γ
  let J := (Finset.univ.image fun i => q (S₁.rep i)) ∪
    (Finset.univ.image fun i => q (S₂.rep i))
  have hbase (j : Q) (hj : j ∈ J) : ∃ γ : Gq, q γ = j ∧
      Nonempty (TwistedGeometricMeasures Γ (MonoidHom.id H) (rationalPoint s γ) (prodHaar μ mf)) := by
    rcases Finset.mem_union.mp hj with h | h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨S₁.rep i, rfl, ⟨S₁.termMeasures i⟩⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨S₂.rep i, rfl, ⟨S₂.termMeasures i⟩⟩
  have hsum (f : G → ℂ) (S : GeometricSide s (prodHaar μ mf) f φ)
      (hmap : ∀ i, q (S.rep i) ∈ J) :
      S.value = ∑ j ∈ J, ∑ i ∈ Finset.univ.filter (fun i => q (S.rep i) = j), S.term i := by
    rw [S.value_eq_sum_term]
    exact (Finset.sum_fiberwise_of_maps_to (fun i _ => hmap i) S.term).symm
  have hm₁ (i : Fin S₁.count) : q (S₁.rep i) ∈ J :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hm₂ (i : Fin S₂.count) : q (S₂.rep i) ∈ J :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [hsum f₁ S₁ hm₁, hsum f₂ S₂ hm₂]
  refine Finset.sum_congr rfl fun j hj => ?_
  obtain ⟨γ, hγ, ⟨d⟩⟩ := hbase j hj
  have hfiber (f : G → ℂ) (S : GeometricSide s (prodHaar μ mf) f φ) :
      Finset.univ.filter (fun i => q (S.rep i) = j) =
        S.stableFiniteFiber D (γr γ) (γf γ) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, GeometricSide.mem_stableFiniteFiber,
      ← hγ]
    exact ⟨Quotient.exact, fun h => @Quotient.sound Gq (stableFiniteClassSetoid D) _ _ h⟩
  rw [hfiber f₁ S₁, hfiber f₂ S₂]
  have hsem := isSemisimple_diagonalPoints_of_division D C hD γ
  obtain ⟨l, g, hg, hd, he⟩ := exists_stableClass_representatives D C (γr γ) hsem
  have hgsem (i : Fin l) := isSemisimple_of_isStablyConjugate D C (hg i) hsem
  let M : StableClassMeasures D C μ (γr γ) :=
    { densityScale := 1
      densityScale_pos := zero_lt_one
      size := l
      representatives := g
      semisimple := hgsem
      inStableClass := hg
      distinct := hd
      exhaustive := he
      orbital := fun i =>
        Classical.choice (nonempty_normalized_orbitalMeasures D C μ (g i) (hgsem i))
      compactForm := fun e => Classical.choice (nonempty_normalized_compactFormMeasure D C (γr γ) e) }
  obtain ⟨μf, hr, hh, νf, hf⟩ := exists_finiteOrbitalMeasures_of_compact s γ mf
  obtain ⟨a, ha⟩ := exists_coefficient_sum_stableFiniteFiber D C hcovol horders hrep hD hrank
    γ μ mf M rfl μf (hμf := hh) (hμfr := hr) νf hf d φ
  rw [ha f₁ S₁, ha f₂ S₂, hstable (γr γ) hsem M rfl]

end Langlands.Shimura.KottwitzGlobal
