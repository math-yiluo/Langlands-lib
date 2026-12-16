import Langlands.TraceFormula.GeneralLinearDiscreteSeriesGlobalTest
import Langlands.Global.AdelicSplitCenterQuotient

/-! # Isolating a rational orbit by shrinking the archimedean kernel -/

noncomputable section
set_option autoImplicit false
universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.JacquetLanglands
open HarmonicAnalysis.Distribution (charpoly_eq_of_coeff_eq)
open BaseChange.SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

section Cut

variable (K : Type u) [Field K] [NumberField K] (n : ℕ)

/-- A neighborhood of the entire fiber above the archimedean component of a
regular rational matrix excludes all other rational conjugacy classes. -/
theorem kpOpenRationalCut (q₀ : RationalGL K n) (hreg : IsRegularSemisimple q₀) :
    ∃ U : Set (AdelicGL K n), IsOpen U ∧
      (∀ x, AdelicGL.infinite K n x = AdelicGL.infinite K n (AdelicGL.rational K n q₀) → x ∈ U) ∧
      ∀ (q : RationalGL K n) (x : AdelicGL K n),
        x⁻¹ * AdelicGL.rational K n q * x ∈ U → ∃ y : RationalGL K n, y⁻¹ * q * y = q₀ := by
  let C : (Fin n → principalAdeles K) → (Fin n → Adeles K) := fun a j => (a j).val
  have he : Topology.IsClosedEmbedding C := Topology.IsClosedEmbedding.piMap
    (fun _ => (principalAdeles_isClosed K).isClosedEmbedding_subtypeVal)
  let : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  let d (q : RationalGL K n) (j : Fin n) : principalAdeles K :=
    ⟨algebraMap K (Adeles K) (q.val.charpoly.coeff j), ⟨_, rfl⟩⟩
  have hd (q : RationalGL K n) : coefficients (AdelicGL.rational K n q) = C (d q) := by
    funext j
    change (q.val.map (algebraMap K (Adeles K))).charpoly.coeff j = _
    rw [Matrix.charpoly_map, Polynomial.coeff_map]
  let bad := d '' {q : RationalGL K n | q.val.charpoly ≠ q₀.val.charpoly}
  have hcl : IsClosed (C '' bad) := he.isClosedMap _ (isClosed_discrete _)
  refine ⟨coefficients ⁻¹' (C '' bad)ᶜ, hcl.isOpen_compl.preimage continuous_coefficients, ?_, ?_⟩
  · intro x hx
    rintro ⟨_, ⟨q, hq, rfl⟩, heq⟩
    rw [← hd] at heq
    apply hq
    apply charpoly_eq_of_coeff_eq
    intro j
    let p : Adeles K →+* InfiniteAdeles K := RingHom.fst _ _
    have hp (g : AdelicGL K n) : coefficients (AdelicGL.infinite K n g) j = p (coefficients g j) := by
      change (g.val.map p).charpoly.coeff j = p (g.val.charpoly.coeff j)
      rw [Matrix.charpoly_map, Polynomial.coeff_map]
    have hh : p (C (d q) j) = p (C (d q₀) j) := by
      rw [← hd, ← hd, heq, ← hp, ← hp, hx]
    exact (p.comp (algebraMap K (Adeles K))).injective hh
  · intro q x hx
    have hchar : q.val.charpoly = q₀.val.charpoly := by
      by_contra hne
      apply hx
      exact ⟨d q, ⟨q, hne, rfl⟩, ((coefficients_conj x _).trans (hd q)).symm⟩
    obtain ⟨y, hy⟩ := BaseChange.exists_matrix_conj_of_charpoly_eq_of_separable q₀.val q.val hreg hchar
    have hy' : y * q₀ * y⁻¹ = q := Units.ext hy
    refine ⟨y, ?_⟩
    rw [← hy']
    group

theorem kpKernelInOpen (g₀ : InfiniteAdelicGL K n) (U : Set (InfiniteAdelicGL K n))
    (hU : IsOpen U) (hg : g₀ ∈ U) :
    ∃ a : ArchimedeanGL.SmoothCompactKernel K n,
      (∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n a g)) ∧
      0 < (ArchimedeanGL.kernelToContinuousMap K n a g₀).re ∧
      ∀ g, ArchimedeanGL.kernelToContinuousMap K n a g ≠ 0 → g ∈ U := by
  let := ArchimedeanGL.borelMeasurableSpace K n
  have := ArchimedeanGL.borelMeasurableSpace_borelSpace K n
  have h : (fun x => x * g₀) ⁻¹' U ∈ 𝓝 (1 : InfiniteAdelicGL K n) :=
    (hU.preimage (continuous_id.mul continuous_const)).mem_nhds (by simpa)
  obtain ⟨κ, hs, hnn, hpos, -⟩ := ArchimedeanGL.normalizedCompactKernel K n
    (Measure.haar : Measure (InfiniteAdelicGL K n)) _ h
  refine ⟨⟨ArchimedeanGL.smoothRightAction K n g₀⁻¹ κ.val, ?_⟩, fun g => hnn (g * g₀⁻¹), ?_, ?_⟩
  · change HasCompactSupport (fun x => κ.val.val (x * g₀⁻¹))
    exact κ.property.comp_homeomorph (Homeomorph.mulRight g₀⁻¹)
  · change 0 < (κ.val.val (g₀ * g₀⁻¹)).re
    rw [mul_inv_cancel]
    exact hpos
  · intro g hne
    have hm : g * g₀⁻¹ * g₀ ∈ U := hs (subset_tsupport κ.val.val (a := g * g₀⁻¹) hne)
    simpa using hm

end Cut

attribute [local instance] globalTestIsAffine globalTestSmooth

set_option hygiene false in
local notation "GLₙ" => GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)

/-- A single archimedean kernel isolates the given rational class for all positive
split averages when the finite support lies on the indicated norm-one slice. -/
def KPArchimedeanOrbitIsolationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ)
    (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ GLₙ)
    (_hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
    (I : Type u) [Fintype I] (_e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of K)) I)
    (q₀ : RationalGroupPoints K GLₙ),
    IsRegularSemisimple (GeneralLinearGroupPoints.rationalEquiv K n q₀) →
    ∀ b : CompactFiniteGLTest K n,
    let E := GeneralLinearGroupPoints.adelicHomeomorph K n
    let g₀ := AdelicGL.infinite K n (AdelicGL.rational K n
      (GeneralLinearGroupPoints.rationalEquiv K n q₀))
    (∀ y ∈ tsupport b.val, E.symm (AdelicGL.pair K n g₀ y) ∈ normOneSubgroup K GLₙ) →
    ∃ a : ArchimedeanGL.SmoothCompactKernel K n,
      (∀ g, IsNonnegReal (ArchimedeanGL.kernelToContinuousMap K n a g)) ∧
      0 < (ArchimedeanGL.kernelToContinuousMap K n a g₀).re ∧
      ∀ ρ : Measure (intrinsicSubgroup K T),
      let fOne := normOnePositiveAverage K GLₙ T i ρ (fun g => adelicTestTensor K n a b (E g))
      ∀ q : rationalNormOneSubgroup K GLₙ,
        (∃ x : normOneSubgroup K GLₙ, fOne (x⁻¹ * q.val * x) ≠ 0) →
        IsTwistedConjugate (rationalNormOneSubgroup K GLₙ) (MonoidHom.id (normOneSubgroup K GLₙ))
          q.val (rationalNormOne K GLₙ q₀)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem kpArchimedeanOrbitIsolation : KPArchimedeanOrbitIsolationStatement.{u} := by
  intro K _ _ n T i hi _ I _ e q₀ hreg b E g₀ hpair
  let H := normOneSubgroup K GLₙ
  let j := GeneralLinearGroupPoints.rationalEquiv K n
  let R := normOneFactor K GLₙ T i hi I e
  obtain ⟨U, hU, hfiber, hcut⟩ := kpOpenRationalCut K n (j q₀) hreg
  let p : InfiniteAdelicGL K n × FiniteAdelicGL K n → AdelicGL K n := fun z =>
    E (R (E.symm (AdelicGL.pair K n z.1 z.2)))
  have hp : Continuous p := E.continuous.comp (continuous_subtype_val.comp
    ((continuous_normOneFactor K GLₙ T i hi I e).comp
      (E.symm.continuous.comp (AdelicGL.continuous_pair K n))))
  have hsub : {g₀} ×ˢ tsupport b.val ⊆ p ⁻¹' U := by
    rintro ⟨g, y⟩ ⟨hg, hy⟩
    change g = g₀ at hg
    subst g
    let z : H := ⟨_, hpair y hy⟩
    apply hfiber
    change AdelicGL.infinite K n (E (normOneFactor K GLₙ T i hi I e z.val)) = _
    rw [normOneFactor_normOne]
    change AdelicGL.infinite K n (E (E.symm (AdelicGL.pair K n g₀ y))) = _
    rw [E.apply_symm_apply, AdelicGL.infinite_pair]
  obtain ⟨V, W, hV, -, h₀, hb, hVW⟩ := generalized_tube_lemma isCompact_singleton b.property
    (hU.preimage hp) hsub
  obtain ⟨a, hnn, hpos, ha⟩ := kpKernelInOpen K n g₀ V hV (h₀ rfl)
  refine ⟨a, hnn, hpos, ?_⟩
  rintro ρ fOne q ⟨x, hx⟩
  let z : H := x⁻¹ * q.val * x
  let f := fun g => adelicTestTensor K n a b (E g)
  obtain ⟨t, ht⟩ : ∃ t : intrinsicSubgroup K T,
      f (positivePointMap K GLₙ T i t * z.val) ≠ 0 := by
    by_contra! hall
    apply hx
    change ∫ t, f (positivePointMap K GLₙ T i t * z.val) ∂ρ = 0
    simp only [hall, integral_zero]
  let y := positivePointMap K GLₙ T i t * z.val
  have hy : R y = z := congrArg Prod.snd
    ((normOneDecompositionEquiv K GLₙ T i hi I e).symm_apply_apply (t, z))
  change ArchimedeanGL.kernelToContinuousMap K n a (AdelicGL.infinite K n (E y)) *
    b.val (AdelicGL.finite K n (E y)) ≠ 0 at ht
  have hz := hVW (a := (AdelicGL.infinite K n (E y), AdelicGL.finite K n (E y)))
    ⟨ha _ (left_ne_zero_of_mul ht), hb (subset_tsupport b.val (right_ne_zero_of_mul ht))⟩
  change E (R (E.symm (AdelicGL.pair K n (AdelicGL.infinite K n (E y))
    (AdelicGL.finite K n (E y))))) ∈ U at hz
  rw [AdelicGL.pair_projections, E.symm_apply_apply, hy] at hz
  obtain ⟨r, hr⟩ : ∃ r, rationalNormOne K GLₙ r = q.val := q.property
  change E ((x⁻¹ * q.val * x : H).val) ∈ U at hz
  rw [← hr, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv] at hz
  change E (x.val⁻¹ * AdelicGroupPoints.rational K GLₙ r * x.val) ∈ U at hz
  rw [map_mul E, map_mul E, map_inv E, GeneralLinearGroupPoints.adelicHomeomorph_rational] at hz
  obtain ⟨c, hc⟩ := hcut (j r) (E x.val) hz
  refine ⟨rationalNormOne K GLₙ (j.symm c), ⟨j.symm c, rfl⟩, ?_⟩
  change (rationalNormOne K GLₙ (j.symm c))⁻¹ * q.val * rationalNormOne K GLₙ (j.symm c) =
    rationalNormOne K GLₙ q₀
  rw [← hr, ← map_inv, ← map_mul, ← map_mul]
  apply congrArg (rationalNormOne K GLₙ)
  apply j.injective
  simpa only [map_mul, map_inv, MulEquiv.apply_symm_apply] using hc

end Langlands.TraceFormula
