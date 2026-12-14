import Langlands.Covering.KazhdanPatterson.KPEllipticComparisonNorm
import Langlands.Covering.KazhdanPatterson.KPFiniteTraceCharacter

/-! # Norm and isolation in a finite discrete trace comparison -/

namespace Langlands.KazhdanPatterson

open MeasureTheory JacquetLanglands HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)
open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

private theorem single_weight {ι : Type} [Fintype ι] (m : ι → ℂ)
    (h : ∑ i, ‖m i‖ ^ 2 = 1) (i : ι) (hi : m i = 1) (a : ι → ℂ) :
    ∑ j, m j * a j = a i := by
  classical
  rw [Finset.sum_eq_single i]
  · rw [hi, one_mul]
  · intro j _ hji
    have hl := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ ({i, j} : Finset ι)) (f := fun k => ‖m k‖ ^ 2)
      (fun _ _ _ => sq_nonneg _)
    rw [h, Finset.sum_pair hji.symm, hi, norm_one] at hl
    have hz : ‖m j‖ = 0 := by nlinarith [sq_nonneg ‖m j‖]
    rw [norm_eq_zero.mp hz, zero_mul]
  · simp

/-- The normalized trace comparison forces norm one. A component with
coefficient one is a character lift on the entire regular power locus. -/
def KPFiniteTraceNormStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ r : ℕ, 0 < r →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    haveI : BorelSpace Q := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear r F) := borel _
    letI : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
    letI : MeasurableSpace G.Extension := borel _
    letI : BorelSpace G.Extension := ⟨rfl⟩
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ] [MeasurableSpace (Subgroup.center G.Extension)]
      [BorelSpace (Subgroup.center G.Extension)] (μ₀ : Measure Fˣ) [μ₀.IsHaarMeasure]
      (ν : Measure G.Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure (GeneralLinear r F)) (νZ : Measure (Subgroup.center G.Extension))
      (_ : μ.IsHaarMeasure), νZ.IsHaarMeasure ∧
    ∀ (μZ : Measure Q) [μZ.IsHaarMeasure] {W : Type} [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear r F) W) (hπ : IsSquareIntegrable π), π.IsIrreducible →
    ∀ ω : Fˣ →* ℂˣ, IsOpen (ω.ker : Set Fˣ) → HasScalarCharacter π GeneralLinear.scalar ω →
      (∀ z : rootsOfUnity n F, ω z.val = 1) →
    ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ G.Extension (V i))
      (hs : ∀ i, IsSquareIntegrableModCenter (ρ i) μZ),
    (∀ i, (ρ i).IsIrreducible) → (∀ i a v, ρ i (inl G a) v = (ε.val a : ℂ) • v) →
    (∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) →
    ∀ cρ : ∀ i, UnitaryCentralCharacter (ρ i), (∀ i j, (cρ i).character = (cρ j).character) →
    ∀ m : ι → ℂ,
    (∀ (f : SchwartzBruhat (GeneralLinear r F)) (ft : SchwartzBruhat G.Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage G n ∧ IsRegularSemisimple (projection G y)) →
      AreKPCentralAverageMatching hn K H c ε μ₀ νZ ω f ft →
      ∑ i, m i * Character.distribution ν (ρ i) (hs i).1 ft =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ.isAdmissible f) →
    (∑ i, ‖m i‖ ^ 2 = 1) ∧ (∀ i, m i = 1 → IsKPCharacterLift hn K H c D ε (ρ i) π)

set_option maxHeartbeats 1600000 in
theorem kpFiniteTraceNorm : KPFiniteTraceNormStatement := by
  classical
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro Q
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  let : MeasurableSpace G.Extension := borel _
  have : BorelSpace G.Extension := ⟨rfl⟩
  intro _ _ _ _ μ₀ _ ν _
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply, hilbertParameter_skew hζ hH x y, inv_inv, inv_mul_cancel]
  have hK (t u : Fin r → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun _ => hψ _) hskew t u
  have hG (t u : Fin r → Fˣ) : G (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    dsimp only [G]
    rw [CentralTwoCocycle.pointwiseMul_apply, hK, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  let := Fintype.ofFinite (rootsOfUnity n F)
  obtain ⟨μ, νZ, hμ, hνZ, hall⟩ := kpFiniteTraceCharacter.{0,0} hr hn hζ K H c hH hG D μ₀ ν
  refine ⟨μ, νZ, hμ, hνZ, ?_⟩
  intro μZ _ W _ _ π hπ hi ω ho hact hω ι _ V _ _ ρ hs hir hg hne cρ he m hcomp
  let d := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r
  let C := ((kpCharacterLiftConstant F r n c : ℂ)⁻¹)
  have hvals := hall ε ω ho π hπ.isAdmissible hi ρ (fun i => (hs i).1) Finset.univ m (d * C)
    (fun i _ => hir i) hcomp
  have hnorm : ∑ i, ‖m i‖ ^ 2 = 1 := by
    apply kpEllipticComparisonNorm F n hζ hn hA H hH r hr c hc ψ hψ D ε μZ π hπ hi ω hact hω
      ρ hs hir hg hne cρ he m
    intro x hx
    obtain ⟨a, b, ha, hb, hv⟩ := hvals x hx.1
    exact ⟨a, b, fun i => ha i (Finset.mem_univ _), hb, hv⟩
  refine ⟨hnorm, fun i hmi => ⟨hir i, hg i, hi, (hs i).1, hπ.isAdmissible, ?_⟩⟩
  intro x hx
  obtain ⟨a, b, ha, hb, hv⟩ := hvals x hx
  refine ⟨a i, b, ha i (Finset.mem_univ _), hb, ?_⟩
  have hd : d ≠ 0 := pow_ne_zero r (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne')
  rw [single_weight m hnorm i hmi a, mul_comm _ d, mul_assoc d, mul_assoc d C] at hv
  exact mul_left_cancel₀ hd hv

end Langlands.KazhdanPatterson
