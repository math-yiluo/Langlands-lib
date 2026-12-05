import Langlands.Analysis.Local.UnitQuotientAverageCutoff
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Spherical
import Langlands.HarmonicAnalysis.UnitConjugation.CartanAverageSupport
import Langlands.HarmonicAnalysis.UnitConjugation.CartanConjugatorHeight
import Langlands.HarmonicAnalysis.UnitConjugation.CentralQuotientConjugation
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticFourierUpperFiber
import Langlands.HarmonicAnalysis.UnitConjugation.LeftRegularAlgebraNorm
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanNeighborhood

/-! # Stabilization of elliptic Fourier truncations on a regular Cartan saturation -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function HarishChandraSchwartz IdempotentCentralizer MeasureTheory QuotientIntegration Set

universe u v

/-- On compact regular Cartan parameters and their conjugates, a polynomial
function of the reciprocal discriminant bounds the effective quotient cutoff. -/
def EllipticFourierCartanCutoffStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : CompleteSpace F := LocalGalois.localNormedField_complete F
    letI : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
    letI : NormedRing A := leftRegularNormedRing (Module.finBasis F A)
    letI : NormedAlgebra F A := leftRegularNormedAlgebra (Module.finBasis F A)
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : ProperSpace A := FiniteDimensional.proper F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    let C := unitQuotientNormExhaustion (Subgroup.center Aˣ)
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ {y | IsEllipticElement y} →
      let f := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
      ∃ (M : ℝ) (N : ℕ), 1 ≤ M ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
        ∀ Y ∈ K, (∃ w : Aˣ, conjugationHomeomorph w y = Y) →
          let d := ⌈M * (max 1 ‖adjointEta F y‖⁻¹) ^ N⌉₊
          let h (q : Q) := f (centralQuotientConjugation F q Y)
          ∀ n : ℕ, (∫ q in C n, h q ∂ν) = (∫ q in C (min n d), h q ∂ν) ∧
            ‖∫ q in C n, h q ∂ν‖ ≤ ∫ q in C d, ‖h q‖ ∂ν

/-- The Cartan cutoff also applies to a continuous weight on the central quotient
that is invariant under right shifts by an open identity neighborhood. -/
def EllipticFourierWeightedCartanCutoffStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (A : Type v) [Ring A] [Nontrivial A] [Algebra F A] [FiniteDimensional F A]
    [IsSemisimpleRing A] [TopologicalSpace A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    letI : CompleteSpace F := LocalGalois.localNormedField_complete F
    letI : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
    letI : NormedRing A := leftRegularNormedRing (Module.finBasis F A)
    letI : NormedAlgebra F A := leftRegularNormedAlgebra (Module.finBasis F A)
    letI : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
    letI : ProperSpace A := FiniteDimensional.proper F A
    let Q := Aˣ ⧸ Subgroup.center Aˣ
    let C := unitQuotientNormExhaustion (Subgroup.center Aˣ)
    ∀ [MeasurableSpace Q] [BorelSpace Q] (ν : Measure Q) [ν.IsHaarMeasure]
      (w : Q → ℂ), Continuous w →
      ∀ V : Set Aˣ, IsOpen V → (1 : Aˣ) ∈ V →
      (∀ (q : Q) (t : Aˣ), t ∈ V → w (q * (t : Q)) = w q) →
      ∀ (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hB : IsInvariantPairing B)
      (μ : AdditiveHaarMeasure A) (g : SchwartzBruhat A),
      support (g : A → ℂ) ⊆ {y | IsEllipticElement y} →
      let f := pairingFourierSB ψ hB.isSymm hB.nondegenerate μ g
      ∀ x ∈ regularSet F A, ∀ K : Set A, IsCompact K →
      ∃ (M : ℝ) (N : ℕ), 1 ≤ M ∧ ∀ y ∈ K, y ∈ regularSet F A → Commute x y →
        ∀ Y ∈ K, (∃ a : Aˣ, conjugationHomeomorph a y = Y) →
          let d := ⌈M * (max 1 ‖adjointEta F y‖⁻¹) ^ N⌉₊
          let h (q : Q) := w q * f (centralQuotientConjugation F q Y)
          ∀ n : ℕ, (∫ q in C n, h q ∂ν) = (∫ q in C (min n d), h q ∂ν) ∧
            ‖∫ q in C n, h q ∂ν‖ ≤ ∫ q in C d, ‖h q‖ ∂ν

set_option maxHeartbeats 850000 in
theorem ellipticFourierWeightedCartanCutoff : EllipticFourierWeightedCartanCutoffStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let b := Module.finBasis F A
  let : NormedRing A := leftRegularNormedRing b
  let : NormedAlgebra F A := leftRegularNormedAlgebra b
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : ProperSpace A := FiniteDimensional.proper F A
  let : IsUltrametricDist A := leftRegularNormedRing_ultrametric b
  intro Q C _ _ ν _ W hW V hV hVOne hWShift ψ B hB μ g hg f x hx K hK
  have : Nonempty (Fin (Module.finrank F A)) :=
    Fin.pos_iff_nonempty.mp (Module.finrank_pos (R := F) (M := A))
  have hSize (u : Aˣ) : Langlands.Archimedean.unitHeight u = glNorm (leftRegularUnitMatrix b u) := by
    change max 1 (max ‖(u : A)‖ ‖((u⁻¹ : Aˣ) : A)‖) = _
    rw [leftRegularAlgebraNorm (F := F) (A := A) b u, max_eq_right (one_le_glNorm _)]
  obtain ⟨a, ha⟩ := NormedField.exists_one_lt_norm F
  let π := Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha))
  have hπ : 1 < ‖(π : F)‖ := ha
  obtain ⟨I, hI, p, hp, _, hpx, T, hT, _, hCover⟩ := cartanScalarCoordinates F A x hx π hπ
  let : Fintype I := hI
  let K' := K ∪ tsupport (f : A → ℂ)
  have hK' : IsCompact K' := hK.union f.hasCompactSupport
  obtain ⟨M₀, N₀, hM₀, hHeight⟩ := cartanConjugatorHeight F A b x hx K' hK'
  obtain ⟨T₀, hT₀⟩ := hT.exists_bound_of_continuousOn Langlands.Archimedean.continuous_unitHeight.continuousOn
  let Tcap := max 1 T₀
  have hTcap : 1 ≤ Tcap := le_max_left _ _
  let YK : Set A := K ∩ {y | Commute x y}
  have hYK : IsCompact YK := hK.inter_right
    (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
  let radius (y : A) : ℝ := max 1 ‖adjointEta F y‖⁻¹
  have hFactor (y : A) (hy : y ∈ YK) (hyReg : y ∈ regularSet F A)
      (_ : ∀ i, Commute (p i) y) (u : Aˣ) (hu : f (conjugationHomeomorph u y) ≠ 0) :
      ∃ (c : Aˣ) (n : I → ℤ), Langlands.Archimedean.unitHeight c ≤ M₀ * Tcap * radius y ^ N₀ ∧
        u = c * idempotentScalarUnits F hp (fun i => π ^ n i) := by
    have hSupp : conjugationHomeomorph u y ∈ K' := Or.inr (subset_tsupport _ hu)
    obtain ⟨w, hw, hwSize⟩ := hHeight y (Or.inl hy.1) hyReg hy.2 u hSupp
    have hEq : conjugationHomeomorph w y = conjugationHomeomorph u y := hw
    let v := w⁻¹ * u
    have hFix : conjugationHomeomorph v y = y := by
      rw [show v = w⁻¹ * u from rfl, conjugationHomeomorph_mul, ← hEq,
        ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
    let yC : Subalgebra.centralizer F {x} :=
      ⟨y, (mem_centralizer_singleton_iff F).2 hy.2⟩
    have hv : v ∈ conjugationCentralizer x := by
      rw [← ((regularCartanNeighborhood F A x hx).2 yC hyReg).2.1]
      apply (mem_conjugationCentralizer_iff y v).2
      calc
        _ = conjugationHomeomorph v y * (v : A) := by
          simp only [conjugationHomeomorph_apply, mul_assoc, Units.inv_mul, mul_one]
        _ = _ := by rw [hFix]
    obtain ⟨t, ht, n, hn⟩ := hCover v hv
    refine ⟨w * t, n, ?_, ?_⟩
    · have hw' : Langlands.Archimedean.unitHeight w ≤ M₀ * radius y ^ N₀ := (hSize w).trans_le hwSize
      have ht' : Langlands.Archimedean.unitHeight t ≤ Tcap :=
        (le_abs_self _).trans (((Real.norm_eq_abs _ ▸ hT₀ t ht)).trans (le_max_right _ _))
      calc
        _ ≤ Langlands.Archimedean.unitHeight w * Langlands.Archimedean.unitHeight t := Langlands.Archimedean.unitHeight_mul_le _ _
        _ ≤ (M₀ * radius y ^ N₀) * Tcap :=
          mul_le_mul hw' ht' (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight t)) (by positivity)
        _ = _ := by ring
    · have hu' : u = w * v := (mul_inv_cancel_left w u).symm
      rw [hu', hn, mul_assoc]
  have hCusp (y : A) (_ : y ∈ YK) (hy : y ∈ regularSet F A) (_ : ∀ i, Commute (p i) y)
      (e : A) (he : IsIdempotentElem e) (hne : e ∉ Subalgebra.center F A)
      (z : Subalgebra.centralizer F {e}) (hz : (z : A) = y)
      (σ : Measure (offDiagonalCorner F e)) [σ.IsAddHaarMeasure] (a : Aˣ) :
      (∫ t : offDiagonalCorner F e,
        f (conjugationHomeomorph (a * (upperCornerUnit F he t)⁻¹) (z : A)) ∂σ) = 0 := by
    have hzReg : (z : A) ∈ regularSet F A := hz ▸ hy
    simpa only [f, conjugationHomeomorph_mul, conjugationHomeomorph_apply (upperCornerUnit F he _)⁻¹,
      inv_inv] using ellipticFourierUpperFiber F A e he hne ψ B hB μ σ g hg a z hzReg
  obtain ⟨U, hU, hUV, hSmall, M, N, P, hM, hSupport⟩ :=
    cartanAverageSupportIn F hp V hV hVOne π hπ YK hYK f
      (M₀ * Tcap) N₀ (one_le_mul_of_one_le_of_one_le hM₀ hTcap) hFactor hCusp
  refine ⟨M * M₀ ^ P, N + N₀ * P, one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hM₀), ?_⟩
  intro y hy hyReg hxy Y hY hConj d h n
  obtain ⟨u, hu⟩ := hConj
  obtain ⟨w, hw, hwSize⟩ := hHeight y (Or.inl hy) hyReg hxy u (show conjugationHomeomorph u y ∈ K' from
    hu ▸ Or.inl hY)
  have hwY : conjugationHomeomorph w y = Y := (show conjugationHomeomorph w y =
    conjugationHomeomorph u y from hw).trans hu
  have hwSize' : Langlands.Archimedean.unitHeight w ≤ M₀ * radius y ^ N₀ := (hSize w).trans_le hwSize
  have hpy (i : I) : Commute (p i) y := by
    have hi : p i ∈ Subalgebra.centralizer F {x} := (mem_centralizer_singleton_iff F).2 (hpx i).symm
    rw [centralizer_eq_of_commuting_regular hx hyReg hxy] at hi
    exact ((mem_centralizer_singleton_iff F).1 hi).symm
  obtain ⟨H, hH, hHconj, hBound⟩ := hSupport y ⟨hy, hxy⟩ hyReg hpy w
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH
  have : IsTopologicalGroup H := inferInstanceAs (IsTopologicalGroup H.toSubgroup)
  have hVal := Units.isOpenEmbedding_val (R := A)
  have : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  have : SecondCountableTopology H :=
    (_root_.Topology.IsEmbedding.subtypeVal (p := fun u : Aˣ => u ∈ H)).secondCountableTopology
  have : T2Space Aˣ := hVal.isEmbedding.t2Space
  have : T2Space H := inferInstanceAs (T2Space H.toSubgroup)
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  let σ := normalizedHaar H
  have : IsProbabilityMeasure σ := inferInstanceAs (IsProbabilityMeasure (normalizedHaar H))
  have : σ.IsMulLeftInvariant := inferInstanceAs (normalizedHaar H).IsMulLeftInvariant
  have : σ.IsMulRightInvariant := inferInstanceAs (normalizedHaar H).IsMulRightInvariant
  let t (k : H) := w * (k : Aˣ) * w⁻¹
  have ht : Continuous t := (continuous_const.mul continuous_subtype_val).mul continuous_const
  let h₀ (q : Q) := f (centralQuotientConjugation F q Y)
  have hh₀ : Continuous h₀ :=
    f.continuous.comp ((continuous_centralQuotientConjugation F).comp
      (continuous_id.prodMk continuous_const))
  have hh : Continuous h := hW.mul hh₀
  have hRad : M * radius y ^ N * Langlands.Archimedean.unitHeight w ^ P ≤ (d : ℝ) := calc
    _ ≤ M * radius y ^ N * (M₀ * radius y ^ N₀) ^ P :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (zero_le_one.trans (Langlands.Archimedean.one_le_unitHeight w)) hwSize' _) (by positivity)
    _ = (M * M₀ ^ P) * radius y ^ (N + N₀ * P) := by
      rw [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := Nat.le_ceil _
  have hAvg₀ (q : Q) (hq : q ∉ C d) : (∫ k, h₀ (q * (t k : Q)) ∂σ) = 0 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    have hEq (k : H) : h₀ ((a : Q) * (t k : Q)) =
        f (conjugationHomeomorph (a * w * (k : Aˣ)) y) := by
      dsimp only [h₀]
      rw [← QuotientGroup.mk_mul, ← hwY]
      change f (conjugationHomeomorph (a * t k) (conjugationHomeomorph w y)) = _
      rw [← conjugationHomeomorph_mul]
      have hUnit : a * t k * w = a * w * (k : Aˣ) := by simp [t, mul_assoc]
      rw [hUnit]
    by_contra! hNonzero
    simp_rw [hEq] at hNonzero
    obtain ⟨v, hv, hEq⟩ := hBound σ a hNonzero
    exact hq ⟨v, (show max ‖(v : A)‖ ‖((v⁻¹ : Aˣ) : A)‖ ≤
      M * radius y ^ N * Langlands.Archimedean.unitHeight w ^ P from hv).trans hRad, hEq⟩
  have hAvg (q : Q) (hq : q ∉ C d) : (∫ k, h (q * (t k : Q)) ∂σ) = 0 := by
    have hEq (k : H) : h (q * (t k : Q)) = W q * h₀ (q * (t k : Q)) := by
      change W (q * (t k : Q)) * h₀ (q * (t k : Q)) = _
      rw [hWShift q (t k) (hUV (hHconj k))]
    simp_rw [hEq, integral_const_mul, hAvg₀ q hq, mul_zero]
  exact unitQuotientAverageCutoff A ν U hU hSmall H σ t ht hHconj h hh d hAvg n

theorem ellipticFourierCartanCutoff : EllipticFourierCartanCutoffStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _ _ Q C _ _ ν _ ψ B hB μ g hg f x hx K hK
  simpa only [one_mul] using
    ellipticFourierWeightedCartanCutoff F A ν (fun _ => 1) continuous_const
      univ isOpen_univ (mem_univ _) (fun _ _ _ => rfl) ψ B hB μ g hg x hx K hK

end Langlands.HarmonicAnalysis.UnitConjugation
