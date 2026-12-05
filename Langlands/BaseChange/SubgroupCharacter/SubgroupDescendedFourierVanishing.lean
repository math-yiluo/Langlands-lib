import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.BaseChange.TwistedCharacter.ExponentialTraceFourier
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialCongruenceHaar
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitRescaling
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution

/-!
# Fourier coset vanishing for the descended character of an open subgroup

Let `K` be an open subgroup of the unit group of a finite-dimensional semisimple ultrametric
normed algebra `A`, and `s ∈ K` with semisimple adjoint action and centralizer algebra `S`.
For the descent of the character distribution of an irreducible admissible representation of `K`
to the slice at `s`, an additive distribution on `S` that is invariant under conjugation by an
open subgroup of `Sˣ` and agrees with the slice distribution in small exponential charts kills
every large Fourier coset test whose centre has no nonzero rescaling in a prescribed
neighborhood `V` of the nilpotent annulus (`subgroupDescendedFourierVanishing`).

The evaluation of an orbit of lattice characters by a Fourier coset
(`subgroupOrbitFourierEvaluation`, `subgroupExponentialTraceFourier`) only needs invariance under
the subgroup moving the orbit. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Character
  Function Filter Set Metric _root_.Topology
open Hecke.TestFunction (pullback pullback_apply)

universe u v uW

local notation "L(" A "," h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

section OrbitEvaluation

variable {R : Type*} [NormedRing R] {e : R → R → ℂ} (he : IsSelfDualBicharacter e)
  (L : AddSubgroup R) (hLo : IsOpen (L : Set R)) (hLc : IsCompact (L : Set R))

/-- The lattice character test only depends on its centre modulo the annihilator of `L`. -/
theorem latticeCharacterTest_add_mem_annihilator (z a : R)
    (ha : a ∈ he.annihilator (L : Set R)) :
    latticeCharacterTest he L hLo hLc (z + a) = latticeCharacterTest he L hLo hLc z := by
  apply Hecke.TestFunction.ext
  intro x
  simp only [latticeCharacterTest_apply]
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, indicator_of_mem hx, he.map_add_right,
      he.mem_annihilator.mp ha x hx, mul_one]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- Conjugating the centre of a lattice character test by an element of a subgroup preserving
`L` and `e` is the pullback of the test by the inverse conjugation. -/
theorem latticeCharacterTest_conjugation_of_mem (B : Subgroup Rˣ)
    (hBL : ∀ k ∈ B, ∀ x ∈ L, conjugationHomeomorph k x ∈ L)
    (hBe : ∀ k ∈ B, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z)
    (k : Rˣ) (hk : k ∈ B) (z : R) :
    latticeCharacterTest he L hLo hLc (conjugationHomeomorph k z) =
      pullback (conjugationHomeomorph k⁻¹) (latticeCharacterTest he L hLo hLc z) := by
  apply Hecke.TestFunction.ext
  intro x
  simp only [pullback_apply, latticeCharacterTest_apply]
  have hcancel : conjugationHomeomorph k (conjugationHomeomorph k⁻¹ x) = x := by
    rw [← conjugationHomeomorph_mul, mul_inv_cancel, conjugationHomeomorph_one]
  have hmem : conjugationHomeomorph k⁻¹ x ∈ L ↔ x ∈ L :=
    ⟨fun h => hcancel ▸ hBL k hk _ h, hBL k⁻¹ (B.inv_mem hk) x⟩
  by_cases hx : x ∈ L
  · rw [indicator_of_mem hx, indicator_of_mem (hmem.mpr hx)]
    simpa only [hcancel] using hBe k hk (conjugationHomeomorph k⁻¹ x) z
  · rw [indicator_of_notMem hx, indicator_of_notMem (hmem.not.mpr hx)]

variable [LocallyCompactSpace R] [SecondCountableTopology R] [CompactOpenExhaustion R]
  [MeasurableSpace R] [BorelSpace R] (μ : Measure R) [μ.IsAddHaarMeasure]

/-- A finite sum of lattice character tests centred in one `B`-orbit of dual-lattice cosets is
evaluated, by a distribution invariant under conjugation by `B`, through the Fourier transform of
any one of those cosets. -/
theorem subgroupOrbitFourierEvaluation {I : Type*} (B : Subgroup Rˣ) (J : Finset I)
    (a : R) (z : I → R) (c : ℂ) (T : Distribution R) (χ : SchwartzBruhat R)
    (hBL : ∀ k ∈ B, ∀ x ∈ L, conjugationHomeomorph k x ∈ L)
    (hBe : ∀ k ∈ B, ∀ x y, e (conjugationHomeomorph k x) (conjugationHomeomorph k y) = e x y)
    (hInv : IsSubgroupConjugationInvariant B T)
    (hz : ∀ i ∈ J, z i ∈ conjugationCosetOrbit B (he.annihilator (L : Set R)) a)
    (hχ : χ = c • ∑ i ∈ J, latticeCharacterTest he L hLo hLc (z i)) :
    let A := he.annihilator (L : Set R)
    let f := latticeCosetTest A (he.isOpen_annihilator hLc)
      (he.isCompact_annihilator_compactOpen L hLo hLc) a
    (μ.real A : ℂ) * T χ = (c * (J.card : ℂ)) * T (bicharacterFourierSB μ he f) ∧
      (c ≠ 0 → J.Nonempty → (T χ = 0 ↔ T (bicharacterFourierSB μ he f) = 0)) := by
  intro A f
  have hAo : IsOpen (A : Set R) := he.isOpen_annihilator hLc
  have hAc : IsCompact (A : Set R) := he.isCompact_annihilator_compactOpen L hLo hLc
  have hValue (i : I) (hi : i ∈ J) : T (latticeCharacterTest he L hLo hLc (z i)) =
      T (latticeCharacterTest he L hLo hLc a) := by
    obtain ⟨k, hk, l, hl, hki⟩ := hz i hi
    rw [hki, latticeCharacterTest_add_mem_annihilator he L hLo hLc _ _ hl,
      latticeCharacterTest_conjugation_of_mem he L hLo hLc B hBL hBe k hk]
    exact (isSubgroupConjugationInvariant_iff B T).mp hInv k⁻¹ (B.inv_mem hk) _
  have hSum : T χ = (c * (J.card : ℂ)) * T (latticeCharacterTest he L hLo hLc a) := by
    rw [hχ, map_smul, smul_eq_mul, _root_.map_sum,
      Finset.sum_congr rfl hValue, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have hFourier : T (bicharacterFourierSB μ he f) =
      (μ.real A : ℂ) * T (latticeCharacterTest he L hLo hLc a) := by
    rw [show bicharacterFourierSB μ he f = _ from
      fourierDualCoset_eq_latticeCharacterTest he L hLo hLc μ a, map_smul, smul_eq_mul]
  have h := calc
    (μ.real A : ℂ) * T χ =
        (μ.real A : ℂ) * ((c * (J.card : ℂ)) * T (latticeCharacterTest he L hLo hLc a)) := by
      rw [hSum]
    _ = (c * (J.card : ℂ)) * T (bicharacterFourierSB μ he f) := by rw [hFourier]; ring
  refine ⟨h, fun hc hJ => ?_⟩
  have hvol : 0 < μ.real (A : Set R) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (hAo.measure_pos μ ⟨0, A.zero_mem⟩).ne' hAc.measure_lt_top.ne
  have hca : (c * (J.card : ℂ)) ≠ 0 := mul_ne_zero hc (Nat.cast_ne_zero.mpr hJ.card_pos.ne')
  constructor
  · intro hz
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hca
  · intro hz
    rw [hz, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hvol.ne')

end OrbitEvaluation

section Evaluation

variable {A Y X : Type*} [NormedRing A] [IsUltrametricDist A] [ProperSpace A]
  [SecondCountableTopology A] [CompactOpenExhaustion A] [MeasurableSpace A] [BorelSpace A]
  [TopologicalSpace Y] [T2Space Y] [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
  {e : A → A → ℂ} (he : IsSelfDualBicharacter e) (μ : Measure A) [μ.IsAddHaarMeasure]
  {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

local notation "C" => closedBall (0 : A) r
local notation "Lr" => OpenAddSubgroup.toAddSubgroup (IsUltrametricDist.closedBall_openAddSubgroup A hr)
local notation "Kr" => normUnitCongruence (R := A) hr.le hr₁
local notation "hLo" => IsUltrametricDist.isOpen_closedBall (0 : A) hr.ne'
local notation "hLc" => isCompact_closedBall (0 : A) r

/-- With exponential chart agreement, a compact trace whose frequencies form one `B`-orbit
vanishes exactly when the Fourier coset test centred at a representative vanishes, for a
distribution invariant under conjugation by `B` only. -/
theorem subgroupExponentialTraceFourier (E : C ≃ₜ Kr) {j : Kr → Y} (hj : IsOpenEmbedding j)
    (D : Distribution A) (T : Distribution Y) (B : Subgroup Aˣ) (Z : A)
    (O : Finset (AddChar Lr ℂ)) (τ : Representation ℂ Kr X) (hτ : IsSmooth τ)
    (hE : ∀ x : C, ((E x).val : A) = NormedSpace.exp (x : A))
    (hAgree : ExponentialTraceChartAgreement hLo E hj D T)
    (hInv : IsSubgroupConjugationInvariant B D)
    (hBL : ∀ b ∈ B, ∀ x ∈ Lr, conjugationHomeomorph b x ∈ Lr)
    (hBe : ∀ b ∈ B, ∀ x z, e (conjugationHomeomorph b x) (conjugationHomeomorph b z) = e x z)
    (hO : (O : Set (AddChar Lr ℂ)) = latticeCharacterOrbit he Lr B Z) (hOne : O.Nonempty)
    (hTrace : ∀ (x : Lr) (k : Kr), (k.val : A) = NormedSpace.exp (x : A) →
      τ.character k = ∑ χ ∈ O, χ x) :
    let Ldual := he.annihilator (Lr : Set A)
    let f := latticeCosetTest Ldual (he.isOpen_annihilator hLc)
      (he.isCompact_annihilator_compactOpen Lr hLo hLc) Z
    letI : CompactSpace Kr := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hr.le hr₁)
    (T (openEmbeddingTestExtension hj (compactTraceTest τ hτ)) = 0 ↔
      D (bicharacterFourierSB μ he f) = 0) := by
  classical
  dsimp only
  let : CompactSpace Kr := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence hr.le hr₁)
  let g := compactTraceTest τ hτ
  let hJ := (hLo).isOpenEmbedding_subtypeVal.comp E.symm.isOpenEmbedding
  let f := openEmbeddingTestExtension hJ g
  have hG (χ : AddChar Lr ℂ) (hχ : χ ∈ O) : ∃ k : B,
      latticeAddChar he Lr (conjugationHomeomorph k.val Z) = χ := by
    change χ ∈ latticeCharacterOrbit he Lr B Z
    rw [← hO]
    exact hχ
  let z (χ : AddChar Lr ℂ) : A :=
    if hχ : χ ∈ O then conjugationHomeomorph (hG χ hχ).choose.val Z else Z
  have hz (χ : AddChar Lr ℂ) (hχ : χ ∈ O) :
      z χ ∈ conjugationCosetOrbit B (he.annihilator (Lr : Set A)) Z := by
    refine ⟨_, (hG χ hχ).choose.property, 0, AddSubgroup.zero_mem _, ?_⟩
    simp only [z, dite_eq_left hχ, add_zero]
  have hzChar (χ : AddChar Lr ℂ) (hχ : χ ∈ O) : latticeAddChar he Lr (z χ) = χ := by
    simpa only [z, dite_eq_left hχ] using (hG χ hχ).choose_spec
  have hf : f = (1 : ℂ) • ∑ χ ∈ O, latticeCharacterTest he Lr hLo hLc (z χ) := by
    rw [one_smul]
    apply Hecke.TestFunction.ext
    intro x
    by_cases hx : x ∈ C
    · let w : C := ⟨x, hx⟩
      have hEw : (Subtype.val ∘ E.symm) (E w) = x :=
        congrArg Subtype.val (E.symm_apply_apply w)
      rw [← hEw, show f ((Subtype.val ∘ E.symm) (E w)) = g (E w) from
        openEmbeddingTestExtension_apply hJ g (E w)]
      rw [show (Subtype.val ∘ E.symm) (E w) = x from hEw]
      rw [show g (E w) = LinearMap.trace ℂ X (τ (E w)) from compactTraceTest_apply τ hτ (E w)]
      change τ.character (E w) = _
      rw [hTrace w (E w) (hE w)]
      simp only [Submodule.coe_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro χ hχ
      erw [latticeCharacterTest_apply]
      rw [indicator_of_mem (show x ∈ Lr from hx)]
      exact (congrArg (fun ψ : AddChar Lr ℂ => ψ w) (hzChar χ hχ)).symm
    · have hx' : x ∉ range (Subtype.val ∘ E.symm) := by
        rintro ⟨u, rfl⟩
        exact hx (E.symm u).property
      rw [show f x = 0 from openEmbeddingTestExtension_apply_of_not_mem hJ g hx']
      simp only [Submodule.coe_sum, Finset.sum_apply]
      symm
      apply Finset.sum_eq_zero
      intro χ _
      erw [latticeCharacterTest_apply]
      rw [indicator_of_notMem (show x ∉ Lr from hx)]
  rw [← hAgree g]
  exact (subgroupOrbitFourierEvaluation he Lr hLo hLc μ B O Z z 1 D f
    hBL hBe hInv hz hf).2 one_ne_zero hOne

end Evaluation

section Vanishing

variable {F : Type u} {A : Type v} {W : Type uW}
  [NontriviallyNormedField F] [ProperSpace F] [IsUltrametricDist F] [CharZero F]
  [NormedRing A] [NormedAlgebra F A] [CompleteSpace A] [ProperSpace A]
  [FiniteDimensional F A] [IsUltrametricDist A]
  [MeasurableSpace A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [AddCommGroup W] [Module ℂ W]
  (α : A ≃ₐ[F] A) (K : Subgroup Aˣ) (s : K)

local notation "S" => adjointFixedAlgebra α
local notation "U" => adjointConjugationDomain α
local notation "UK" => subgroupConjugationDomain α K
private local instance : IsUltrametricDist S := IsUltrametricDist.subtype (fun x : A => x ∈ S)
private local instance : ProperSpace S := FiniteDimensional.proper F S

/-- An additive distribution `Dexp` on the centralizer `S` agrees with a distribution `T` on the
subgroup descent domain in all sufficiently small exponential congruence charts: for small `t`,
every homeomorphism `E` from the ball of radius `t` of `S` onto the norm congruence level of
radius `t` of `Sˣ` given by the exponential carries `Dexp` on the ball to `T` on the slice
coordinates `m ↦ m - 1` of that level. -/
def SubgroupExponentialTestAgreement (hK : IsOpen (K : Set Aˣ)) (Dexp : Distribution S)
    (T : Distribution UK) : Prop :=
  ∃ δ > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ δ →
    ∀ (htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K)
      (htU : closedBall (0 : S) t ⊆ U),
      let M := normUnitCongruence (R := S) ht.le ht₁
      ∀ E : closedBall (0 : S) t ≃ₜ M,
        (∀ x, ((E x).val : S) = NormedSpace.exp (x : S)) →
        ExponentialTraceChartAgreement (IsUltrametricDist.isOpen_closedBall (0 : S) ht.ne') E
          (isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK) Dexp T

variable [MeasurableSpace (adjointFixedAlgebra α)] [MeasurableSpace (adjointFixedAlgebra α)ˣ]
  (ν : Measure K) [ν.IsHaarMeasure]
  (ρ : Measure (adjointFixedAlgebra α))
  (π : Representation ℂ K W) (hπ : IsAdmissible π)

/-- For the descent of the character distribution of `K` at `s`, an additive distribution on the
centralizer `S`, invariant under conjugation by an open subgroup `Γ` of `Sˣ` and agreeing with
the slice distribution in small exponential charts, vanishes on the Fourier transforms of the
dual-lattice coset tests with large centre `Z` having no nonzero rescaling in a given open
neighborhood `V` of the nilpotent annulus. -/
def SubgroupDescendedFourierVanishingStatement (ψ : UnitaryAdditiveCharacter F)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    (Γ : Subgroup Sˣ) (Dexp : Distribution S)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] : Prop :=
  ∀ hK : IsOpen (K : Set Aˣ),
  (∀ x : A, α x = conjugationHomeomorph (s : Aˣ) x) →
  Module.End.IsSemisimple α.toLinearMap →
  ExponentialProductStraighteningStatement F A →
  ExponentialProductStraighteningStatement F S →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : UK → S))) ν
    (subgroupSliceConjugation α K s) P →
  (Character.distribution ν π hπ).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  IsOpen (Γ : Set Sˣ) → IsSubgroupConjugationInvariant Γ Dexp →
  SubgroupExponentialTestAgreement α K hK Dexp T →
  let eA := pairingCharacter ψ (Langlands.Algebra.regularTraceForm F A)
  let eS := pairingCharacter ψ (adjointFixedTracePairing α)
  IsSelfDualBicharacter eA → ∀ heS : IsSelfDualBicharacter eS,
  ∀ (d : F), 1 < ‖d‖ → ∀ (V : Set S), IsOpen V → nilpotentAnnulus d S ⊆ V →
  ∃ ε > (0 : ℝ), ∀ (t : ℝ) (ht : 0 < t), t < 1 → t ≤ ε → closedBall (0 : S) t ⊆ U →
    let Lₜ := L(S, ht)
    let Adual := heS.annihilator (Lₜ : Set S)
    let hLo : IsOpen (Lₜ : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
    let hLc : IsCompact (Lₜ : Set S) := isCompact_closedBall _ _
    letI : SecondCountableTopology S :=
      (show IsEmbedding (Subtype.val : S → A) from IsEmbedding.subtypeVal).secondCountableTopology
    letI : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
    ∃ b > (0 : ℝ), ∀ Z : S, b < ‖Z‖ → (¬ ∃ a : F, a ≠ 0 ∧ a • Z ∈ V) →
      Dexp (bicharacterFourierSB ρ heS (latticeCosetTest Adual
        (heS.isOpen_annihilator hLc) (heS.isCompact_annihilator_compactOpen Lₜ hLo hLc) Z)) = 0

set_option maxHeartbeats 3000000 in
theorem subgroupDescendedFourierVanishing [IsSemisimpleRing A] (ψ : UnitaryAdditiveCharacter F)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    (Γ : Subgroup Sˣ) (Dexp : Distribution S)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] :
    SubgroupDescendedFourierVanishingStatement α K s ν ρ π hπ ψ P T Γ Dexp := by
  intro hK hαs hα hStraighten hStraightenS hirr hP hT hΓ hInv hAgree eA eS heA heS d hd V hV hNV
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
  have hPair (k : Sˣ) (x z : S) :
      eS (conjugationHomeomorph k x) (conjugationHomeomorph k z) = eS x z :=
    congrArg (fun a : F => ψ.complex a) (adjointFixedTracePairing_conjugation α k x z)
  obtain ⟨U₀, hU₀, hNU₀, hTransfer⟩ := nilpotentOrbitRescaling d V hV hNV
  have hNil (x : S) (h₁ : 1 / ‖d‖ ≤ ‖x‖) (h₂ : ‖x‖ ≤ 1) (hx : IsNilpotent x) : x ∈ U₀ :=
    hNU₀ ⟨h₁, h₂, hx⟩
  obtain ⟨εLoc, hεLoc, bLoc, hbLoc, hLoc⟩ :=
    subgroupCompactTraceLocalization α K s ν ρ π hπ ψ P T hK hαs hα hStraighten hirr hP hT
      heA heS d hd U₀ hU₀ hNil
  obtain ⟨εExp, hεExp, hExp⟩ := exponentialCongruenceHaar (F := F) (A := S)
  obtain ⟨c, hc, εOrb, hεOrb, hSmall, hOrbit⟩ := normUnitOrbitCharacter heS hStraightenS hPair
  obtain ⟨εAgree, hεAgree, hCharts⟩ := hAgree
  obtain ⟨εK, hεK, hKsub⟩ := exists_normUnitCongruence_subset_subgroup K hK
  obtain ⟨εΓ, hεΓ, hΓsub⟩ := exists_normUnitCongruence_subset_subgroup Γ hΓ
  have hc₀ : 0 < c := zero_lt_one.trans_le hc
  refine ⟨min (min εAgree εExp) (min (min εLoc εOrb) (min εK (εΓ / c))),
    lt_min (lt_min hεAgree hεExp) (lt_min (lt_min hεLoc hεOrb) (lt_min hεK (div_pos hεΓ hc₀))),
    ?_⟩
  intro t ht ht₁ htε htU
  have htAgree : t ≤ εAgree := (htε.trans (min_le_left _ _)).trans (min_le_left _ _)
  have htExp : t ≤ εExp := (htε.trans (min_le_left _ _)).trans (min_le_right _ _)
  have htLoc : t ≤ εLoc :=
    ((htε.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_left _ _)
  have htOrb : t ≤ εOrb :=
    ((htε.trans (min_le_right _ _)).trans (min_le_left _ _)).trans (min_le_right _ _)
  have htKε : t ≤ εK :=
    ((htε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have htΓ : t ≤ εΓ / c :=
    ((htε.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
  have htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K := hKsub t ht ht₁ htKε
  obtain ⟨expChart, hExpChart, _⟩ := hExp t ht ht₁ htExp
  let Lₜ := L(S, ht)
  let Adual := heS.annihilator (Lₜ : Set S)
  let M := normUnitCongruence (R := S) ht.le ht₁
  let hb := isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  have hLo : IsOpen (Lₜ : Set S) := IsUltrametricDist.isOpen_closedBall _ ht.ne'
  have hLc : IsCompact (Lₜ : Set S) := isCompact_closedBall _ _
  have hAc : IsCompact (Adual : Set S) := heS.isCompact_annihilator_compactOpen Lₜ hLo hLc
  have hSmallT : max 1 ‖(1 : S)‖ * (c * t) < 1 := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htOrb hc₀.le)
      (zero_le_one.trans (le_max_left _ _))).trans_lt hSmall
  have hct₀ : 0 ≤ c * t := mul_nonneg hc₀.le ht.le
  have hct : 0 < c * t := mul_pos hc₀ ht
  have hct₁ : c * t < 1 := (le_mul_of_one_le_left hct₀ (le_max_left _ _)).trans_lt hSmallT
  have hctΓ : c * t ≤ εΓ := by
    rw [le_div_iff₀ hc₀] at htΓ
    linarith
  let B := normUnitCongruence (R := S) hct₀ hct₁
  have hBΓ : B ≤ Γ := fun k hk => hΓsub (c * t) hct hct₁ hctΓ hk
  have hNorm (k : Sˣ) (hk : k ∈ B) (x : S) : ‖conjugationHomeomorph k x‖ = ‖x‖ :=
    norm_conjugation_eq_of_mem_normUnitCongruence hct₀ hct₁ hSmallT hk x
  have hPres (k : Sˣ) (hk : k ∈ B) (x : S) (hx : x ∈ Lₜ) : conjugationHomeomorph k x ∈ Lₜ := by
    change dist (conjugationHomeomorph k x) 0 ≤ t
    rw [dist_zero_right, hNorm k hk]
    exact dist_zero_right x ▸ hx
  obtain ⟨b, hb₀, hbSpec⟩ := hTransfer B Adual bLoc hAc hbLoc hNorm
  refine ⟨b, hb₀, fun Z hZ hCone => ?_⟩
  obtain ⟨O, hO, hOne, X, hAdd, hModule, hFin, τ, hτ, hTrace⟩ := hOrbit t ht ht₁ hct₁ htOrb Z
  let : AddCommGroup X := hAdd
  let : Module ℂ X := hModule
  let : FiniteDimensional ℂ X := hFin
  let τS : SmoothRep.{0, v, v} ℂ M := SmoothRep.of τ hτ
  let : FiniteDimensional ℂ τS := hFin
  have hEval := subgroupExponentialTraceFourier heS ρ ht ht₁ expChart hb Dexp T B Z O τ hτ
    hExpChart (hCharts t ht ht₁ htAgree htK htU expChart hExpChart) (hInv.mono hBΓ) hPres
    (fun k _ => hPair k) hO hOne hTrace
  apply hEval.mp
  by_contra hNonzero
  obtain ⟨Y, hY, hRescale⟩ := hLoc t ht ht₁ htLoc htK htU Z B O τS hO hTrace hNonzero
  obtain ⟨hYL, hBack⟩ := hbSpec Z Y hZ hY
  obtain ⟨a, ha, _, haNorm, haU₀⟩ := hRescale hYL
  exact hCone (hBack ⟨a, ha, haNorm, haU₀⟩)

end Vanishing

end Langlands.BaseChange
