import Langlands.BaseChange.SubgroupCharacter.SubgroupNormOrbitMatching
import Langlands.BaseChange.TwistedCharacter.SemisimpleOrbitControl
import Langlands.BaseChange.TwistedCharacter.FixedTraceProjection
import Langlands.HarmonicAnalysis.UnitConjugation.ProjectedOrbitNilpotence
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-!
# Localization of the compact trace tests in a semisimple descent on an open subgroup

Let `K` be an open subgroup of the unit group of a finite-dimensional semisimple ultrametric
normed algebra `A`, and `s ∈ K` with semisimple adjoint action. For the descent of the character
distribution of an irreducible admissible representation of `K` to the slice at `s`, a nonzero
trace of a compact type of a small norm congruence level of the centralizer `S` on the slice has
a frequency in its orbit that is either bounded or has a rescaling in any given neighborhood of
the nilpotent elements of a fixed annulus of `S`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure HarmonicAnalysis UnitConjugation Character
  Function Filter Set Metric _root_.Topology

universe u v uW

local notation "L(" A "," h ")" => OpenAddSubgroup.toAddSubgroup
  (IsUltrametricDist.closedBall_openAddSubgroup A h)

section Exhaustion

/-- A proper normed additive group with ultrametric norm is exhausted by its closed balls about
`0`, which are compact open subgroups. -/
theorem compactOpenExhaustion_of_ultrametric (X : Type*) [NormedAddCommGroup X]
    [IsUltrametricDist X] [ProperSpace X] : CompactOpenExhaustion X where
  exists_superset C hC := by
    obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall (0 : X)
    have h₁ : (0 : ℝ) < max R 1 := zero_lt_one.trans_le (le_max_right R 1)
    refine ⟨L(X, h₁), isCompact_closedBall _ _, IsUltrametricDist.isOpen_closedBall _ h₁.ne', ?_⟩
    exact hR.trans (closedBall_subset_closedBall (le_max_left R 1))
  exists_subset O hO := by
    obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.mp hO
    refine ⟨L(X, half_pos hε), isCompact_closedBall _ _,
      IsUltrametricDist.isOpen_closedBall _ (half_pos hε).ne', ?_⟩
    exact (closedBall_subset_ball (half_lt_self hε)).trans hεO

end Exhaustion

section InnerAutomorphism

variable {F A : Type*} [CommSemiring F] [Ring A] [Algebra F A]

/-- Conjugation `x ↦ u x u⁻¹` by a unit, as an algebra automorphism. -/
def unitConjugationAlgEquiv (u : Aˣ) : A ≃ₐ[F] A where
  toFun x := (u : A) * x * ((u⁻¹ : Aˣ) : A)
  invFun x := ((u⁻¹ : Aˣ) : A) * x * (u : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by simp [mul_add, add_mul]
  commutes' c := by
    rw [← Algebra.commutes, mul_assoc, Units.mul_inv, mul_one]

@[simp]
theorem unitConjugationAlgEquiv_apply (u : Aˣ) (x : A) :
    unitConjugationAlgEquiv (F := F) u x = (u : A) * x * ((u⁻¹ : Aˣ) : A) :=
  rfl

/-- On units, the inverse of conjugation by `u` is conjugation by `u⁻¹`. -/
theorem unitConjugationAlgEquiv_symm_units (u g : Aˣ) :
    Units.map (unitConjugationAlgEquiv (F := F) u).symm.toMonoidHom g = u⁻¹ * g * u :=
  Units.ext rfl

end InnerAutomorphism

/-- Conjugation by a norm congruence unit of small radius preserves the annihilator of a closed
ball under a conjugation-invariant self-dual bicharacter. -/
private theorem normCongruence_preserves_dual {A : Type*} [NormedRing A] [IsUltrametricDist A]
    {e : A → A → ℂ} (he : IsSelfDualBicharacter e)
    (hinv : ∀ k : Aˣ, ∀ x z, e (conjugationHomeomorph k x) (conjugationHomeomorph k z) = e x z)
    {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (hq₁ : q < 1) (hsmall : max 1 ‖(1 : A)‖ * q < 1) :
    ∀ k ∈ normUnitCongruence (R := A) hq hq₁,
      ∀ z ∈ he.annihilator (L(A, hr) : Set A),
        conjugationHomeomorph k z ∈ he.annihilator (L(A, hr) : Set A) := by
  intro k hk z hz
  apply he.mem_annihilator.mpr
  intro x hx
  let w := conjugationHomeomorph k⁻¹ x
  have hw : w ∈ L(A, hr) := by
    change dist w 0 ≤ r
    rw [dist_zero_right, norm_conjugation_eq_of_mem_normUnitCongruence hq hq₁ hsmall
      ((normUnitCongruence hq hq₁).inv_mem hk)]
    exact dist_zero_right x ▸ hx
  have hcancel : conjugationHomeomorph k w = x := by
    rw [show w = conjugationHomeomorph k⁻¹ x from rfl, ← conjugationHomeomorph_mul,
      mul_inv_cancel, conjugationHomeomorph_one]
  rw [← hcancel, hinv]
  exact he.mem_annihilator.mp hz w hw

section FixedUnit

variable {F : Type*} {A : Type*} [NontriviallyNormedField F] [CompleteSpace F] [NormedRing A]
  [NormedAlgebra F A] [FiniteDimensional F A]

/-- Conjugation by `s m`, for a unit `m` of the centralizer `S` of `s`, is the adjoint action of
`m` composed with `α`. -/
theorem unitConjugation_mul_fixedUnit (α : A ≃ₐ[F] A) (s : Aˣ)
    (hαs : ∀ x : A, α x = conjugationHomeomorph s x)
    (m : (adjointFixedAlgebra α)ˣ) (u : A) :
    unitConjugationAlgEquiv (F := F)
        (s * Units.map (adjointFixedAlgebra α).val.toMonoidHom m) u =
      fixedUnitAdjoint α m u := by
  set a : A := (s : A)
  set a' : A := ((s⁻¹ : Aˣ) : A)
  set b : A := ((m : adjointFixedAlgebra α) : A)
  set b' : A := (((m⁻¹ : (adjointFixedAlgebra α)ˣ) : adjointFixedAlgebra α) : A)
  have haa' : a' * a = 1 := Units.inv_mul _
  have hbS : a * b * a' = b := by
    have h : α b = b := (m : adjointFixedAlgebra α).property
    rw [hαs] at h
    exact h
  have hb'S : a * b' * a' = b' := by
    have h : α b' = b' := ((m⁻¹ : (adjointFixedAlgebra α)ˣ) : adjointFixedAlgebra α).property
    rw [hαs] at h
    exact h
  have hab : a * b = b * a := by
    calc a * b = a * b * (a' * a) := by rw [haa', mul_one]
      _ = (a * b * a') * a := by simp only [mul_assoc]
      _ = b * a := by rw [hbS]
  have hab' : b' * a' = a' * b' := by
    calc b' * a' = (a' * a) * b' * a' := by rw [haa', one_mul]
      _ = a' * (a * b' * a') := by simp only [mul_assoc]
      _ = a' * b' := by rw [hb'S]
  rw [unitConjugationAlgEquiv_apply, fixedUnitAdjoint_apply, hαs, conjugationHomeomorph_apply]
  change a * b * u * (b' * a') = b * (a * u * a') * b'
  rw [hab, hab']
  simp only [mul_assoc]

end FixedUnit

section Localization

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

variable [MeasurableSpace (adjointFixedAlgebra α)] [MeasurableSpace (adjointFixedAlgebra α)ˣ]
  (ν : Measure K) [ν.IsHaarMeasure]
  (ρ : Measure (adjointFixedAlgebra α))
  (π : Representation ℂ K W) (hπ : IsAdmissible π)

local notation "D" => Character.distribution ν π hπ

/-- For the descent of the character distribution of `K` at `s`, a nonzero compact trace on the
slice has a frequency in its orbit that is bounded or rescales near a nilpotent. -/
def SubgroupCompactTraceLocalizationStatement (ψ : UnitaryAdditiveCharacter F)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] : Prop :=
  ∀ hK : IsOpen (K : Set Aˣ),
  (∀ x : A, α x = conjugationHomeomorph (s : Aˣ) x) →
  Module.End.IsSemisimple α.toLinearMap →
  ExponentialProductStraighteningStatement F A →
  π.IsIrreducible →
  SchwartzBruhat.IsTestPushforward (ν.prod (ρ.comap (Subtype.val : UK → S))) ν
    (subgroupSliceConjugation α K s) P →
  (D).comp P = Distribution.tensor (Distribution.ofMeasure ν) T →
  let eA := pairingCharacter ψ (Langlands.Algebra.regularTraceForm F A)
  let eS := pairingCharacter ψ (adjointFixedTracePairing α)
  IsSelfDualBicharacter eA → ∀ heS : IsSelfDualBicharacter eS,
  ∀ (d : F), 1 < ‖d‖ → ∀ (V : Set S), IsOpen V →
  (∀ x : S, 1 / ‖d‖ ≤ ‖x‖ → ‖x‖ ≤ 1 → IsNilpotent x → x ∈ V) →
  ∃ ε > (0 : ℝ), ∃ b > (0 : ℝ),
    ∀ (t : ℝ) (ht : 0 < t) (ht₁ : t < 1), t ≤ ε →
    ∀ (htK : (normUnitCongruence (R := A) ht.le ht₁ : Set Aˣ) ⊆ K)
      (htU : closedBall (0 : S) t ⊆ U),
      let M := normUnitCongruence (R := S) ht.le ht₁
      letI : CompactSpace M :=
        isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
      let hb := isOpenEmbedding_subgroupNormSlice α K ht ht₁ htK htU hK
      ∀ (Z : S) (B : Subgroup Sˣ) (O : Finset (AddChar L(S, ht) ℂ))
        (τ : SmoothRep.{0, v, v} ℂ M) [FiniteDimensional ℂ τ],
      (O : Set (AddChar L(S, ht) ℂ)) = latticeCharacterOrbit heS L(S, ht) B Z →
      (∀ (x : L(S, ht)) (k : M), (k.val : S) = NormedSpace.exp (x : S) →
        τ.representation.character k = ∑ χ ∈ O, χ x) →
      T (openEmbeddingTestExtension hb (compactTraceTest τ.representation τ.isSmooth)) ≠ 0 →
      ∃ Y ∈ conjugationCosetOrbit B (heS.annihilator (L(S, ht) : Set S)) Z,
        b < ‖Y‖ → ∃ a : F, a ≠ 0 ∧ 1 / ‖d‖ ≤ ‖a • Y‖ ∧ ‖a • Y‖ ≤ 1 ∧ a • Y ∈ V

set_option maxHeartbeats 2800000 in
theorem subgroupCompactTraceLocalization [IsSemisimpleRing A] (ψ : UnitaryAdditiveCharacter F)
    (P : SchwartzBruhat (K × UK) →ₗ[ℂ] SchwartzBruhat K) (T : Distribution UK)
    [ν.IsMulRightInvariant] [ρ.IsAddHaarMeasure]
    [SecondCountableTopology A] [CompactOpenExhaustion A] [BorelSpace A]
    [LocallyCompactSpace K] [TotallyDisconnectedSpace K]
    [BorelSpace (adjointFixedAlgebra α)] [BorelSpace (adjointFixedAlgebra α)ˣ] :
    SubgroupCompactTraceLocalizationStatement α K s ν ρ π hπ ψ P T := by
  intro hK hαs hα hStraighten hirr hP hT eA eS heA heS d hd V hV hNil
  let : SecondCountableTopology S := IsEmbedding.subtypeVal.secondCountableTopology
  let : CompactOpenExhaustion S := compactOpenExhaustion_of_ultrametric S
  have hBA : IsInvariantPairing (Langlands.Algebra.regularTraceForm F A) :=
    isInvariantPairing_regularTraceForm
  have heAInv (k : Aˣ) (x z : A) :
      eA (conjugationHomeomorph k x) (conjugationHomeomorph k z) = eA x z :=
    congrArg (fun a : F => ψ.complex a) (hBA.conj_invariant k x z)
  have hαU (g : Aˣ) : Units.map α.toMonoidHom g = (s : Aˣ) * g * (s : Aˣ)⁻¹ := by
    apply Units.ext
    change α (g : A) = _
    rw [hαs]
    rfl
  obtain ⟨p, C, hC, hpS, hpId, hpα, hTrans⟩ := semisimpleTransverseEstimate α hα
  let pr : A →ₗ[F] S := p.toLinearMap.codRestrict (adjointFixedAlgebra α).toSubmodule hpS
  let Q : A →L[F] S := pr.toContinuousLinearMap
  have hQ (x : A) : (Q x).val = p x := rfl
  have hpFix (x : S) : pr x.val = x := Subtype.ext (hpId x.val x.property)
  have hpInv (x : A) : pr (α x) = pr x := Subtype.ext (hpα x)
  have hAdj (x : A) (y : S) : eS (Q x) y = eA x y.val :=
    congrArg (fun a : F => ψ.complex a) (fixedTraceProjection α pr hpFix hpInv x y)
  obtain ⟨c, hc, ε₀, hε₀, dM, hdM, hsmall, hWitness⟩ :=
    subgroupCompactNormDescentWitness α K s ν ρ π hπ heA P T hK hαU hStraighten heAInv hirr hP hT
  obtain ⟨εS, hεS, εG, hεG, hSlice⟩ :=
    subgroupSliceNormOrbitMatching.{u, v, v, v, v} K (adjointFixedAlgebra α).val
      Q.toLinearMap.toAddMonoidHom heS heA Q.continuous hAdj
  obtain ⟨εI, hεI, hSelf⟩ := subgroupConjugateNormOrbitMatching.{u, v, v, v} (F := F) K heA
  obtain ⟨εF, hεF, hFixed⟩ := subgroupConjugateNormFixedOrbit.{u, v, v} (F := F) K heA
  obtain ⟨r₀, hr₀, hr₀₁, hr₀ε, hr₀K, hK₀⟩ :=
    exists_fixedVector_subgroupNormUnit K hK π hπ.1 hirr εF hεF
  obtain ⟨εK, hεK, hεKsub⟩ := exists_normUnitCongruence_subset_subgroup K hK
  let L₀ := L(A, hr₀)
  let D₀ := heA.annihilator (L₀ : Set A)
  have hD₀ : IsCompact (D₀ : Set A) := heA.isCompact_annihilator_compactOpen L₀
    (IsUltrametricDist.isOpen_closedBall _ hr₀.ne') (isCompact_closedBall _ _)
  let V' := Q ⁻¹' V
  have hV' : IsOpen V' := hV.preimage Q.continuous
  have hNil' : ∀ x ∈ projectedAnnulus p d, IsNilpotent x → x ∈ V' := by
    intro x hx hn
    have hfx : α x = x := by
      obtain ⟨y, hy⟩ := hx.2.1
      exact hy ▸ hpS y
    have hQx : (Q x).val = x := (hQ x).trans (hpId x hfx)
    apply hNil (Q x)
    · change 1 / ‖d‖ ≤ ‖(Q x).val‖
      rw [hQx]
      exact hx.2.2
    · change ‖(Q x).val‖ ≤ 1
      rw [hQx]
      exact dist_zero_right x ▸ hx.1
    · apply (IsNilpotent.map_iff (f := (adjointFixedAlgebra α).val) Subtype.val_injective).mp
      change IsNilpotent (Q x).val
      rwa [hQx]
  obtain ⟨b₀, hb₀, η, hη, hOrbit⟩ :=
    projectedOrbitNearNilpotents p d (D₀ : Set A) V' C hd hD₀ hV' hC hNil'
  let Dmax := max 1 ‖(1 : A)‖
  have hDmax : 1 ≤ Dmax := le_max_left _ _
  have hDpos : 0 < Dmax := zero_lt_one.trans_le hDmax
  have hcpos : 0 < c := zero_lt_one.trans_le hc
  let R := min 1 (min ε₀ (min εG (min εI (min εF (min εK (η / (Dmax * c)))))))
  have hR : 0 < R := lt_min zero_lt_one (lt_min hε₀ (lt_min hεG (lt_min hεI (lt_min hεF
    (lt_min hεK (div_pos hη (mul_pos hDpos hcpos)))))))
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hrBounds : r < 1 ∧ r < ε₀ ∧ r < εG ∧ r < εI ∧ r < εF ∧ r < εK ∧ r < η / (Dmax * c) := by
    simpa only [R, lt_min_iff] using (half_lt_self hR : r < R)
  obtain ⟨hr₁, hrε₀, hrεG, hrεI, hrεF, hrεK, hrη⟩ := hrBounds
  have hrK := hεKsub r hr hr₁ hrεK.le
  have hSmallR : Dmax * (c * r) < 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrε₀.le hcpos.le) hDpos.le).trans_lt
      hsmall
  have hcr : c * r < 1 :=
    (le_mul_of_one_le_left (mul_nonneg hcpos.le hr.le) hDmax).trans_lt hSmallR
  have hrD : Dmax * (c * r) < η := by
    have h := (lt_div_iff₀ (mul_pos hDpos hcpos)).mp hrη
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  let Br := normUnitCongruence (R := A) (mul_nonneg (zero_le_one.trans hc) hr.le) hcr
  let Lr := L(A, hr)
  let Dr := heA.annihilator (Lr : Set A)
  have hDr : IsCompact (Dr : Set A) := heA.isCompact_annihilator_compactOpen Lr
    (IsUltrametricDist.isOpen_closedBall _ hr.ne') (isCompact_closedBall _ _)
  obtain ⟨bA, hbA⟩ :=
    hDr.exists_bound_of_continuousOn (continuous_id : Continuous (id : A → A)).continuousOn
  obtain ⟨t₀, ht₀, ht₀₁, hMtrans⟩ := exists_normUnitCongruence_subset hTrans
  refine ⟨min dM (min εS t₀), lt_min hdM (lt_min hεS ht₀), b₀ * max 1 bA,
    mul_pos hb₀ (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
  intro t ht ht₁ htε htK htU M hb Z B O τ hτfd hO hEval hNZ
  let : CompactSpace M := isCompact_iff_compactSpace.mp (isCompact_normUnitCongruence ht.le ht₁)
  let ι := subgroupNormSliceHom α K ht ht₁ htK
  let hι := continuous_subgroupNormSliceHom α K ht ht₁ htK
  obtain ⟨z, O', τ', hτfd', hO', hEval', hInt, m, _, hInter, hFix⟩ :=
    hWitness r hr hr₁ hcr hrε₀.le t ht ht₁ (htε.trans (min_le_left _ _)) hrK htK htU τ hNZ
  let : FiniteDimensional ℂ τ' := hτfd'
  let y : K := s * ι m
  let γ := unitConjugationAlgEquiv (F := F) (y : Aˣ)
  obtain ⟨Y, hY, hproj⟩ := hSlice t ht ht₁ r hr hr₁
    (htε.trans ((min_le_right _ _).trans (min_le_left _ _))) hrεG.le hrK ι hι (fun _ => rfl)
    τ'.representation τ.representation τ'.isSmooth τ.isSmooth B Br Z z O O' hO hO' hEval hEval'
    hInt
  obtain ⟨X, hX, hγX⟩ := hSelf r hr hr₁ r hr hr₁ hrεI.le hrεI.le hrK hrK y γ
    (unitConjugationAlgEquiv_symm_units (y : Aˣ)) (heAInv (y : Aˣ))
    τ'.representation τ'.representation τ'.isSmooth τ'.isSmooth Br Br z z O' O' hO' hO'
    hEval' hEval' hInter
  obtain ⟨g, hJg⟩ := hFix (subgroupNormUnit K hr₀ hr₀₁) hK₀
  obtain ⟨x, hx, hxg⟩ := hFixed r hr hr₁ r₀ hr₀ hr₀₁ hrεF.le hr₀ε hrK hr₀K g
    (unitConjugationAlgEquiv (F := F) (g : Aˣ))
    (unitConjugationAlgEquiv_symm_units (g : Aˣ)) (heAInv (g : Aˣ))
    τ'.representation τ'.isSmooth Br z O' hO' hEval' hJg
  have hβ (u : A) : ‖u - p u‖ ≤ C * ‖γ u - u‖ := by
    have hm₀ : m.val ∈ normUnitCongruence (R := S) ht₀.le ht₀₁ := by
      exact (show ‖(m.val : S) - 1‖ ≤ t from m.property).trans
        (htε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hm := hMtrans hm₀ u
    change ‖u - p u‖ ≤ C * ‖fixedUnitAdjoint α m.val u - u‖ at hm
    rw [show γ u = fixedUnitAdjoint α m.val u from unitConjugation_mul_fixedUnit α (s : Aˣ) hαs m.val u]
    exact hm
  have hsat : unitConjugationAlgEquiv (F := F) (g : Aˣ) x ∈ conjugationSaturation (D₀ : Set A) :=
    mem_iUnion.mpr ⟨(g : Aˣ), x, hx, rfl⟩
  refine ⟨Q Y, hproj, fun hYlarge => ?_⟩
  have hA (k : Aˣ) (hk : k ∈ Br) (z : A) :
      ‖conjugationHomeomorph k z - z‖ ≤ Dmax * (c * r) * ‖z‖ :=
    normUnitConjugationDisplacement (mul_nonneg (zero_le_one.trans hc) hr.le) hcr k hk z
  obtain ⟨a, ha, hAnn, hVY⟩ := hOrbit Br Dr z γ bA (Dmax * (c * r))
    (normCongruence_preserves_dual heA heAInv hr _ hcr hSmallR)
    hbA hA hβ hrD ⟨X, hX, hγX⟩ ⟨_, hxg, hsat⟩ Y hY hYlarge
  have hLower : 1 / ‖d‖ ≤ ‖a • Q Y‖ := hAnn.2.2
  have hUpper : ‖a • Q Y‖ ≤ 1 := dist_zero_right (a • p Y) ▸ hAnn.1
  have hImg : Q (a • p Y) = a • Q Y := by
    rw [map_smul]
    exact congrArg (a • ·) (Subtype.ext (show (Q (p Y)).val = (Q Y).val from hpId (p Y) (hpS Y)))
  change Q (a • p Y) ∈ V at hVY
  rw [hImg] at hVY
  exact ⟨a, ha, hLower, hUpper, hVY⟩

end Localization

end Langlands.BaseChange
