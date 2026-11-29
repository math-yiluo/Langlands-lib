import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Group.GL.LeviCentralQuotientMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.FixedQuotientSliceTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.RegularCartanOrbitFamily
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor
import Langlands.HarmonicAnalysis.UnitConjugation.UnitGroupUnimodularity

/-! # Local normalized Cartan bounds by semisimple descent -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Filter Function MeasureTheory MeasureTheory.Measure QuotientIntegration Set
open scoped _root_.Topology

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- The normalized regular Cartan bounds for one algebra. -/
def NormalizedCartanOrbitalBoundFor (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] : Prop :=
  ∀ x ∈ regularSet F A,
    let C := Subalgebra.centralizer F ({x} : Set A)
    let H := conjugationCentralizer x
    ∀ (hC : ∀ y z : C, y * z = z * y) [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)] (μG : Measure Aˣ) [μG.IsHaarMeasure]
      (μH : Measure H) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H μG μH ν →
      ∀ f : SchwartzBruhat A, ∃ b : ℝ, 0 ≤ b ∧ ∀ y : C, (y : A) ∈ regularSet F A →
        adjointEtaWeight F (y : A) * ‖∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν‖ ≤ b

/-- In a neighborhood of the parameter `s`, each test has a uniform normalized orbital
bound on the regular parameters of the fixed Cartan. -/
def LocallyBoundedNormalizedCartanOrbitals {A : Type v} [Ring A] [Algebra F A]
    [FiniteDimensional F A] [TopologicalSpace A] [IsTopologicalRing A] (x : A)
    (hC : ∀ y z : Subalgebra.centralizer F {x}, y * z = z * y)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (s : Subalgebra.centralizer F {x}) : Prop :=
  ∀ f : SchwartzBruhat A, ∃ b : ℝ, 0 ≤ b ∧
    Filter.Eventually (fun y : Subalgebra.centralizer F {x} =>
      (y : A) ∈ regularSet F A → adjointEtaWeight F (y : A) *
        ‖∫ q, f (cartanOrbitalPoint F x hC (q, y)) ∂ν‖ ≤ b) (𝓝 s)

variable {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A] [T2Space A]
  [LocallyCompactSpace A] [TotallyDisconnectedSpace A]
  [LocallyCompactSpace Aˣ] [SecondCountableTopology Aˣ] [T2Space Aˣ] [TotallyDisconnectedSpace Aˣ]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]

variable {S : A}
local notation "B" => Subalgebra.centralizer F (Set.singleton S)

set_option maxHeartbeats 800000 in
/-- A normalized bound in the slice algebra bounds the ambient orbital integrals locally
on any fixed Cartan that lies in the slice algebra. -/
theorem locally_bounded_normalizedCartanOrbitals_of_slice
    [IsSemisimpleRing B] [IsTopologicalRing B] [IsModuleTopology F B]
    [LocallyCompactSpace Bˣ] [SecondCountableTopology Bˣ]
    [MeasurableSpace Bˣ] [BorelSpace Bˣ]
    (hBound : NormalizedCartanOrbitalBoundFor F B)
    (hB : IsClosed (B : Set A)) (U : Set B) (hU : IsClopen U)
    (hΩ : IsClopen (conjugationSaturation ((Subtype.val : B → A) '' U)))
    (hOpen : IsOpenMap (fun p : Aˣ × U => conjugationHomeomorph p.1 p.2.val.val))
    (hInv : ∀ (g : Bˣ) (y : B), y ∈ U → conjugationHomeomorph g y ∈ U)
    (hTrans : ∀ (g : Aˣ) (y z : B), y ∈ U → z ∈ U →
      conjugationHomeomorph g (y : A) = (z : A) → (g : A) ∈ B)
    (hCompl : IsCompl (B).toSubmodule (adjointEndomorphism F S).range)
    (hInj : ∀ y ∈ U, Injective (sliceIntertwiner y y))
    (x : A) (hCx : Subalgebra.centralizer F {x} ≤ B)
    (hC : ∀ y z : Subalgebra.centralizer F {x}, y * z = z * y)
    (s : Subalgebra.centralizer F {x}) (hs : Subalgebra.inclusion hCx s ∈ U)
    [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (μG : Measure Aˣ) [μG.IsHaarMeasure]
    (μH : Measure (conjugationCentralizer x)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (conjugationCentralizer x)))
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν) :
    LocallyBoundedNormalizedCartanOrbitals F x hC ν s := by
  classical
  intro f
  let C := Subalgebra.centralizer F ({x} : Set A)
  let H := conjugationCentralizer x
  let i : C →ₐ[F] B := Subalgebra.inclusion hCx
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hNear : ∀ᶠ y in 𝓝 s, i y ∈ U := hi.continuousAt.eventually (hU.2.mem_nhds hs)
  by_cases hExist : ∃ y : C, i y ∈ U ∧ (y : A) ∈ regularSet F A
  · obtain ⟨y₀, hy₀U, hy₀reg⟩ := hExist
    let : NontriviallyNormedField F := LocalGalois.localNormedField F
    let : T2Space B := inferInstanceAs (T2Space ↥(B : Set A))
    let : T2Space Bˣ := inferInstance
    let : LocallyCompactSpace B := hB.locallyCompactSpace
    let : LocallyCompactSpace U := hU.2.locallyCompactSpace
    have hReg (y : B) (hy : y ∈ U) : (y : A) ∈ regularSet F A ↔ y ∈ regularSet F B :=
      sliceRegularSet F A S hCompl U ⟨i s, hs⟩ hU.2 hΩ.2 hInj y hy
    let r := i y₀
    have hr : r ∈ regularSet F B := (hReg r hy₀U).mp hy₀reg
    let D := Subalgebra.centralizer F ({r} : Set B)
    let T := conjugationCentralizer r
    have hT : IsClosed (T : Set Bˣ) := isClosed_conjugationCentralizer r
    have hH : IsClosed (H : Set Aˣ) := isClosed_conjugationCentralizer x
    let : LocallyCompactSpace H := hH.locallyCompactSpace
    let : LocallyCompactSpace T := hT.locallyCompactSpace
    let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology ↥(H : Set Aˣ))
    let : SecondCountableTopology T := inferInstanceAs (SecondCountableTopology ↥(T : Set Bˣ))
    let : MeasurableSpace (LeftQuotient T) := borel _
    let : BorelSpace (LeftQuotient T) := ⟨rfl⟩
    have hRH : conjugationCentralizer (r : A) = H := regularStabilizer_eq_of_mem_cartan F hC y₀ hy₀reg
    let e₀ := sliceConjugationCentralizerEquiv B r (fun g hg =>
      hTrans g r r hy₀U hy₀U (by
        rw [conjugationHomeomorph_eq_smul]
        exact (mem_conjugationCentralizer_iff_smul _ _).mp hg))
    let e := e₀.trans (subgroupContinuousMulEquiv (ContinuousMulEquiv.refl Aˣ) _ H
      (fun g => by rw [hRH]; rfl))
    let μT := μH.map e.symm
    let μB : Measure Bˣ := haar
    let : μT.IsHaarMeasure := e.symm.isHaarMeasure_map μH
    let : μT.IsMulRightInvariant := isMulRightInvariant_map e.symm μH
    let : μT.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μT
    let : μH.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μH
    let : μB.IsMulRightInvariant := unitGroupUnimodularity F B μB
    let : μG.IsMulRightInvariant := unitGroupUnimodularity F A μG
    let : μG.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μG
    let : μG.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant μG
    have he (t : T) : (e t : Aˣ) = Units.map (B).val.toMonoidHom t.val := rfl
    have hM : μH.map Subtype.val = μT.map (fun t : T => Units.map (B).val.toMonoidHom t.val) := by
      simp_rw [← he]
      rw [show μT.map (fun t : T => (e t : Aˣ)) = (μT.map e).map Subtype.val from
        (Measure.map_map continuous_subtype_val.measurable e.continuous.measurable).symm,
        show μT.map e = μH from by
          exact MeasurableEquiv.map_map_symm e.toHomeomorph.toMeasurableEquiv]
    obtain ⟨νB, hνB⟩ := compatibleMeasureExists T hT μB μT
    let : νB.Regular := hνB.regular
    obtain ⟨P, hPsurj, hP⟩ := exists_lieSlicePrincipalAveraging B U hB hOpen hInv hTrans μB
    obtain ⟨b, hb⟩ := fixedQuotientSliceTransfer_of_principalAveraging B U H T hU hΩ hInv
      hH hT μG μB μH μT ν νB hν hνB hM P hPsurj hP f
    have hD := (regularCentralizerStructure F B r hr).2.2.1
    have hiD (y : C) : i y ∈ D := by
      apply (IdempotentCentralizer.mem_centralizer_singleton_iff F).mpr
      simpa only [r, map_mul] using congrArg i (hC y₀ y)
    let j (y : C) : D := ⟨i y, hiD y⟩
    obtain ⟨bB, hbB₀, hbB⟩ := hBound r hr hD μB μT νB hνB b
    let c (y : C) := Real.sqrt
      (LinearHaarScaling.Internal.absE ((sliceIntertwiner (i y) (i y)).charpoly.coeff 0)).toReal
    have hCont : Continuous c := (continuous_sliceDiscriminantWeight F S).comp hi
    have hc (y : C) : 0 ≤ c y := Real.sqrt_nonneg _
    let M := c s + 1
    have hM₀ : 0 ≤ M := by linarith [hc s]
    have hNearM : ∀ᶠ y in 𝓝 s, c y ≤ M :=
      (hCont.continuousAt.eventually_lt continuousAt_const (lt_add_one (c s))).mono fun _ h => h.le
    refine ⟨M * bB, mul_nonneg hM₀ hbB₀, ?_⟩
    filter_upwards [hNear, hNearM] with y hyU hyM hy
    have hyB : i y ∈ regularSet F B := (hReg (i y) hyU).mp hy
    have hTransfer := hb ⟨i y, hyU⟩ (fun q => cartanOrbitalPoint F x hC (q, y))
      (fun q => cartanOrbitalPoint F r hD (q, j y)) (fun _ => rfl) (fun _ => rfl)
      (fun c => integrable_cartanOrbitalPoint F hr hD νB (j y) hyB c)
    rw [hTransfer.2]
    change adjointEtaWeight F ((i y : B) : A) *
      ‖∫ q, b (cartanOrbitalPoint F r hD (q, j y)) ∂νB‖ ≤ _
    rw [adjointEtaWeight_slice F hCompl (i y) (hInj _ hyU) hy hyB]
    change (adjointEtaWeight F (i y) * c y) * ‖∫ q, b (cartanOrbitalPoint F r hD (q, j y)) ∂νB‖ ≤ _
    rw [mul_comm (adjointEtaWeight F (i y)), mul_assoc]
    exact mul_le_mul hyM (hbB (j y) hyB) (mul_nonneg (adjointEtaWeight_nonneg F _) (norm_nonneg _)) hM₀
  · refine ⟨0, le_rfl, hNear.mono fun y hyU hy => ?_⟩
    exact (hExist ⟨y, hyU, hy⟩).elim

end Langlands.HarmonicAnalysis.UnitConjugation
