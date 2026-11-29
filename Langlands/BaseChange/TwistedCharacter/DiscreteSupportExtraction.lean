import Langlands.BaseChange.TwistedCharacter.StandardTraceSupport
import Langlands.BaseChange.TwistedPseudoCoefficientSpectrumTwists
import Langlands.Representation.Induction.BlockInducingRecovery

/-! # Extracting a σ-discrete twist at a prescribed support -/

noncomputable section

namespace Langlands.BaseChange

open Classification GeneralLinear HarmonicAnalysis MeasureTheory
open PadicField.TopologicalData

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F] {p : ℕ} [Fact p.Prime]
  {E : PadicField.{v} p} [Algebra F E.Carrier] (T : E.TopologicalData)
  (hModule : letI := T.topology; IsModuleTopology F E.Carrier)
  (σ : E.Carrier ≃ₐ[F] E.Carrier) {n : ℕ}

set_option maxHeartbeats 1000000 in
/-- A twisted trace outside the proper-induction span has the same supercuspidal
support as an irreducible that admits an invariant unramified σ-discrete twist. -/
theorem exists_sigmaDiscreteSeries_twist_of_not_mem_sigmaProperInducedSpan (hn : 0 < n) :
    letI := T.topology
    letI := T.localField
    letI := T.valuativeRel
    letI := T.generalLinearTopologicalGroup n
    letI := hModule
    ∀ [T2Space (GeneralLinear n E.Carrier)]
      [LocallyCompactSpace (GeneralLinear n E.Carrier)]
      [TotallyDisconnectedSpace (GeneralLinear n E.Carrier)]
      [MeasurableSpace (GeneralLinear n E.Carrier)] [BorelSpace (GeneralLinear n E.Carrier)]
      (μ : Measure (GeneralLinear n E.Carrier)) [IsFiniteMeasureOnCompacts μ]
      [μ.IsMulLeftInvariant]
      (s : Multiset (CuspidalDatum.{max v z,v} T))
      (π : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier))
      (hπ : π.IsAdmissible), T.IsSupercuspidalSupport π s →
      ∀ A : SigmaIntertwiner σ n π.representation,
        twistedDistribution μ π.representation hπ A.toLinearMap ∉
          sigmaProperInducedSpan.{u,v,max v z} σ μ →
        ∃ Q : SmoothRep.{0,v,max v z} ℂ (GeneralLinear n E.Carrier),
          T.IsSupercuspidalSupport Q s ∧
          ∃ χ : GeneralLinear n E.Carrier →* ℂˣ, IsUnramifiedCharacter χ ∧
            (∀ g, χ (entrywiseAut σ n g) = χ g) ∧
            IsSigmaDiscreteSeries σ n (twist χ Q.representation) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  let := T.localField
  let := T.valuativeRel
  let := hModule
  intro _ _ _ _ _ μ _ _ s π hπ hs A hOutside
  classical
  by_contra hNone
  apply hOutside
  apply stableLanglandsTraceSpan_of_support.{u,v,z} T hModule σ hn μ _ s _ π hπ hs A
  intro t B τ ht hτ
  by_cases hProper : 2 ≤ t.shape.length
  · exact temperedStandardTrace_mem_sigmaProperInducedSpan T hModule σ t hProper μ B
  have hLen : t.shape.length = 1 := by
    by_contra hNe
    have hZero : t.shape.length = 0 := by omega
    have hSum : (∑ i : Fin t.shape.length, t.shape.size i) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hi := i.isLt
      omega
    exact hn.ne' (t.shape.sum_eq.symm.trans hSum)
  obtain ⟨hStdIrr, χ, hχ, hχσ, hTemp⟩ :=
    singleBlockStandard_irreducible_essentiallyTempered T hModule σ t hLen
  let R := t.standardModule
  let AStd := temperedStandardSigmaIntertwiner T hModule σ t B
  have hStdAdm := temperedStandard_isAdmissible T t
  obtain ⟨hτIrr, q, hq, _⟩ := ht
  let := hStdIrr
  let := hτIrr
  have hq0 : q ≠ 0 := by
    intro h
    have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear n E.Carrier))
        τ.representation.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule _).mp hτIrr
    have : Nontrivial τ.representation.asModule :=
      IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n E.Carrier)) _
    have : Nontrivial τ := τ.representation.asModuleEquiv.toEquiv.symm.nontrivial
    obtain ⟨w, hw⟩ := exists_ne (0 : τ)
    obtain ⟨v, rfl⟩ := hq w
    exact hw (by rw [h]; rfl)
  let e : R.representation.Equiv τ.representation :=
    Representation.IntertwiningMap.ofBijective q
      ((Representation.IsIrreducible.bijective_or_eq_zero q).resolve_right hq0)
  have hRSupp := hτ.of_iso (SmoothRep.mkIso e.symm)
  let Aχ := twistTwistedIntertwiner (entrywiseAut σ n) χ hχσ AStd
  have hχAdm : IsAdmissible (twist χ R.representation) :=
    (isAdmissible_twist_iff χ R.representation hχ.isOpen_ker).mpr hStdAdm
  have hχIrr : (twist χ R.representation).IsIrreducible :=
    (isIrreducible_twist_iff χ R.representation).mpr hStdIrr
  by_contra hTrace
  apply hNone
  refine ⟨R, hRSupp, χ, hχ, hχσ, hχAdm, hχIrr, hTemp, ⟨Aχ⟩, ?_⟩
  intro C hC X _ _ Ξ hΞ hΞσ
  refine ⟨fun eInd => ?_⟩
  obtain ⟨BΞ⟩ := hΞσ
  obtain ⟨hΞIrr, hΞAdm⟩ := C.isIrreducible_isAdmissible_of_smoothInduced hΞ
    ((isIrreducible_iff_of_equiv eInd).mp hχIrr) (isAdmissible_of_equiv eInd hχAdm)
  have hIn := twistedDistribution_mem_sigmaProperInducedSpan_of_equiv σ μ C hC Ξ
    hΞAdm hΞIrr BΞ hχAdm hχIrr Aχ eInd.symm
  let L := sigmaProperInducedSpan.{u,v,max v z} σ μ
  have hInv : IsUnramifiedCharacter χ⁻¹ := hχ.inv
  have hInvσ (g : GeneralLinear n E.Carrier) : χ⁻¹ (entrywiseAut σ n g) = χ⁻¹ g :=
    congrArg Inv.inv (hχσ g)
  have hMap := characterTwistDistribution_map_sigmaProperInducedSpan_le.{u,v,max v z}
    σ μ ⟨0, hn⟩ χ⁻¹ hInv hInvσ
  have hBack : characterTwistDistribution χ⁻¹ hInv.isOpen_ker
      (twistedDistribution μ (twist χ R.representation) hχAdm Aχ.toLinearMap) ∈ L :=
    hMap (Submodule.mem_map_of_mem hIn)
  have hEq : characterTwistDistribution χ⁻¹ hInv.isOpen_ker
      (twistedDistribution μ (twist χ R.representation) hχAdm Aχ.toLinearMap) =
      twistedDistribution μ R.representation hStdAdm AStd.toLinearMap := by
    change characterTwistDistribution χ⁻¹ hInv.isOpen_ker
      (twistedDistribution μ (twist χ R.representation) hχAdm AStd.toLinearMap) = _
    rw [twistedDistribution_twist_eq_comp μ _ hStdAdm _ _ hχ.isOpen_ker]
    ext f
    simp only [characterTwistDistribution_apply, LinearMap.comp_apply]
    congr 1
    ext g
    simp only [characterMultiplyTest_apply]
    change (χ g : ℂ) * ((((χ g)⁻¹ : ℂˣ) : ℂ) * f g) = f g
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  exact hTrace (hEq ▸ hBack)

end Langlands.BaseChange
