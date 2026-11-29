import Langlands.Global.Arithmetic.HarrisPairedPlaceRealizationProof
import Langlands.LocalField.CharZeroPadicRealization

/-! # A totally complex number field realizing a given local field -/

noncomputable section

universe u

namespace Langlands.JacquetLanglands

open NumberField hiding FinitePlace
open Global Global.Harris LocalFactor.CommonClosure

/-- A characteristic-zero nonarchimedean local field is the completion of a
totally complex number field at a finite place. Two further distinct finite
places are available on the same field. -/
theorem exists_totallyComplex_completion (F : Type u) [Field F] [CharZero F]
    [ValuativeRel F] [topologyF : TopologicalSpace F] [IsNonarchimedeanLocalField F] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyComplex K)
      (v w r : FinitePlace K) (e : FiniteCompletion K v ≃+* F),
      v ≠ w ∧ v ≠ r ∧ w ≠ r ∧ Continuous e ∧ Continuous e.symm := by
  let p := CharZeroLocalField.residueChar F
  let : Fact p.Prime := CharZeroLocalField.fact_residueChar_prime F
  let Fp := CharZeroLocalField.padicField F
  let E : Extension Fp := ⟨⊥, inferInstance⟩
  obtain ⟨K, L, M, fieldK, fieldL, fieldM, numberK, numberL, numberM,
    cmK, _, _, algebraKL, algebraKM, algebraLM, _, _, _, P, Ps, _, _, _,
    _, _, _, _, _, _, hpairs, _, hcont, _⟩ :=
    harrisPairedPlaceRealization p Fp E
  let : Field K := fieldK
  let : Field L := fieldL
  let : Field M := fieldM
  let : NumberField K := numberK
  let : NumberField L := numberL
  let : NumberField M := numberM
  let : IsCMField K := cmK
  let : Algebra K L := algebraKL
  let : Algebra K M := algebraKM
  let : Algebra L M := algebraLM
  have htop : topologyF = Fp.canonicalTopology := by
    let : Algebra (Padic p) F := CharZeroLocalField.padicAlgebra F
    let : IsModuleTopology (Padic p) F := CharZeroLocalField.isModuleTopology F
    exact eq_moduleTopology (Padic p) F
  obtain ⟨_, h, hinv, _⟩ := hcont P (by simp)
  let e : FiniteCompletion K P.v ≃+* F := P.iso
  change @Continuous _ _ _ Fp.canonicalTopology e at h
  change @Continuous _ _ Fp.canonicalTopology _ e.symm at hinv
  have hhead := (List.pairwise_cons.mp hpairs).1
  have hnext := (List.pairwise_cons.mp (List.pairwise_cons.mp hpairs).2).1
  refine ⟨K, fieldK, numberK, inferInstance, P.v, conjPlace K P.v, Ps.v,
    e, hhead _ (by simp), hhead _ (by simp), hnext _ (by simp), ?_, ?_⟩
  · exact Eq.mpr (congrArg (fun t => @Continuous (FiniteCompletion K P.v) F _ t e) htop) h
  · exact Eq.mpr (congrArg (fun t => @Continuous F (FiniteCompletion K P.v) t _ e.symm) htop) hinv

end Langlands.JacquetLanglands
