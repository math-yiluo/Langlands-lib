import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable
import Langlands.Representation.Aubert.General.SemidirectModularCharacter

/-! # Modular characters of relative parabolics in covered standard Levis -/

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Langlands.KazhdanPatterson

open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- In a covered relative parabolic, the radical's conjugation modulus is
the modular character of the parabolic. Both factors in the continuous
semidirect decomposition are unimodular. -/
theorem kpLeviParabolic_modularCharacter {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    let M := kpStandardLevi σ K
    letI : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
    let P := (kpStandardParabolic σ I).subgroupOf M
    let U := (kpStandardUnipotent σ D hn I).subgroupOf M
    let hU : IsClosed (U : Set M) :=
      (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
    letI : LocallyCompactSpace P :=
      ((kpStandardParabolic_isClosed σ D hn I).preimage
        (continuous_subtype_val : Continuous ((↑) : M → σ.Extension))).locallyCompactSpace
    let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
    ∀ p : P, modularCharacter p =
      (HaarModulus.closedRestrictCharacter U hU P d.le_normalizer p : ℝ≥0) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NeZero n := ⟨fun h => hn (by simp [h])⟩
  let : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := kpStandardLevi σ K
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let : NonarchimedeanGroup M := subgroupNonarchimedean _
  let : SecondCountableTopology M := TopologicalSpace.Subtype.secondCountableTopology _
  let L := (kpStandardLevi σ I).subgroupOf M
  let U := (kpStandardUnipotent σ D hn I).subgroupOf M
  let P := (kpStandardParabolic σ I).subgroupOf M
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let hL : IsClosed (L : Set M) := (kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val
  let hU : IsClosed (U : Set M) := (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  let hP : IsClosed (P : Set M) := (kpStandardParabolic_isClosed σ D hn I).preimage continuous_subtype_val
  let : LocallyCompactSpace L := hL.locallyCompactSpace
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  have hLmod (m : L) : modularCharacter m = 1 := by
    let : LocallyCompactSpace (kpStandardLevi σ I) := (kpStandardLevi_isClosed σ D hn I).locallyCompactSpace
    let : MeasurableSpace L := borel L
    let : BorelSpace L := ⟨rfl⟩
    let : MeasurableSpace (kpStandardLevi σ I) := borel (kpStandardLevi σ I)
    let : BorelSpace (kpStandardLevi σ I) := ⟨rfl⟩
    have he : innerConjugation m = (e.trans (innerConjugation (e m))).trans e.symm :=
      ContinuousMulEquiv.ext fun x => Subtype.ext (Subtype.ext rfl)
    rw [modularCharacter_eq_innerConjugation, he, mulEquivHaarChar_trans_symm,
      ← modularCharacter_eq_innerConjugation]
    exact kpLevi_modularCharacter σ D hn I _
  exact d.modularCharacter_eq_restrictCharacter_of_unimodular (geo.2.2.1 I K hIK) hLmod
    (isUnimodularModulus_of_isLimitOfCompactSubgroups U hU (geo.2.1 I K hIK))

end Langlands.KazhdanPatterson
