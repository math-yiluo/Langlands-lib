import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceProof
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCenterOrthogonalNilpotentAnnihilation
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupCompactHoweFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupLieAlgebraSemisimpleDescent
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupOrbitalFourierRegularity

/-! # Regular orbital density for large subgroups of units -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory Module UnitConjugation RegularOrbitalDensityReduction

universe u v

/-- Local summability on regular subgroup orbits implies regular subgroup orbital density. -/
def LieAlgebraSubgroupRegularOrbitalDensityFromLocalSummabilityStatement : Prop :=
  (∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A] [IsSemisimpleRing A],
    ∀ X ∈ regularSet F A, SubgroupOrbitalFourierRegularityAt F A X) →
  LieAlgebraSubgroupRegularOrbitalDensityStatement.{u, v}

/-- Semisimple descent and nilpotent homogeneity give density by dimension induction. -/
theorem lieAlgebraSubgroupRegularOrbitalDensityFromLocalSummability :
    LieAlgebraSubgroupRegularOrbitalDensityFromLocalSummabilityStatement.{u, v} := by
  intro hRegular
  have hOff := lieAlgebraSubgroupDensityOffCentralNilpotent
  have hCentral := lieAlgebraSubgroupCentralNilpotentDensityReduction hOff
  have hConv := lieAlgebraNilpotentOrbitalConvergence
  have hHom := lieAlgebraSubgroupNilpotentOrbitalHomogeneity
  intro F _ _ _ _ _ A _ _ _ _
  suffices hDim : ∀ n, ∀ (B : Type v) [Ring B] [Algebra F B] [FiniteDimensional F B]
      [IsSemisimpleRing B], finrank F B = n → SubgroupRegularOrbitalDensityFor F (A := B) from
    @hDim (finrank F A) A _ _ _ _ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B _ _ _ _ hn
    have hSmall (C : Type v) [Ring C] [Algebra F C] [FiniteDimensional F C] [IsSemisimpleRing C]
        (hC : finrank F C < finrank F B) : SubgroupRegularOrbitalDensityFor F (A := C) :=
      ih (finrank F C) (hn ▸ hC) C rfl
    intro _ _ _ _
    let : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    let : T2Space B := t2Space_of_finiteDimensional F B
    intro Γ hΓ hIndex hComm f hf T hT
    refine hCentral F B hSmall Γ hΓ hIndex hComm f hf ?_ T hT
    intro Z hZ S hS
    obtain ⟨α, hα, _⟩ := exists_centerBump (F := F) (A := B)
    obtain ⟨R, hR, hEq⟩ := exists_centerOrthogonalSubgroupNilpotentInvariant_of_translate hα hZ hS
    rw [hEq f]
    let β := restrictCenterOrthogonal (F := F) (translateTest Z f)
    have hβ : CenterOrthogonalSubgroupVanishing F Γ β :=
      RegularSubgroupOrbitalVanishing.centerOrthogonalSubgroupVanishing_restrict
        (hf.translate_central ((Subalgebra.mem_center_iff (R := F)).1 hZ))
    change R β = 0
    by_cases hCenter : Subalgebra.center F B = ⊤
    · let : Γ.Normal := Subgroup.Normal.of_commutator_le _ hComm
      have hFull : CenterOrthogonalVanishing F B β := by
        intro a Y hY
        have hYCenter : (Y : B) ∈ Subalgebra.center F B := by
          rw [hCenter]
          exact Algebra.mem_top
        have hYZero : Y = 0 :=
          Subtype.ext (eq_zero_of_mem_center_of_mem_centerOrthogonal hYCenter Y.2)
        subst Y
        intro _ _ μG _ μH _ _ ν hν hconv
        have hCell : conjugationCentralizer (0 : B) ⊔ Γ = ⊤ := by
          rw [conjugationCentralizer_zero, top_sup_eq]
        change orbitalDistribution (0 : B) ν hconv (extendTest a β) = 0
        rw [← subgroupOrbitalDistribution_eq_orbitalDistribution 0 Γ hCell ν hconv]
        exact hβ a 0 hY μG μH ν hν hconv
      rw [centerOrthogonalVanishing_eq_zero_of_center_eq_top
        (lieAlgebraNilpotentInvariantSpanReduction hConv) hCenter hFull, map_zero]
    · exact subgroupCenterOrthogonalNilpotentAnnihilation hConv hHom hCentral F B hCenter hSmall
        Γ hΓ hIndex hComm
        (subgroupCenterOrthogonalFourierStability hOff F B hCenter (hRegular F B) hSmall
          Γ hΓ hIndex hComm)
        R hR β hβ

/-- Compact-support Howe finiteness supplies the regular orbital local summability input. -/
theorem lieAlgebraSubgroupRegularOrbitalDensity :
    LieAlgebraSubgroupRegularOrbitalDensityStatement.{u, v} :=
  lieAlgebraSubgroupRegularOrbitalDensityFromLocalSummability
    (subgroupOrbitalFourierRegularityFromHowe subgroupCompactHoweFiniteness)

end Langlands.HarmonicAnalysis
