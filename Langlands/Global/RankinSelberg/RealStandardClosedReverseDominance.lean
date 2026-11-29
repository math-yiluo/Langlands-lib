import Langlands.Global.RankinSelberg.RealStandardReverseJetComparison
import Langlands.Global.RankinSelberg.RealStandardCompactDiracProof
import Langlands.Representation.Archimedean.RealSmoothComparisonClosedImage
import Langlands.Representation.Archimedean.RealStandardJacquetExponent
import Langlands.Representation.Archimedean.RealLanglandsDominanceOrder

/-! # Closed reverse operators by strict Langlands dominance -/

noncomputable section

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Strict dominance of the proper constituents gives a closed reverse
operator on every Langlands-ordered real standard module. -/
def RealStandardClosedReverseDominanceStatement : Prop :=
  RealLanglandsConstituentDominanceStatement.{0} → RealStandardClosedReverseStatement

set_option maxHeartbeats 1900000 in
theorem realStandardClosedReverse_of_constituentDominance : RealStandardClosedReverseDominanceStatement := by
  intro hStrict r ds hRank hOrder
  let n := r + 1
  let support := realExponentSupport ds
  let d₀ : RealBlocksWithSupport support := ⟨ds, List.Perm.refl _⟩
  have close (d : RealBlocksWithSupport support) : realRank d.val = n →
      Langlands.Archimedean.IsRealLanglandsOrdered d.val → RealStandardClosedReverseFor r d.val := by
    induction d using (realLanglandsDominanceOrder support).induction with
    | h d ih =>
      intro hd ho
      apply realStandardReverseJetComparison r d.val hd
      intro J _ _ η θ hJ haJ hiJ ⟨W, hW, q, hW₀, hq⟩
      let _ : Nontrivial J := hiJ.1
      obtain ⟨es, he, hEO, p, hp₀, hp⟩ := realLanglandsQuotient n J η θ hJ hiJ haJ
      have hTop : IsGKSubmodule (realStandardRep n es) (realStandardLie n es)
          (⊤ : Submodule ℂ (Automorphic.realStandardKFinite n es)) :=
        ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
      let pTop := p.comp (⊤ : Submodule ℂ (Automorphic.realStandardKFinite n es)).subtype
      have hpTop : IsGKSubquotientMap η θ hTop pTop := by
        refine ⟨?_, fun k x => hp.map_realStandardRep k x.val, fun X x => hp.map_realStandardLie X x.val⟩
        intro y
        obtain ⟨x, rfl⟩ := hp.surjective hiJ hp₀ y
        exact ⟨⟨x, Submodule.mem_top⟩, rfl⟩
      obtain ⟨w, hw⟩ := realStandardSubquotientExponent n d.val es J η θ W ⊤ hW hTop q pTop hq hpTop
      let e : RealBlocksWithSupport support := ⟨es, (realExponentSupport_perm_of_positionExponent hd he hw).trans d.property⟩
      have hLT : RealLanglandsStrictlyBelow e.val d.val := hStrict n d.val es hd he ho hEO J η θ hJ hiJ haJ W hW hW₀ q hq p hp₀ hp
      have hReverse : RealStandardClosedReverseFor r es := ih e hLT he hEO
      have hImage := realStandardClosedImageFor_of_closedReverseFor r es he hEO hiJ p hp₀ hp hReverse
      exact realSmoothComparison_of_closedScalarImageFor RealStandardCompactDirac.realStandardCompactDirac hJ haJ
        (realPrincipalSeriesClosedImageFor_of_standardClosedImageFor r hImage)
  exact close d₀ hRank hOrder

end Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach

namespace Langlands.Archimedean

open Langlands.Global.RankinSelbergGlobal.RealStandardCompactBanach
open Langlands.Global.RankinSelbergGlobal.RealStandardCompactDirac

universe uV uE₁ uE₂

/-- The exact real word-seminorm bound follows from strict dominance of the
proper constituents of real standard modules. -/
theorem realSmoothCasselmanWallachBound_of_constituentDominance
    (h : RealLanglandsConstituentDominanceStatement.{0}) :
    RealSmoothCasselmanWallachBoundStatement.{uV, uE₁, uE₂} :=
  realSmoothCasselmanWallachBound_of_compactDirac_closedImage realStandardCompactDirac
    (realPrincipalSeriesClosedImage_of_standardClosedImage
      (realStandardClosedReverseReduction (realStandardClosedReverse_of_constituentDominance h)))

end Langlands.Archimedean
