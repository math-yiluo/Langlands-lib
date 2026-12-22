import Langlands.Stabilization.Global.HeckeDiscrete
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.GroupScheme.Rational.ParabolicCharacterLattice
import Langlands.Global.AdelicCharacterParameterEquivalences

/-! # Trace class on ordinary global Hecke fibres -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global
variable {F : Type} [Field F] [NumberField F]

namespace HeckeData
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G)

/-- With trivial central subgroup a Hecke test has compact support and a
finite open left level, in addition to adelic smoothness. -/
def toCompactTest (h : D.X = ⊥) (f : D.space) : CompactTest F G := by
  refine ⟨f.val, f.property.1, ?_, ?_⟩
  · obtain ⟨C, hc, supp⟩ := f.property.2.1
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    obtain ⟨y, hy, z, rfl⟩ := supp x hx
    have hz : z.val = 1 := Subgroup.mem_bot.mp (h ▸ z.property)
    rwa [hz, mul_one]
  · obtain ⟨b, hb⟩ := f.property.2.2.2
    exact ⟨b.level.toSubgroup, b.level.isOpen', hb.2.2.1⟩

@[simp] theorem toCompactTest_val (h : D.X = ⊥) (f : D.space) :
    (D.toCompactTest h f).val = f.val := rfl

end HeckeData

section Canonical

variable {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}

local notation "ρ" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "hρ" => norm_canonicalL2RightAction hG

omit [NumberField F] [LocallyOfFiniteType G.X.hom] in
include hG in
private theorem exists_height_coordinates :
    ∃ n : ℕ, Nonempty (RealCharacterDual F G ≃L[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let := (rationalCharacters_free_finite_of_smooth G).2
  let : FiniteDimensional ℝ (RealCharacterParameter F G) := Module.Finite.base_change ℤ ℝ _
  let : FiniteDimensional ℝ (RealCharacterDual F G) :=
    (realCharacterDualEquivParameterDual (F := F) (G := G)).symm.finiteDimensional
  exact ⟨_, ⟨(Module.finBasis ℝ (RealCharacterDual F G)).equivFun.toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ _).symm⟩⟩

set_option maxRecDepth 2048 in
/-- One spectral count on the discrete part suffices for every selection of
isotypic parts, even when infinitely many joint labels occur. -/
theorem traceClass_of_countedDiscreteSpectrum (R : CountedDiscreteSpectrum hs ρ)
    (S : Set (isotypicParts ρ hρ)) (f : CompactTest F G) :
    IsTraceClass (summandCompression (SelectedTrace.space S)
      (canonicalIntegratedAction F G hG f.val f.integrable)) := by
  obtain ⟨n, ⟨e⟩⟩ := exists_height_coordinates hG
  let B := ordinaryDatum hG e
  obtain ⟨U, hU, hf⟩ := f.exists_level
  let W := fun _ : Unit => ProperLevi.selectedSpan S
  let : ∀ i, CompleteSpace (W i) := fun _ => ProperLevi.selectedSpan.completeSpace S
  obtain ⟨rows⟩ := (R.level U hU).exists_ellipticRows hρ B W
    (fun _ => SelectedTrace.invariant S) (fun _ => selectedSpan_le_discretePart hρ S)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  obtain ⟨slice⟩ := nonempty_slice B
  have hz : ∀ x y, ρ (B.lift x) y = y := by
    rw [← ordinaryDatum.action hG e]
    exact B.action_lift (fun _ h => h)
  have ht := (rows.traceNormEstimate hρ (CanonicalSelectedTrace.orbit hG)
    (LinearIsometryEquiv.refl ℂ _) (finiteLevel_compact hU) f hf slice hz).2.1 () 0
  unfold Slice.compressedTest at ht
  simp only [B, ordinaryDatum.test_zero] at ht
  exact ht

end Canonical

namespace HeckeDiscrete
variable {X : HeckeStage F} [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    (D : HeckeDiscrete X) {d : ℕ} {hs : SmoothOfRelativeDimension d X.G.X.hom}

/-- Trace class on the entire global fibre, before its decomposition by level. -/
theorem operator_traceClass (R : CountedDiscreteSpectrum hs
    (canonicalL2RightAction F X.G centralSplitTorusCharacter.{0} D.reductive))
    {Q : Type*} (q : ↥(X.U.CA X.D) → Q) (t : ℝ) (c : Q) (f : X.D.space) :
    IsTraceClass (D.operator q t c f) :=
  traceClass_of_countedDiscreteSpectrum D.reductive R (D.parts q t c)
    (X.D.toCompactTest D.central f)

end HeckeDiscrete
end Langlands.Stabilization.Global
