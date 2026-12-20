import Langlands.GroupScheme.Loop.NormalizedComponentSequence
import Langlands.GroupScheme.Loop.PicardComponentSequenceProof
import Langlands.GroupScheme.IntegralModel.NormalizedWeilProof
import Langlands.Ngo.Local.FreeWeilConnectedProof
import Langlands.Ngo.Local.WeilConstancy
import Langlands.Ngo.LinearSpringer.BranchExtensionProof

/-! # Passage to the connected normalized model -/

noncomputable section
universe u v w

open CategoryTheory _root_.AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IntegralModel CommutativeAlgebra.NormalizedCover
open scoped HenselianComponents

set_option maxHeartbeats 2000000 in
theorem normalizedComponentSequence : NormalizedComponentSequenceStatement.{u,v,w} := by
  intro K _ _ ht C X _ _ _ _ _ _ _ _ W _ _ hW ρ τ L _ _ _ y hd hi G _ _ j hj Λ _ v hv hk
  have : IsAffineHom G.toGrp.X.hom := isAffineHom_of_isAffine _
  have hn : (Nat.card W : LaurentSeries K) ≠ 0 := by
    intro h
    apply hW.ne_zero
    apply (algebraMap K (LaurentSeries K)).injective
    rw [map_natCast, map_zero, h]
  let T := (baseChange (Spec.algebraMap (PowerSeries K) (LaurentSeries K))).obj G.toGrp
  have he : IsIso (FixedWeil.baseComparison (LaurentSeries K) ρ τ j) := by
    unfold FixedWeil.baseComparison
    infer_instance
  have hc : ConnectedSpace T.X.left := Ngo.Local.freeWeilConnected
    (FixedWeil.baseAction (LaurentSeries K) ρ) τ y hn hd hi T
    (asIso (FixedWeil.baseComparison (LaurentSeries K) ρ τ j))
  obtain ⟨hg, H, hA, hS, d, hN, hB, _⟩ := normalizedNeron K C X W hW ρ τ G j hj
  have : IsAffineHom H.toGrp.X.hom := isAffineHom_of_isAffine _
  obtain ⟨P, hP⟩ := smoothAffineGrassmannianFiniteType K H.toGrp hS inferInstance
  obtain ⟨_, _, _, _, hfin, hfree, _⟩ := normalization (PowerSeries K) (LaurentSeries K) C
  have : Module.Flat (PowerSeries K) (algebra (PowerSeries K) (LaurentSeries K) C) :=
    Module.Flat.of_free
  have hu := LaurentUnitsDescend.of_normalization Ngo.LinearSpringer.branchExtension K C
  have hD := (hu.discrete d P hP).1
  have hf := AffinePointComparison.isIso_baseChange_map (LaurentSeries K) _
    (isIso_normalizedComparison (LaurentSeries K) ρ τ j d hg hj)
  exact ⟨hc, hv, hg, H, hA, hS, d, hN, hB, normalizedModel_compatible _ ρ τ j d hg hj,
    ⟨P, hP, hD⟩, picardComponentSequence ht G.toGrp H.toGrp _ hc hf P hD v hv (hk H.toGrp d)⟩

end Langlands.GroupScheme.Loop
