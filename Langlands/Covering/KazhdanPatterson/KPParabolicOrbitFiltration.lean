import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Aubert.General.ParabolicSupportFiltration
import Langlands.Representation.Induction.ClosedSemidirectDecomposition

/-! # The Jacquet support filtration for covered parabolic induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open Aubert.General
open CategoryTheory
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B C : BlockShape r)

set_option maxHeartbeats 1300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The covered double cosets are enumerated by lifts of the minimal linear
representatives, with open initial unions for the action on the left quotient. -/
theorem exists_kpParabolicOrderedDoubleCosets :
    letI := D.topology
    ∃ (m : ℕ) (s : Geometric.OrderedDoubleCosets
        (kpParabolicTriple σ D hn B).P (kpParabolicTriple σ D hn C).P m)
      (e : Fin m ≃ {w : Equiv.Perm (Fin r) // Geometric.IsMinimalRepresentative B C w}),
      ∀ i, projection σ (s.representative i) = permutation r F (e i).val := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : T2Space (GeneralLinear r F) := LocalFieldTopology.generalLinear_t2Space F r
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : T2Space σ.Extension := D.t2Space
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  let S := kpParabolicTriple σ D hn B
  let T := kpParabolicTriple σ D hn C
  let W := {w : Equiv.Perm (Fin r) // Geometric.IsMinimalRepresentative B C w}
  let lift (w : W) := kpPermutationLift σ w.val
  have hbij : Function.Bijective (fun w : W => DoubleCoset.mk S.P T.P (lift w)⁻¹) :=
    doubleCoset_comap_bijective (projection_surjective σ) (B.parabolic F) (C.parabolic F)
      (fun w : W => permutation r F w.val) lift (fun w => projection_kpPermutationLift σ w.val)
      (FiniteGeneralLinear.parabolicDoubleCoset_bijective (k := F) B C)
  have : Finite (DoubleCoset.Quotient (S.P : Set σ.Extension) (T.P : Set σ.Extension)) :=
    Finite.of_surjective _ hbij.surjective
  obtain ⟨m, ⟨s₀⟩⟩ := Geometric.closedSubgroupOrbitOrdering σ.Extension S.P T.P
    S.closed_P T.closed_P inferInstance
  obtain ⟨e, s, hs⟩ := s₀.classifiedRepresentatives lift hbij
  exact ⟨m, s, e, fun i => (congrArg (projection σ) (hs i)).trans
    (projection_kpPermutationLift σ (e i).val)⟩

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each grade of the Jacquet support filtration is the normalized coinvariant
module of the compactly induced coefficient on the corresponding covered orbit. -/
def kpParabolicJacquetSupportOrbitIso :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := D.locallyCompactSpace
    letI := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI := D.nonarchimedeanGroup
    let S := kpParabolicTriple σ D hn B
    let T := kpParabolicTriple σ D hn C
    let dS := S.isSemidirectDecomposition
    let dT := T.isSemidirectDecomposition
    ∀ {m : ℕ} (s : Geometric.OrderedDoubleCosets S.P T.P m) (i : Fin m),
      (jacquetSupportFiltration.{u, v} dS S.closed_U dT T.closed_U s).graded i ≅
        smoothParabolicInducingFunctor dS S.closed_U
          (by
            rw [S.isSemidirectDecomposition_projection dS]
            exact continuous_kpParabolicTriple_projection σ D hn B) ⋙
          Geometric.orbitPiece S.P T.P (s.representative i) ⋙
            parabolicCoinvariantsFunctor dT T.closed_U := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let _ : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let _ : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let _ : T2Space σ.Extension := D.t2Space
  let _ : SigmaCompactSpace σ.Extension := kpExtension_sigmaCompactSpace σ D hn
  let S := kpParabolicTriple σ D hn B
  let T := kpParabolicTriple σ D hn C
  let dS := S.isSemidirectDecomposition
  let dT := T.isSemidirectDecomposition
  let _ : CompactSpace (Induction.LeftQuotient S.P) := kpParabolic_compactSpace σ D hn B
  have hp : Continuous dS.projection := by
    rw [S.isSemidirectDecomposition_projection dS]
    exact continuous_kpParabolicTriple_projection σ D hn B
  dsimp only
  intro m s i
  exact jacquetSupportOrbitIso dS S.closed_U hp dT T.closed_U S.closed_P T.closed_P
    (isLimitOfCompactSubgroups_subgroupOf T.U T.P T.closed_P
      (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn C)) s i

end Langlands.KazhdanPatterson
