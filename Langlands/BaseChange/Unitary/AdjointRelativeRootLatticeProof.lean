import Langlands.BaseChange.Unitary.AdjointRelativeRootLattice
import Langlands.BaseChange.Unitary.RationalBorelRootCoordinates
import Langlands.GroupScheme.Rational.QuasiSplitRootRestriction
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.Reductive.AdjointRootSpan
import Langlands.GroupScheme.Reductive.GeometricAdjoint
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof

/-! # The integral span of the relative roots in the adjoint case -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem adjointRelativeRootLattice (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    AdjointRelativeRootLattice R M D := by
  intro hG
  let H := AddSubgroup.closure {a : T.Lattice →+ ℤ | (∃ i, a = R.root i) ∨
    ∃ i f, R.kind i = .multipliable f ∧ 2 • a = R.root i}
  have := M.reductive.isAffineHom
  have := M.reductive.smooth
  have hB (α : characterLattice D.split) (hα : α ∈ relativeRoots D.borelSplitInclusion) :
      D.characterCoordinates α ∈ H := by
    apply AddSubgroup.subset_closure
    rcases (D.positiveRoots_complete α).mp hα with ⟨i, rfl⟩ | ⟨i, f, hf, he⟩
    · exact Or.inl ⟨i, D.characterCoordinates_positiveRoots i⟩
    · refine Or.inr ⟨i, f, hf, ?_⟩
      have hscale : D.characterCoordinates (2 • α) = 2 • D.characterCoordinates α :=
        map_nsmul D.characterCoordinates.toAddMonoidHom 2 α
      rw [← hscale, he, D.characterCoordinates_positiveRoots]
  have hrel (α : characterLattice D.split) (hα : α ∈ relativeRoots D.splitInclusion) :
      D.characterCoordinates α ∈ H := by
    rcases D.mem_borelSplitRoots_or_neg hα with hαB | hnegB
    · exact hB α hαB
    · have h := H.neg_mem (hB (-α) hnegB)
      have hneg : D.characterCoordinates (-α) = -D.characterCoordinates α :=
        map_neg D.characterCoordinates.toAddMonoidHom α
      rwa [hneg, neg_neg] at h
  let j := M.torusToBorel ≫ M.borelMap
  have hj : IsMaximalTorus j := M.isBorelPair.2
  obtain ⟨K, hK, hAlg, hT⟩ := hj.1
  let b := algebraBaseMap k K
  let TK := (CommGroupScheme.baseChange b).obj M.torus
  let SK := (CommGroupScheme.baseChange b).obj D.split
  let GK := (GroupScheme.baseChange b).obj M.group
  let jK : TK.toGrp ⟶ GK := (GroupScheme.baseChange b).map j
  have hTK : IsSplitTorus TK.toGrp := hT
  have hGK : IsAdjoint GK := hG.baseChange_fieldExtension
  have hred := hGK.isSemisimple.isConnectedReductive
  have := hred.isAffineHom
  have hjK : IsMaximalTorus (T := TK) jK :=
    (maximalTorusBaseChange k K M.group M.torus j hj.1 hj.2.1).mp hj
  obtain ⟨J, hJ, P, hP, hPred⟩ := rootDatumExistence K GK hred TK hTK jK hjK
  have hspan := hGK.rootSpan_eq_top hTK hjK P hP hPred
  let f : D.split ⟶ M.torus := Additive.ofMul D.splitToTorus
  let fK := (CommGroupScheme.baseChange b).map f
  have hf : CommGroupScheme.groupHom f ≫ j = D.splitInclusion := (Category.assoc _ _ _).symm
  have hfC : IsClosedSubgroup (CommGroupScheme.groupHom f) :=
    IsClosedSubgroup.of_comp hj.2.1 D.maximalSplit.1.2
  have : Mono (CommGroupScheme.groupHom fK).hom.hom.left := (hfC.baseChange b).mono
  let restrict : characterLattice TK →+ characterLattice SK :=
    characterRestrict (CommGroupScheme.groupHom fK)
  have hrestrict : Function.Surjective restrict :=
    (D.isSplitTorus_split.baseChange b).characterRestrict_surjective_of_mono hTK _
  let e := characterLattice.baseChangeEquiv b D.split D.isSplitTorus_split
  let φ := D.characterCoordinates.toAddMonoidHom.comp (e.symm.toAddMonoidHom.comp restrict)
  have hφ : Function.Surjective φ :=
    D.characterCoordinates.surjective.comp (e.symm.surjective.comp hrestrict)
  let hQ : IsQuasiSplit M.group := ⟨M.reductive, M.borel, M.borelMap, M.isBorelPair.1⟩
  have hle : P.rootSpan ℤ ≤ H.toIntSubmodule.comap φ.toIntLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hβ : P.root i ∈ roots (T := TK) jK := by
      rw [← hP.2.1]
      exact ⟨i, rfl⟩
    let β : roots (T := TK) jK := ⟨P.root i, hβ⟩
    let α := hQ.rootRestriction (L := K) D.splitInclusion j f
      D.isMaximalSplitTorus_splitInclusion hj hf hTK β
    have he : e α.val = restrict (P.root i) :=
      hQ.rootRestriction_baseChange (L := K) D.splitInclusion j f
        D.isMaximalSplitTorus_splitInclusion hj hf hTK β
    change D.characterCoordinates (e.symm (restrict (P.root i))) ∈ H
    rw [← he, e.symm_apply_apply]
    exact hrel α.val α.property
  change H = ⊤
  apply top_unique
  intro a _
  obtain ⟨x, rfl⟩ := hφ a
  have hx : x ∈ P.rootSpan ℤ := hspan.symm ▸ Submodule.mem_top
  exact hle hx

end Langlands.BaseChange.Unitary.PrincipalSeries
