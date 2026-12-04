import Langlands.GroupScheme.Torus.InducedFieldIso
import Langlands.GroupScheme.Torus.InducedBasisTransport
import Langlands.GroupScheme.Torus.CocharacterFieldTransport

/-! # Induced tori after extension through a common splitting field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.GroupScheme

open StarActionFiniteStage

variable {k K L M : Type u} [Field k] [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
  [IsScalarTower k K M] [IsScalarTower k L M]
  [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional K M] [IsGalois K M]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "T_L" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k L)) T
local notation "T_M" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k M)) T
include M in
/-- Inducedness persists in a field square with a common overfield containing
the original splitting field and finite Galois over the larger base. -/
theorem IsInducedTorus.baseChange_of_common_splitting (hT : IsInducedTorus T)
    (hL : IsSplitTorus (T_L).toGrp) : IsInducedTorus T_K := by
  obtain ⟨I, _, B, hB⟩ := hT.exists_permuted_basis L hL
  let b := algebraBaseMap k L
  let j := algebraBaseMap L M
  let c := algebraBaseMap k M
  let hc : j ≫ b = c := Lie.algebraBaseMap_tower
  let q : characterLattice T_L ≃+ characterLattice T_M :=
    (characterLattice.baseChangeEquiv j T_L hL).trans
      (characterLattice.congr (towerIsoOf b j T c hc).symm)
  have hq (χ : characterLattice T_L) : q χ = towerCharacterOf b j T c hc χ := rfl
  let hc' : algebraBaseMap K M ≫ algebraBaseMap k K = c := Lie.algebraBaseMap_tower
  let e := (characterLattice.scalarExtensionGaloisEquiv hc' T).toLinearEquiv
  let B' := B.map (q.toIntLinearEquiv.trans e)
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, ?_, I, B', ?_⟩
  · apply (IsSplitTorus.baseChange_fieldTower_iff k K M T.toGrp).mp
    exact hL.baseChange_fieldTower k L M T.toGrp
  intro σ a
  let τ := σ.restrictScalars k
  let τL := τ.restrictNormal L
  have hcomm : j ≫ galoisBaseMap k L τL = galoisBaseMap k M τ ≫ j := by
    change Spec.map (CommRingCat.ofHom (algebraMap L M)) ≫
      Spec.map (CommRingCat.ofHom τL.toRingHom) =
        Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap L M))
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext fun x => τ.restrictNormal_commutes L x
  have ht (χ : characterLattice T_L) :
      q (characterLattice.galoisRepresentation k L T τL χ) =
        characterLattice.galoisRepresentation k M T τ (q χ) := by
    rw [hq, hq]
    exact towerCharacterOf_transport b j T c hc (galoisBaseMap k L τL)
      (galoisBaseMap_over k L τL) (galoisBaseMap k M τ) (galoisBaseMap_over k M τ) hcomm χ
  obtain ⟨a', ha'⟩ := hB τL a
  refine ⟨a', ?_⟩
  change characterLattice.galoisRepresentation K M T_K σ (e (q (B a))) =
    e (q (B a'))
  have he (χ : characterLattice T_M) :
      e χ = (towerIsoOf (algebraBaseMap k K) (algebraBaseMap K M) T c hc').inv ≫ χ := rfl
  rw [he, he, ← characterLattice.galoisRepresentation_scalarExtension hc' T σ, ← ht, ha']

/-- Let `L/k` be finite Galois, and let `M` contain both `K` and `L` with `M/K` finite
Galois. An induced torus over `k` that splits over `L` stays induced over `K`. -/
def InducedCommonSplittingStatement : Prop :=
  ∀ (k K L M : Type u) [Field k] [Field K] [Field L] [Field M]
    [Algebra k K] [Algebra k L] [Algebra k M] [Algebra K M] [Algebra L M]
    [IsScalarTower k K M] [IsScalarTower k L M]
    [FiniteDimensional k L] [IsGalois k L] [FiniteDimensional K M] [IsGalois K M]
    (T : CommGroupScheme (Spec (CommRingCat.of k))),
    IsInducedTorus T →
    IsSplitTorus
      (CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k L)) T).toGrp →
    IsInducedTorus
      (CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T)

theorem inducedCommonSplitting : InducedCommonSplittingStatement.{u} := by
  intro k K L M _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T hT hL
  exact IsInducedTorus.baseChange_of_common_splitting (M := M) hT hL

end Langlands.GroupScheme
