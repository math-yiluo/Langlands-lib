import Langlands.Covering.KazhdanPatterson.KPTemperedBlockCenter
import Langlands.Covering.KazhdanPatterson.KPOneBlockMetaplecticTensor
import Langlands.Covering.KazhdanPatterson.KPCasselmanSufficiencyStatement
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Maximizing the number of blocks with unitary uniformizer actions -/

noncomputable section

namespace Langlands.KazhdanPatterson.TemperedSummand

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open CategoryTheory
open CuspidalSupport.LeviAdmissibility (oneBlock)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (P : KPGenuineSmoothRep.{0, 0} σ D.topology ε)

/-- The normalized Jacquet module has an irreducible quotient satisfying the block tests. -/
def HasUnitQuotient (B : BlockShape r) : Prop :=
  letI := D.topology
  ∃ τ : KPGenuineLeviSmoothRep.{0, 0} σ D.topology ε B,
    τ.obj.IsIrreducible ∧ τ.obj.IsQuotient ((kpNormalizedJacquet σ D hn ε B).obj P).obj ∧
      UnitBlocks σ B τ.obj.representation

section Twisted

variable (hr : 0 < r) (K : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (T : LocalSplitData (projection (K.pointwiseMul (determinantTwist H c))))
  (V : KPGenuineSmoothRep.{0, 0} (K.pointwiseMul (determinantTwist H c)) T.topology ε)

set_option quotPrecheck false
local notation "G" => K.pointwiseMul (determinantTwist H c)
local notation "B₁" => oneBlock r hr

/-- Irreducibility survives taking the one-block Jacquet module. -/
theorem oneBlock_irreducible (hi : letI := T.topology; V.obj.IsIrreducible) :
    letI := T.topology
    ((kpNormalizedJacquet G T hn ε B₁).obj V).obj.IsIrreducible := by
  let := T.topology
  let e := kpShapeLeviEquiv G T Finset.univ (kpRootShape_univ_eq_oneBlockShape r hr)
  let f := kpWholeLeviEquiv G T
  exact SmoothRep.isIrreducible_of_iso (oneBlockJacquetIso hr K hn H c T ε V).symm
    ((isIrreducible_comp_continuousMulEquiv_iff _ e.symm).mpr
      ((isIrreducible_comp_continuousMulEquiv_iff _ f).mpr hi))

private theorem oneBlock_unit (hi : letI := T.topology; V.obj.IsIrreducible)
    (hu : letI := T.topology; Nonempty (UnitaryCentralCharacter V.obj.representation)) :
    HasUnitQuotient G T hn ε V B₁ := by
  let := T.topology
  obtain ⟨χ⟩ := hu
  let J := (kpNormalizedJacquet G T hn ε B₁).obj V
  refine ⟨J, oneBlock_irreducible hn ε hr K H c T V hi, ⟨𝟙 _, fun v => ⟨v, rfl⟩⟩, ?_⟩
  intro i
  let x := kpLeviPrefixUniformizerPower G B₁ 1
  have hx := kpLeviPrefixUniformizerPower_mem_center G B₁ 1
  refine ⟨⟨x, hx⟩, ?_, ?_⟩
  · intro j
    have hj : j.val < 1 := j.isLt
    have hij : j = i := by
      apply Fin.ext
      have : i.val < 1 := i.isLt
      omega
    dsimp only [x]
    rw [coveredLeviBlockProjection_kpLeviPrefixUniformizerPower, Pi.pow_apply]
    simp only [kpPrefixUniformizerBlocks, ite_eq_left hj, ite_eq_left hij]
  · let e := kpShapeLeviEquiv G T Finset.univ (kpRootShape_univ_eq_oneBlockShape r hr)
    let f := kpWholeLeviEquiv G T
    let g := f.toMonoidHom.comp e.symm.toMonoidHom
    have hg : Function.Surjective g := f.surjective.comp e.symm.surjective
    let z : Subgroup.center (G).Extension :=
      ⟨g x, Subgroup.map_center_le_center (f := g) hg ⟨x, hx, rfl⟩⟩
    let E := SmoothRep.equivOfIso (oneBlockJacquetIso hr K hn H c T ε V)
    refine ⟨_, χ.norm_eq_one z, fun v => ?_⟩
    apply E.toLinearEquiv.injective
    rw [map_smul]
    exact (E.toIntertwiningMap.isIntertwining _ _ x v).trans (χ.acts z _)

include hr in
/-- A positive rank representation with unitary central character admits a longest
shape with an irreducible Jacquet quotient satisfying the block tests. -/
theorem exists_maximal (hi : letI := T.topology; V.obj.IsIrreducible)
    (hu : letI := T.topology; Nonempty (UnitaryCentralCharacter V.obj.representation)) :
    ∃ B : BlockShape r, HasUnitQuotient G T hn ε V B ∧
      ∀ C : BlockShape r, HasUnitQuotient G T hn ε V C → C.length ≤ B.length := by
  classical
  let : Fintype (BlockShape r) := Fintype.ofEquiv _ (BlockShape.leviRootSubsetEquiv r).symm
  let S := Finset.univ.filter (HasUnitQuotient G T hn ε V)
  have hS : S.Nonempty := ⟨B₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    oneBlock_unit hn ε hr K H c T V hi hu⟩⟩
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image BlockShape.length hS
  exact ⟨B, (Finset.mem_filter.mp hB).2, fun C hC =>
    hmax C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)⟩

end Twisted

end Langlands.KazhdanPatterson.TemperedSummand
