import Batteries.Tactic.OpenPrivate
import Langlands.Representation.Archimedean.CoverOppositeCell
import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRayConjugation

/-! # The opposite radical in the inducing quotient -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Function Langlands.LinearLieGroup Set _root_.Topology

open private nilradical_le_lieAlgebra parabolicSubalgebra_le_lieAlgebra expUnit_mem_parabolicUnits
  from Langlands.Representation.Archimedean.CoverOppositeCell

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

local notation "N" => P.coverNbar (MonoidHom.id G)
local notation "S" => P.inducingSubgroup

/-- The orbit map from the opposite radical to the right coset space `G / (Z_G(A) N)`. -/
def oppositeCellMap (n : N) : G ⧸ S :=
  QuotientGroup.mk (n : G)

private theorem eq_one_of_mem_oppositeRadical_of_mem_inducing {g : G}
    (hg : g ∈ N) (hs : g ∈ S) : g = 1 := by
  apply R.toUnits_injective
  rw [map_one]
  exact P.eq_one_of_mem_oppositeContractUnits_of_mem_parabolicUnits
    (P.oppositePair.toUnits_mem_contractUnits_iff.mpr (P.coverNbar_id ▸ hg)) hs

theorem injective_oppositeCellMap : Injective P.oppositeCellMap := by
  intro n₁ n₂ h
  have hs : (n₁ : G)⁻¹ * n₂ ∈ S := QuotientGroup.eq.mp h
  have hn : (n₁ : G)⁻¹ * n₂ ∈ N := Subgroup.mul_mem _ (Subgroup.inv_mem _ n₁.property) n₂.property
  exact Subtype.ext (inv_mul_eq_one.mp (P.eq_one_of_mem_oppositeRadical_of_mem_inducing hn hs))

private theorem coe_oppositeRadicalEquiv_symm (n : P.oppositePair.nilradicalSubgroup) :
    ((P.oppositeRadicalEquiv.symm n : N) : G) = n :=
  MulEquiv.subgroupCongr_symm_apply P.coverNbar_id n

private theorem exists_oppositeCell_lift_near_one :
    ∃ (O : Set G) (a : G → N), IsOpen O ∧ 1 ∈ O ∧
      ContinuousOn a O ∧ ∀ g ∈ O, P.oppositeCellMap (a g) = QuotientGroup.mk g := by
  let Q := P.oppositePair
  obtain ⟨hsup, hdisj⟩ := P.oppositeNilradical_sup_parabolicSubalgebra
  obtain ⟨U, α, β, hU, h1, hα, _, hαβ, hprod⟩ :=
    R.isExpLieAlgebra.exists_exp_mul_exp (nilradical_le_lieAlgebra Q)
      (parabolicSubalgebra_le_lieAlgebra P) hsup.ge hdisj
  let x (g : G) : 𝔸 := R.toUnits g
  let a (g : G) : Q.nilradical := ⟨α (x g), (hαβ (x g)).1⟩
  let e := Q.nilradicalExpHomeomorph.trans P.oppositeRadicalEquiv.symm.toHomeomorph
  have hx : Continuous x := Units.continuous_val.comp R.isEmbedding.continuous
  refine ⟨x ⁻¹' U, e ∘ a, hU.preimage hx, ?_, ?_, ?_⟩
  · simpa only [Set.mem_preimage, x, map_one, Units.val_one] using h1
  · apply e.continuous.comp_continuousOn
    rw [IsEmbedding.subtypeVal.continuousOn_iff]
    exact hα.continuousOn.comp hx.continuousOn (fun _ hg => hg)
  · intro g hg
    apply QuotientGroup.eq.mpr
    have he : expUnit 𝔸 (α (x g)) * expUnit 𝔸 (β (x g)) = R.toUnits g :=
      Units.ext (hprod (R.toUnits g) ⟨g, rfl⟩ hg)
    have ha : R.toUnits ((e (a g) : N) : G) = expUnit 𝔸 (α (x g)) := by
      let n : P.oppositePair.nilradicalSubgroup := Q.nilradicalExpHomeomorph (a g)
      exact (congrArg R.toUnits (P.coe_oppositeRadicalEquiv_symm n)).trans
        (Q.toUnits_nilradicalExpHomeomorph (a g))
    change R.toUnits (((e (a g) : N) : G)⁻¹ * g) ∈ P.parabolicUnits
    rw [map_mul, map_inv, ha, ← he, inv_mul_cancel_left]
    exact expUnit_mem_parabolicUnits P (hαβ (x g)).2

/-- The orbit map identifies the opposite radical with an open subset of the inducing quotient. -/
theorem isOpenEmbedding_oppositeCellMap : IsOpenEmbedding P.oppositeCellMap := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (QuotientGroup.continuous_mk.comp continuous_subtype_val) P.injective_oppositeCellMap ?_
  obtain ⟨O, a, hO, h1, ha, hcoset⟩ := P.exists_oppositeCell_lift_near_one
  have ha1 : a 1 = 1 := P.injective_oppositeCellMap (hcoset 1 h1)
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨n, hn, rfl⟩
  let T := O ∩ (fun g => n * a g) ⁻¹' U
  have hT : IsOpen T := (continuousOn_const.mul ha).isOpen_inter_preimage hO hU
  have h1T : 1 ∈ T := ⟨h1, by simpa [ha1] using hn⟩
  let L := Homeomorph.mulLeft (n : G)
  have hopen : IsOpen (QuotientGroup.mk '' (L '' T) : Set (G ⧸ S)) :=
    QuotientGroup.isOpenMap_coe _ (L.isOpenMap _ hT)
  have hmem : P.oppositeCellMap n ∈ QuotientGroup.mk '' (L '' T) :=
    ⟨L 1, ⟨1, h1T, rfl⟩, by simp [L, oppositeCellMap]⟩
  apply Filter.mem_of_superset (hopen.mem_nhds hmem)
  rintro _ ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  refine ⟨n * a g, hg.2, ?_⟩
  exact QuotientGroup.mk_mul_left_cancel_iff.mpr (hcoset g hg.1)

end Langlands.RealReductive.ParabolicPair
