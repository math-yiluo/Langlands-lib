import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Langlands.Representation.RealReductive.ZeroGroupLieAlgebra
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraStatement

/-!
# The Lie algebra of the zero Levi subgroup
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

namespace ParabolicPair

theorem mem_leviGroup_lieAlgebra {X : 𝔸} :
    X ∈ P.leviGroup.lieAlgebra ↔ X ∈ P.leviLie := by
  rw [P.leviGroup.mem_lieAlgebra, P.mem_leviLie]
  constructor
  · intro h
    refine ⟨R.mem_lieAlgebra.mpr fun t => ?_, fun H hH => ?_⟩
    · obtain ⟨g, hg⟩ := h t
      exact ⟨g, hg⟩
    · have hcomm (t : ℝ) : Commute (NormedSpace.exp (t • X)) H := by
        obtain ⟨g, hg⟩ := h t
        rw [← hg, P.leviGroup_toUnits_apply]
        exact (P.mem_leviUnits.mp (P.toUnits_mem_leviUnits_iff.mpr g.property)).2 H hH
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
      have hleft := hd.mul_const H
      rw [show (fun t : ℝ => NormedSpace.exp (t • X) * H) =
        (fun t : ℝ => H * NormedSpace.exp (t • X)) from funext fun t => (hcomm t).eq] at hleft
      exact hleft.unique (hd.const_mul H)
  · rintro ⟨hX, hcomm⟩ t
    refine ⟨P.leviExp (t • (⟨X, P.mem_leviLie.mpr ⟨hX, hcomm⟩⟩ : P.leviLie)), ?_⟩
    rw [P.leviGroup_toUnits_apply, P.toUnits_leviExp, coe_expUnit]
    rfl

theorem mem_leviGroup_lieSplitComponent {X : P.leviGroup.lieAlgebra} :
    X ∈ P.leviGroup.lieSplitComponent ↔ (X : 𝔸) ∈ P.splitPart := by
  rw [P.leviGroup.mem_lieSplitComponent_iff_commute, P.leviGroup_dagger]
  constructor
  · rintro ⟨hdagger, hcomm⟩
    apply P.mem_splitPart _ (P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp X.property)).1 hdagger
    intro Y hY hYcomm
    exact (hcomm ⟨Y, P.mem_leviGroup_lieAlgebra.mpr (P.mem_leviLie.mpr
      ⟨hY, fun H hH => (hYcomm H hH).symm⟩)⟩).eq
  · intro hX
    exact ⟨P.dagger_eq _ hX, fun Y =>
      ((P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp Y.property)).2 _ hX).symm⟩

private theorem mem_zeroLevi_lieAlgebra_iff_leviGroup {X : 𝔸} :
    X ∈ P.zeroLevi.lieAlgebra ↔
      ∃ hX : X ∈ P.leviGroup.lieAlgebra,
        (⟨X, hX⟩ : P.leviGroup.lieAlgebra) ∈ P.leviGroup.lieZeroGroup := by
  rw [P.zeroLevi.mem_lieAlgebra]
  constructor
  · intro h
    have hX : X ∈ P.leviGroup.lieAlgebra := P.leviGroup.mem_lieAlgebra.mpr fun t => by
      obtain ⟨g, hg⟩ := h t
      exact ⟨⟨g, g.property.1⟩, hg⟩
    refine ⟨hX, fun t => ?_⟩
    obtain ⟨g, hg⟩ := h t
    have he : P.leviGroup.exp (t • ⟨X, hX⟩) = ⟨g, g.property.1⟩ := by
      apply P.leviExp_injective_toUnits
      apply Units.ext
      rw [← P.leviGroup_toUnits_apply, P.leviGroup.coe_toUnits_exp]
      exact hg.symm
    rw [he]
    exact g.property.2
  · rintro ⟨hX, hzero⟩ t
    let g := P.leviGroup.exp (t • (⟨X, hX⟩ : P.leviGroup.lieAlgebra))
    have hg : (g : G) ∈ P.zeroLeviSubgroup := ⟨g.property, hzero t⟩
    refine ⟨⟨g, hg⟩, ?_⟩
    exact P.leviGroup.coe_toUnits_exp _

private theorem lieTraceBilinForm_of_split (X H : P.leviGroup.lieAlgebra)
    (hH : (H : 𝔸) ∈ P.splitPart) :
    P.leviGroup.lieTraceBilinForm H X = 2 * traceForm (X : 𝔸) (H : 𝔸) := by
  rw [P.leviGroup.lieTraceBilinForm_apply, P.leviGroup_dagger]
  exact P.involutionTraceForm_of_split (X : 𝔸) hH

private theorem eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup
    {H : P.leviGroup.lieAlgebra} (hH : H ∈ P.leviGroup.lieSplitComponent)
    (hzero : H ∈ P.leviGroup.lieZeroGroup) : H = 0 := by
  have hsplit := P.mem_leviGroup_lieSplitComponent.mp hH
  have hexp : P.leviGroup.exp H = P.leviExp ⟨H, P.splitPart_le_leviLie hsplit⟩ := by
    apply P.leviExp_injective_toUnits
    apply Units.ext
    rw [← P.leviGroup_toUnits_apply, P.leviGroup.coe_toUnits_exp, P.toUnits_leviExp, coe_expUnit]
  have hm := (P.leviGroup.mem_lieZeroGroup_iff_exp H).mp hzero
  rw [hexp] at hm
  apply Subtype.ext
  exact P.eq_zero_of_leviExp_mem_zeroLeviSubgroup hsplit ⟨(P.leviExp _).property, hm⟩

private theorem mem_leviGroup_lieZeroGroup_iff_orthogonal (X : P.leviGroup.lieAlgebra) :
    X ∈ P.leviGroup.lieZeroGroup ↔
      X ∈ P.leviGroup.lieTraceBilinForm.orthogonal P.leviGroup.lieSplitComponent := by
  refine ⟨fun hX => ?_, fun hX => P.leviGroup.orthogonal_lieSplitComponent_le_lieZeroGroup hX⟩
  let H : P.leviGroup.lieAlgebra :=
    ⟨P.splitProj X, P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie (P.splitProj_mem X))⟩
  have hH : H ∈ P.leviGroup.lieSplitComponent :=
    P.mem_leviGroup_lieSplitComponent.mpr (P.splitProj_mem X)
  have hortho :
      X - H ∈ P.leviGroup.lieTraceBilinForm.orthogonal P.leviGroup.lieSplitComponent := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro Z hZ
    rw [P.leviGroup.lieTraceBilinForm_apply, P.leviGroup_dagger, involutionTraceForm_comm]
    exact P.involutionTraceForm_sub_splitProj X (P.mem_leviGroup_lieSplitComponent.mp hZ)
  have hzero := P.leviGroup.lieZeroGroup.sub_mem hX
    (P.leviGroup.orthogonal_lieSplitComponent_le_lieZeroGroup hortho)
  rw [sub_sub_cancel] at hzero
  simpa only [P.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hH hzero, sub_zero] using hortho

/-- In the ambient algebra, membership in the Lie algebra of `M` is membership
in the trace-orthogonal complement of `𝔞` in the Levi centralizer. -/
theorem mem_zeroLevi_lieAlgebra {X : 𝔸} :
    X ∈ P.zeroLevi.lieAlgebra ↔
      ∃ hX : X ∈ R.lieAlgebra, (⟨X, hX⟩ : R.lieAlgebra) ∈ P.zeroLeviLieAlgebra := by
  rw [P.mem_zeroLevi_lieAlgebra_iff_leviGroup]
  constructor
  · rintro ⟨hX, hz⟩
    obtain ⟨hR, hcomm⟩ := P.mem_leviLie.mp (P.mem_leviGroup_lieAlgebra.mp hX)
    refine ⟨hR, (P.mem_zeroLeviLieAlgebra _).mpr fun H hH => ⟨(hcomm H hH).eq, ?_⟩⟩
    let Z : P.leviGroup.lieAlgebra :=
      ⟨H, P.mem_leviGroup_lieAlgebra.mpr (P.splitPart_le_leviLie hH)⟩
    have h := (LinearMap.BilinForm.mem_orthogonal_iff.mp
      ((P.mem_leviGroup_lieZeroGroup_iff_orthogonal _).mp hz)) Z
        (P.mem_leviGroup_lieSplitComponent.mpr hH)
    rw [P.lieTraceBilinForm_of_split _ _ hH] at h
    linarith
  · rintro ⟨hX, hz⟩
    have hc := (P.mem_zeroLeviLieAlgebra _).mp hz
    have hlevi : X ∈ P.leviGroup.lieAlgebra :=
      P.mem_leviGroup_lieAlgebra.mpr (P.mem_leviLie.mpr ⟨hX, fun H hH => (hc H hH).1⟩)
    refine ⟨hlevi, (P.mem_leviGroup_lieZeroGroup_iff_orthogonal _).mpr ?_⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro H hH
    have hs := P.mem_leviGroup_lieSplitComponent.mp hH
    rw [P.lieTraceBilinForm_of_split _ _ hs, (hc _ hs).2, mul_zero]

end ParabolicPair

theorem zeroLeviLieAlgebra : ZeroLeviLieAlgebraStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ _ P _ => P.mem_zeroLevi_lieAlgebra

end Langlands.RealReductive
