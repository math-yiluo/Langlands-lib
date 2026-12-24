import Langlands.Representation.RealReductive.VoganCompactCrossing
import Langlands.Representation.RealReductive.JacquetModuleSplitCartan

/-! # Positive split degrees and the complexified real nilradical -/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R)

theorem mem_complexNilradical_of_positive {x : R.complexLieAlgebra} {c : ℝ}
    (hc : 0 < c) (hx : ⁅P.regularComplex,x⁆ = (c : ℂ) • x) : x ∈ P.complexNilradical :=
  P.mem_complexNilradical_of_lie_eq_smul hx hc

/-- Test containment of the complex nilradical on positive eigenvectors. -/
theorem complexNilradical_le_of_positive {U : Submodule ℂ R.complexLieAlgebra}
    (h : ∀ (c : ℝ), 0 < c → ∀ x, ⁅P.regularComplex,x⁆ = (c : ℂ) • x → x ∈ U) :
    P.complexNilradical.toSubmodule ≤ U := by
  rw [P.complexNilradical_toSubmodule,Submodule.baseChange_eq_span,Submodule.span_le]
  rintro _ ⟨x,hx,rfl⟩
  change (1 : ℂ) ⊗ₜ[ℝ] x ∈ U
  refine Submodule.iSup_induction (motive := fun y => (1 : ℂ) ⊗ₜ[ℝ] y ∈ U) _
    (P.mem_iwasawa_of_mem_nilradical (y := x) hx) ?_ ?_ ?_
  · intro c y hy
    exact h c.val c.property _ (P.regularComplex_lie_tmul 1 hy)
  · rw [TensorProduct.tmul_zero]; exact U.zero_mem
  · intro y z hy hz
    rw [TensorProduct.tmul_add]; exact U.add_mem hy hz

theorem map_complexNilradical_le {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {D : RealReductiveGroup A H} (B : ParabolicPair D)
    (j : D.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra) (he : j B.regularComplex = P.regularComplex) :
    B.complexNilradical.toSubmodule.map j.toLinearMap ≤ P.complexNilradical.toSubmodule := by
  rw [Submodule.map_le_iff_le_comap]
  apply B.complexNilradical_le_of_positive
  intro c hc x hx
  change j x ∈ P.complexNilradical
  apply P.mem_complexNilradical_of_positive hc
  rw [← he,← LieHom.map_lie,hx,map_smul]

end ParabolicPair

namespace VoganCharacterData
variable (γ : VoganCharacterData R) (P : ParabolicPair R)
  (hp : P.splitPart = γ.cartan.ambientSplitLie)
local notation "C" => γ.cartan
local notation "W" => Module.Dual ℂ γ.cartan.complexLie
local notation "p" => γ.splitDegree P hp

/-- Cartan roots positive on the regular element of the real parabolic. -/
def splitPositive : Set W := {α | (C).IsRoot α ∧ 0 < (p) α}

theorem split_lie {α : W} (ha : (C).IsRoot α) {x : R.complexLieAlgebra}
    (hx : x ∈ (C).rootSpace α) : ⁅P.regularComplex,x⁆ = ((p) α : ℂ) • x := by
  have he : α ((C).ofReal (P.splitToCartan hp P.regularElement)) = ((p) α : ℂ) :=
    ParabolicPair.cartanRoot_splitToCartan hp (C).thetaStable (((C).isRoot_iff α).mp ha) P.regularElement
  rw [← he]
  exact hx ((C).ofReal (P.splitToCartan hp P.regularElement))

theorem complexNilradical_eq : P.complexNilradical.toSubmodule =
    (C).rootSum (γ.splitPositive P hp) := by
  refine le_antisymm (P.complexNilradical_le_of_positive ?_) ?_
  · intro c hc x hx
    let D := LieAlgebra.ad ℂ R.complexLieAlgebra P.regularComplex
    have hD (α : W) : (C).rootSpace α ≤ D.eigenspace ((p) α : ℂ) := by
      by_cases he : (C).rootSpace α = ⊥
      · rw [he]; exact bot_le
      intro y hy
      apply Module.End.mem_eigenspace_iff.mpr
      by_cases h0 : α = 0
      · subst α
        rw [map_zero,Complex.ofReal_zero,zero_smul]
        exact (hy ((C).ofReal (P.splitToCartan hp P.regularElement))).trans (zero_smul ℂ y)
      exact γ.split_lie P hp ⟨h0,he⟩ hy
    have hm := mem_biSup_of_mem_eigenspace D (C).rootSpace (fun α => ((p) α : ℂ)) hD
      (C).iSup_rootSpace_eq_top.ge (Module.End.mem_eigenspace_iff.mpr (show D x = (c : ℂ) • x from hx))
    suffices (⨆ α : W, ⨆ _ : ((p) α : ℂ) = (c : ℂ), (C).rootSpace α) ≤ (C).rootSum (γ.splitPositive P hp) from this hm
    refine iSup_le fun α => iSup_le fun h => ?_
    by_cases he : (C).rootSpace α = ⊥
    · rw [he]; exact bot_le
    apply (C).rootSpace_le_sum
    have hpos : 0 < (p) α := (Complex.ofReal_injective h).symm ▸ hc
    exact ⟨⟨fun h0 => by rw [h0,map_zero] at hpos; exact lt_irrefl _ hpos,he⟩,hpos⟩
  · exact (C).rootSum_le fun _ ha _ hx => P.mem_complexNilradical_of_positive ha.2 (γ.split_lie P hp ha.1 hx)

/-- Inside a subgroup whose complex Lie algebra is a sum of Cartan weight
spaces, intersect the positive split roots with that set of weights. -/
theorem map_complexNilradical_eq {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {D : RealReductiveGroup A H} (B : ParabolicPair D)
    (j : D.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra) (hi : Function.Injective j)
    (he : j B.regularComplex = P.regularComplex) {T : Set W}
    (hr : LinearMap.range j.toLinearMap = (C).rootSum T) :
    B.complexNilradical.toSubmodule.map j.toLinearMap = (C).rootSum (γ.splitPositive P hp ∩ T) := by
  apply le_antisymm
  · rw [(C).rootSum_inter,← γ.complexNilradical_eq P hp,← hr]
    exact le_inf (P.map_complexNilradical_le B j he) (by rintro _ ⟨x,_,rfl⟩; exact ⟨x,rfl⟩)
  apply (C).rootSum_le
  intro α ha x hx
  obtain ⟨y,hy⟩ := hr.ge ((C).rootSpace_le_sum ha.2 hx)
  refine ⟨y,B.mem_complexNilradical_of_positive ha.1.2 (hi ?_),hy⟩
  change j y = x at hy
  rw [LieHom.map_lie,he,map_smul,hy]
  exact γ.split_lie P hp ha.1.1 hx

end VoganCharacterData
end Langlands.RealReductive
