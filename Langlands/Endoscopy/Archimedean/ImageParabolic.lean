import Langlands.Endoscopy.Archimedean.SplitActions

/-! # The parabolic pair determined by a transported regular element -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra}
  {P : ParabolicPair R} {A : Module.End ℝ P.splitPart}

theorem splitAction_surjective (hA : A ∈ splitActions P θ) : Function.Surjective A := by
  obtain ⟨φ, _, hφ⟩ := hA
  apply LinearMap.surjective_of_injective
  intro X Y h
  have he : P.splitLieMap X = P.splitLieMap Y := by
    apply φ.injective
    change φ (P.splitLieMap X) = φ (P.splitLieMap Y)
    rw [hφ, hφ, h]
  exact Subtype.ext (congrArg (fun z : R.lieAlgebra => (z : 𝔸)) he)

/-- Keep the split part and move its regular element by the given action. -/
def imagePair (P : ParabolicPair R) (A : Module.End ℝ P.splitPart)
    (hA : A ∈ splitActions P θ) : ParabolicPair R where
  splitPart := P.splitPart
  splitPart_le := P.splitPart_le
  dagger_eq := P.dagger_eq
  commute := P.commute
  mem_splitPart := P.mem_splitPart
  regular := A P.regularElement
  regular_mem := (A P.regularElement).property
  regular_spec := by
    have hs := splitAction_surjective hA
    obtain ⟨φ, _, hφ⟩ := hA
    intro Y hY hc H hH
    let y : R.lieAlgebra := ⟨Y, hY⟩
    have hz : ⁅P.splitLieMap P.regularElement, φ.symm y⁆ = 0 := by
      apply φ.injective
      change φ ⁅P.splitLieMap P.regularElement, φ.symm y⁆ = φ 0
      rw [φ.map_lie, hφ, φ.apply_symm_apply, map_zero]
      exact Subtype.ext (sub_eq_zero.mpr hc)
    obtain ⟨X, hX⟩ := hs ⟨H, hH⟩
    have he : ⁅P.splitLieMap X, φ.symm y⁆ = 0 := by
      exact Subtype.ext (sub_eq_zero.mpr (P.regular_spec _ (φ.symm y).property
        (sub_eq_zero.mp (congrArg Subtype.val hz)) X X.property))
    have hm := congrArg φ he
    rw [φ.map_lie, hφ, hX, φ.apply_symm_apply, map_zero] at hm
    exact sub_eq_zero.mp (congrArg Subtype.val hm)

/-- A topological automorphism inducing the specified action on split
exponentials carries the full Levi, nilradical and parabolic subgroup
onto those of the image pair. -/
def ImageParabolicStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra) (P : ParabolicPair R)
    (A : Module.End ℝ P.splitPart) (hA : A ∈ splitActions P θ) (a : G ≃* G),
    Continuous a → Continuous a.symm →
    (∀ Y, a (P.splitPartExp Y) = (P.splitPartExp (A Y) : G)) →
    let Q := imagePair P A hA
    Q.leviSubgroup = P.leviSubgroup ∧
    (∀ g, a g ∈ Q.leviSubgroup ↔ g ∈ P.leviSubgroup) ∧
    (∀ g, a g ∈ Q.nilradicalSubgroup ↔ g ∈ P.nilradicalSubgroup) ∧
    (∀ g, a g ∈ Q.inducingSubgroup ↔ g ∈ P.inducingSubgroup)

end Langlands.Endoscopy.Archimedean.Induction
