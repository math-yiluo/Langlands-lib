import Langlands.Endoscopy.SimultaneousTransfer.LieChart

noncomputable section
open Filter
namespace Langlands.Endoscopy.SimultaneousTransfer
open Weighted.OrbitalGerm

universe u w
variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Data for a single degree of the Lie algebra filtration. The inner actions
are those of the relative Weyl groups. The outer action can permute the Levis. -/
structure LieInduction where
  ambient : Tests.{u,u}
  layer : Submodule ℂ ambient.Q
  I : Type w
  [finite : Fintype I]
  B : I → Tests.{u,u}
  weyl : ∀ i, GermAction.{u,u,w} (B i)
  realization : ∀ i, GermAction.Realization.{u,u,w,u,u} (weyl i) F
  terms : layer →ₗ[ℂ] (∀ i, (B i).Q)
  hat : Module.End ℂ layer
  commute : ∀ f i, terms (hat f) i = (weyl i).hat (terms f i)
  regular : ∀ i, ∀ b ∈ (weyl i).regularFixed, ∃ f : layer,
    terms f i = b ∧ ∀ j, j ≠ i → terms f j = 0
  H : Type w
  [group : Group H]
  [card : Fintype H]
  action : Representation ℂ H layer
  outer : Representation ℂ H (∀ i, (B i).Q)
  equivariant : ∀ h f, terms (action h f) = outer h (terms f)
  preserves : ∀ h x, (∀ i, (weyl i).germ (x i) = 0) → ∀ i, (weyl i).germ (outer h x i) = 0

attribute [instance] LieInduction.finite LieInduction.group LieInduction.card

namespace LieInduction
variable {F} (L : LieInduction.{u,w} F)

/-- Take all the leading constant terms and pass to their germs at zero. -/
def leading : L.layer →ₗ[ℂ] (∀ i, LocalTests (L.B i) (L.weyl i).near) :=
  LinearMap.pi fun i => (L.weyl i).germ.comp ((LinearMap.proj i).comp L.terms)

theorem liftRegular (x : ∀ i, (L.B i).Q) (hx : ∀ i, x i ∈ (L.weyl i).regularFixed) :
    ∃ f : L.layer, L.terms f = x := by
  classical
  choose f hf using fun i => L.regular i (x i) (hx i)
  refine ⟨∑ i, f i, ?_⟩
  funext i
  rw [map_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · exact (hf i).1
  · exact fun j _ hji => (hf j).2 i hji.symm
  · simp

theorem lift (x : ∀ i, (L.B i).Q) (hx : ∀ i, x i ∈ (L.weyl i).action.invariants) :
    ∃ f : L.layer, ∀ i, L.leading f i = (L.weyl i).germ (x i) := by
  choose b hb using fun i => (L.realization i).expansion.fixed (x i) (hx i)
  obtain ⟨f, hf⟩ := L.liftRegular b fun i => (hb i).1
  refine ⟨L.hat f, fun i => ?_⟩
  change (L.weyl i).germ (L.terms (L.hat f) i) = _
  rw [L.commute, hf, (hb i).2]

/-- Equivariant germ lifting without assuming a simultaneous lift on the
whole graded piece, or a Fourier operator on the germ quotient. -/
theorem invariant (x : ∀ i, (L.B i).Q) (hx : ∀ i, x i ∈ (L.weyl i).action.invariants)
    (ho : x ∈ L.outer.invariants) :
    ∃ f ∈ L.action.invariants, ∀ i, L.leading f i = (L.weyl i).germ (x i) := by
  obtain ⟨f, hf⟩ := L.lift x hx
  have hz : ∀ i, (L.weyl i).germ ((L.terms f - x) i) = 0 := by
    intro i
    rw [Pi.sub_apply, map_sub]
    exact sub_eq_zero.mpr (hf i)
  have eq (h : L.H) (i : L.I) : L.leading (L.action h f) i = (L.weyl i).germ (L.outer h x i) := by
    have e := L.preserves h _ hz i
    rw [map_sub, ← L.equivariant, Pi.sub_apply, map_sub] at e
    exact sub_eq_zero.mp e
  let : Invertible (Fintype.card L.H : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have avg₁ : L.action.averageMap f = ⅟(Fintype.card L.H : ℂ) • ∑ h, L.action h f := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  have avg₂ : L.outer.averageMap x = ⅟(Fintype.card L.H : ℂ) • ∑ h, L.outer h x := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  refine ⟨L.action.averageMap f, L.action.averageMap_invariant f, fun i => ?_⟩
  calc
    _ = (L.weyl i).germ (L.outer.averageMap x i) := by
      simp only [avg₁, avg₂, map_smul, map_sum, Pi.smul_apply, Finset.sum_apply, eq]
    _ = _ := by rw [L.outer.averageMap_id x ho]

end LieInduction
end Langlands.Endoscopy.SimultaneousTransfer
