import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Descending weighted transfer along the sum of transfers on the Levi -/

noncomputable section
open Classical Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

variable {A B : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {ι : Type x} (E : ι → WeightedTransfer A W) (U : ∀ i, Submodule ℂ (Dist (E i).target))

/-- The different inductions from a common relevant Levi datum in MW I.5.7(4)–(5).
Two placements can have the same target and different induction maps. -/
structure RelevantInductions where
  source : Tests.{u,v}
  space : Submodule ℂ (Dist source)
  automorphisms : Subgroup (space ≃ₗ[ℂ] space)
  placements : Type y
  target : placements → ι
  induce : ∀ j, space →ₗ[ℂ] U (target j)

/-- Generators used in the vanishing lemma of MW II.1.15. `N i` collects
irrelevant inductions. For relevant inductions use differences under the
action and differences between placements of an invariant distribution. -/
def weightedRelations (N : ∀ i, Submodule ℂ (U i)) {κ : Type z}
    (R : κ → RelevantInductions.{u,v,w,x,y} E U) : Set (∀ i, U i) :=
  {d | (∃ i, ∃ δ ∈ N i, d = Pi.single i δ) ∨
    (∃ r j, ∃ x ∈ (R r).automorphisms, ∃ δ,
      d = Pi.single ((R r).target j) ((R r).induce j (x δ - δ))) ∨
    (∃ r j k δ, (∀ x ∈ (R r).automorphisms, x δ = δ) ∧
      d = Pi.single ((R r).target j) ((R r).induce j δ) -
        Pi.single ((R r).target k) ((R r).induce k δ))}

variable [Fintype ι]

/-- Sum of the weighted functionals on a family of stable inputs. -/
def weightedFamilySum (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B) :
    (∀ i, U i) →ₗ[ℂ] Dist B :=
  ∑ i, (I i).comp ((U i).subtype.comp (LinearMap.proj i))

/-- The sum of ordinary distribution transfers in the same coordinates. -/
def leviTransferSum : (∀ i, U i) →ₗ[ℂ] Dist A :=
  weightedFamilySum E U (fun i => (E i).transfer.dualMap)

/-- Linear representative for MW II.1.15. Only its restriction to the image
of `leviTransferSum` is used. `I i` is the integral at the individual datum. -/
def endoscopicIntegral (I : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B) : Dist A →ₗ[ℂ] Dist B :=
  let T := leviTransferSum E U
  let s := (T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict).choose
  ((weightedFamilySum E U I).comp s).exists_extend.choose

end Langlands.Stabilization.Local.Weighted
