import Langlands.Ngo.LieRegular
import Langlands.GroupScheme.DominantHomFlat
import Langlands.AlgebraicGeometry.RelativeDimensionSublevelOpennessProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestrictionProof

/-! # Fibre dimensions of group schemes and openness of the regular locus -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.SchemeFiberGeometry

namespace Langlands.GroupScheme

variable {S : Scheme.{u}} (H : GroupScheme S) [LocallyOfFiniteType H.X.hom]

set_option backward.isDefEq.respectTransparency false in
/-- A shear over the first factor transports the dimension along the identity
section to the dimension at any point, even over a nonclosed base point. -/
theorem relativeDimensionAt_eq_unit (x : H.X.left) :
    relativeTopologicalKrullDimAt H.X.hom x =
      relativeTopologicalKrullDimAt H.X.hom (η[H.X].left (H.X.hom x)) := by
  let f := (fst H.X H.X).left
  let g := (snd H.X H.X).left
  let e := DominantHomFlat.shearLeft (𝟙 H.X)
  have h : IsPullback g f H.X.hom H.X.hom :=
    (IsPullback.of_hasPullback H.X.hom H.X.hom).flip
  have : LocallyOfFiniteType f := MorphismProperty.of_isPullback h inferInstance
  have : IsIso e.hom.left := (Over.forget S).map_isIso e.hom
  have he : e.hom.left ≫ f = f := congrArg (fun i => i.left)
    (lift_fst (fst H.X H.X) ((fst H.X H.X ≫ 𝟙 H.X) * snd H.X H.X))
  let i := lift (𝟙 H.X) (1 : H.X ⟶ H.X)
  have h₁ := relativeTopologicalKrullDimAt_baseChange h (i.left x)
  have h₂ := relativeTopologicalKrullDimAt_baseChange h (e.hom.left (i.left x))
  have h₃ := relativeTopologicalKrullDimAt_open_source f e.hom.left (i.left x)
  rw [he] at h₃
  have hg : g (e.hom.left (i.left x)) = x := by
    have eq : i ≫ e.hom ≫ snd H.X H.X = 𝟙 _ := by
      simp [e, i, DominantHomFlat.shearLeft_hom_snd, MonObj.comp_mul]
    exact congrArg (fun j => j.left x) eq
  rw [hg] at h₂
  have hu : g (i.left x) = η[H.X].left (H.X.hom x) :=
    congrArg (fun j => j.left x) (lift_snd (𝟙 H.X) (1 : H.X ⟶ H.X))
  rw [hu] at h₁
  exact h₂.symm.trans (h₃.symm.trans h₁)

/-- The full dimension of a group fibre is the local fibre dimension at the unit. -/
theorem fiberDimension_eq_unit (s : S) :
    topologicalKrullDim (H.X.hom.fiber s) =
      relativeTopologicalKrullDimAt H.X.hom (η[H.X].left s) := by
  have hs : H.X.hom (η[H.X].left s) = s := congrArg (fun j => j s) (Over.w η[H.X])
  apply le_antisymm
  · rw [topologicalKrullDim_eq_iSup_at]
    refine iSup_le fun y => ?_
    rw [← relativeTopologicalKrullDimAt_fiberι H.X.hom s y, relativeDimensionAt_eq_unit H,
      show H.X.hom (H.X.hom.fiberι s y) = s from (H.X.hom.fiberHomeo s y).2]
  · rw [relativeTopologicalKrullDimAt_eq_of_eq H.X.hom _ s hs]
    exact topologicalKrullDimAt_le _

/-- Upper semicontinuity of the dimensions of fibres of a group scheme. -/
theorem isOpen_fiberDimension_le (n : ℕ) :
    IsOpen {s : S | topologicalKrullDim (H.X.hom.fiber s) ≤ (n : WithBot ℕ∞)} := by
  simp_rw [fiberDimension_eq_unit H]
  exact (relativeDimensionSublevelOpenness_proof H.X.hom n).preimage η[H.X].left.continuous

/-- Specializing in the base can only increase the dimension of the group fibre. -/
theorem fiberDimension_mono {s t : S} (h : s ⤳ t) :
    topologicalKrullDim (H.X.hom.fiber s) ≤ topologicalKrullDim (H.X.hom.fiber t) := by
  have ht : H.X.hom (η[H.X].left t) = t := congrArg (fun j => j t) (Over.w η[H.X])
  let y := (H.X.hom.fiberHomeo t).symm ⟨η[H.X].left t, ht⟩
  have h₀ : 0 ≤ topologicalKrullDim (H.X.hom.fiber t) := by
    let : Nonempty (TopologicalSpace.IrreducibleCloseds (H.X.hom.fiber t)) :=
      ⟨(irreducibleSetEquivPoints (α := H.X.hom.fiber t)).symm y⟩
    exact Order.krullDim_nonneg
  generalize hd : topologicalKrullDim (H.X.hom.fiber t) = d at h₀ ⊢
  induction d using WithBot.recBotCoe with
  | bot => exact absurd h₀ (not_le.mpr (WithBot.bot_lt_coe (0 : ℕ∞)))
  | coe d =>
    induction d using ENat.recTopCoe with
    | top => exact le_top
    | coe n =>
      exact h.mem_open (isOpen_fiberDimension_le H n) hd.le

end Langlands.GroupScheme

namespace Langlands.Ngo

open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.AlgebraicSpace.OrbitStratumActionRestriction
  (isPullback_conjMap topologicalKrullDim_fiber_of_isPullback)

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))

theorem isOpen_lieRegularSet_of_rank_le
    (h : ∀ x, (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) ≤
      topologicalKrullDim ((stabProj b).left.fiber x)) : IsOpen (lieRegularSet p b) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  let : LocallyOfFiniteType (stabilizerGroup b).X.hom :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  convert isOpen_fiberDimension_le (stabilizerGroup b) (Module.finrank ℤ (characterLattice p.torus))
    using 1
  ext x
  exact ⟨fun hx => Eq.le hx, fun hx => le_antisymm hx (h x)⟩

theorem stabilizerDimension_act [Smooth G.X.hom] (q : (G.X ⊗ Lie.vectorScheme G).left) :
    topologicalKrullDim ((stabProj b).left.fiber (b.hom.left q)) =
      topologicalKrullDim ((stabProj b).left.fiber ((snd G.X (Lie.vectorScheme G)).left q)) := by
  have : LocallyOfFiniteType ((Over.forget _).map (stabProj b)) :=
    inferInstanceAs (LocallyOfFiniteType (stabProj b).left)
  have h₁ := topologicalKrullDim_fiber_of_isPullback
    ((isPullback_conjMap b).map (Over.forget _)) q
  have h₂ := topologicalKrullDim_fiber_of_isPullback
    ((IsPullback.of_hasPullback (stabProj b) (snd G.X (Lie.vectorScheme G))).map (Over.forget _)) q
  exact h₁.symm.trans h₂

theorem invariant_lieRegular_of_isOpen (h : IsOpen (lieRegularSet p b)) :
    b.IsInvariantOpen (lieRegular p b) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  apply SetLike.ext
  intro q
  change b.hom.left q ∈ (lieRegular p b : Set _) ↔
    (snd G.X (Lie.vectorScheme G)).left q ∈ (lieRegular p b : Set _)
  rw [lieRegular_eq_of_isOpen p b h]
  exact iff_of_eq (congrArg (· = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞))
    (stabilizerDimension_act b q))

end Langlands.Ngo
