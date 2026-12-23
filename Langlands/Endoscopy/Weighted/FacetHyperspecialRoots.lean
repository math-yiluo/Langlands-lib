import Langlands.Endoscopy.Weighted.FacetHyperspecialDescent
import Langlands.Endoscopy.Weighted.PinnedRoots

/-! # Negative simple root vectors from linked pairs -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.PinnedOrbit

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 120000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}

local notation "L" => Additive (lieKernel G k)

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme _ 1

/-- Root spaces of a split pinning are lines. -/
theorem finrank_rootSpace (a : p.rootIndex) :
    Module.finrank k (weightSpace p.inclusion (p.rootDatum.root a)) = 1 := by
  have ha : p.rootDatum.root a ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self a
  obtain ⟨e⟩ := splitRootLieLine k G p.isConnectedReductive p.torus p.isSplitTorus p.inclusion
    p.isMaximalTorus (p.rootDatum.root a) ha
  simpa only [Module.finrank_self] using e.finrank_eq.symm

/-- The negative of a simple root is a root. -/
theorem neg_root_eq (a : p.base.support) :
    -p.rootDatum.root a = p.rootDatum.root (p.rootDatum.reflectionPerm a a) := by
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]

/-- The simple coroot tangent is nonzero when two is invertible. -/
theorem corootH_ne_zero' (h2 : (2 : k) ≠ 0) (a : p.base.support) : corootH p a ≠ 0 := by
  intro he
  have hb := coroot_bracket a (p.pinning.rootVector_mem a)
  rw [he, zero_lie] at hb
  apply p.pinning.rootVector_ne_zero a
  rw [← inv_smul_smul₀ h2 (p.pinning.rootVector a), ← hb, smul_zero]

/-- A vector of a line is a multiple of any nonzero vector of it. -/
private theorem exists_smul_of_line {V : Submodule k L} (hV : Module.finrank k V = 1)
    {v w : L} (hv : v ∈ V) (hv0 : v ≠ 0) (hw : w ∈ V) : ∃ s : k, w = s • v := by
  have hv0' : (⟨v, hv⟩ : V) ≠ 0 := fun h => hv0 (congrArg Subtype.val h)
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : V) hv0').mp hV ⟨w, hw⟩
  exact ⟨s, (congrArg Subtype.val hs).symm⟩

/-- Comparison of an arbitrary linked pair for a simple root with the Kostant
root maps: the positive tangent is a multiple `s` of the pinned root vector,
and the negative Kostant tangent is the same multiple of the negative tangent. -/
theorem linked_scale [LocallyOfFiniteType G.X.hom] (h2 : (2 : k) ≠ 0) (r : KostantRootMaps p (fun _ => 1))
    (a : p.base.support) {xp xm : Ga k ⟶ G}
    (hp : VectorGroup.IsTorusEquivariant p.inclusion xp (p.rootDatum.root a))
    (hm : VectorGroup.IsTorusEquivariant p.inclusion xm (-p.rootDatum.root a))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot a) xp xm Z) :
    ∃ s : k, targetMapLinear xp k (gaEpsilon k) = s • p.pinning.rootVector a ∧
      targetMapLinear (r.neg a) k (gaEpsilon k) = s • targetMapLinear xm k (gaEpsilon k) := by
  set e := p.pinning.rootVector a
  set Xp := targetMapLinear xp k (gaEpsilon k)
  set Xm := targetMapLinear xm k (gaEpsilon k)
  set f := targetMapLinear (r.neg a) k (gaEpsilon k)
  have hpos : targetMapLinear (r.pos a) k (gaEpsilon k) = e := by
    have := r.tangent a
    simpa using this
  have hh : ⁅Xp, Xm⁆ = corootH p a := LinkedRoots.bracket_eq hrel
  have hh' : ⁅e, f⁆ = corootH p a := by
    rw [← hpos]
    exact LinkedRoots.bracket_eq (r.relation a)
  have hne := corootH_ne_zero' h2 a
  -- the positive tangent is a multiple of the root vector
  obtain ⟨s, hs⟩ := exists_smul_of_line (finrank_rootSpace (p := p) a)
    (p.pinning.rootVector_mem a) (p.pinning.rootVector_ne_zero a) (LinkedRoots.tangent_mem hp)
  -- the negative tangents lie on one line
  have hline := finrank_rootSpace (p := p) (p.rootDatum.reflectionPerm a a)
  rw [← neg_root_eq] at hline
  have hXm0 : Xm ≠ 0 := by
    intro h0
    rw [h0, lie_zero] at hh
    exact hne hh.symm
  obtain ⟨t, ht⟩ := exists_smul_of_line hline (LinkedRoots.tangent_mem hm) hXm0
    (LinkedRoots.tangent_mem (r.neg_weight a))
  refine ⟨s, hs, ?_⟩
  rw [show f = t • Xm from ht]
  congr 1
  -- compare the two brackets
  have h1 : s • ⁅e, Xm⁆ = corootH p a := by
    rw [← smul_lie, ← hs, hh]
  have h2' : t • ⁅e, Xm⁆ = corootH p a := by
    rw [← lie_smul, ← ht, hh']
  have hb0 : ⁅e, Xm⁆ ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at h1
    exact hne h1.symm
  have : (t - s) • ⁅e, Xm⁆ = 0 := by rw [sub_smul, h1, h2', sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hb0)

end Langlands.Endoscopy.Weighted.PinnedOrbit
