import Langlands.Endoscopy.LieTrace.OrdinaryDualStar
import Langlands.Ngo.Endoscopy.KappaWeylProof
import Langlands.Ngo.Endoscopy.KappaBase
import Langlands.Group.RootBaseCoxeter
import Langlands.LinearAlgebra.RootDatumZeroFace

/-! # The pointed action for ordinary Lie endoscopy -/

noncomputable section

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open LocalDuality TransferFactor Langlands.Ngo Langlands.Group.RootBase
open Langlands.LinearAlgebra.RootDatumZeroFace
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 120000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G S H}

local notation "A" => pinningDatum C.pinS
local notation "B" => pinningDatum C.pinH
local notation "PH" => C.pinH.toSplitPinning.rootDatum
local notation "PS" => C.pinS.toSplitPinning.rootDatum

theorem coroot_positive_iff {j : C.pinH.toSplitPinning.rootIndex}
    {i : C.pinS.toSplitPinning.rootIndex}
    (he : C.ell ((PH).coroot j) = (PS).coroot i) :
    (B).base.IsPos j ↔ (A).base.IsPos i := by
  obtain ⟨_, _, _, _, h⟩ := C.dualS
  let := (PH).indexNeg
  let := (PS).indexNeg
  constructor
  · intro hj
    obtain ⟨k, hk, hk'⟩ := h.positive j hj
    have he' : k = i := (PS).coroot.injective (hk'.symm.trans he)
    exact he' ▸ hk
  · intro hi
    by_contra hj
    obtain ⟨k, hk, hk'⟩ := h.positive (-j) ((RootPairing.Base.IsPos.neg_iff_not _ _).mpr hj)
    have he' : k = -i := by
      apply (PS).coroot.injective
      have hj' : (PH).coroot (-j) = -(PH).coroot j := (PH).coroot_eq_neg_iff.mpr rfl
      have hi' : (PS).coroot (-i) = -(PS).coroot i := (PS).coroot_eq_neg_iff.mpr rfl
      change C.ell ((PH).coroot (-j)) = (PS).coroot k at hk'
      rw [← hk', hj', C.ell.map_neg, he, hi']
    exact (RootPairing.Base.IsPos.neg_iff_not C.pinS.toSplitPinning.base i).mp (he' ▸ hk) hi

theorem LiftsStar.coroot {a : (A).datum.Aut} {b : (B).datum.Aut} (h : C.LiftsStar a b)
    {j : (B).I} {i : (A).I} (he : C.ell ((PH).coroot j) = (PS).coroot i) :
    C.ell ((PH).coroot (b.indexEquiv j)) = (PS).coroot (a.indexEquiv i) := by
  apply a.coweightEquiv.injective
  rw [h _]
  have h₁ : b.coweightEquiv ((PH).coroot (b.indexEquiv j)) = (PH).coroot j :=
    by
      have hc := b.coroot_coweightMap_apply _ _ (b.indexEquiv j)
      rw [Equiv.symm_apply_apply] at hc
      exact hc
  have h₂ : a.coweightEquiv ((PS).coroot (a.indexEquiv i)) = (PS).coroot i :=
    by
      have hc := a.coroot_coweightMap_apply _ _ (a.indexEquiv i)
      rw [Equiv.symm_apply_apply] at hc
      exact hc
  rw [h₁, h₂, he]

variable {kpt : PinnedDualTorus C.pinS} {b : (kappaRootDatum (pinningDatum C.pinS) kpt).Base}

theorem IsKappaSubsystem.positive (hk : C.IsKappaSubsystem kpt) {a : (A).datum.Aut}
    {v : basedAutomorphisms (B).datum (B).base} (h : C.LiftsStar a v.val)
    (i : KappaRoot A kpt) : (A).base.flip.IsPos i.val ↔ (A).base.flip.IsPos (a.indexEquiv i.val) := by
  obtain ⟨j, he⟩ := (hk i.val).mp i.property
  rw [isPos_flip_iff, isPos_flip_iff, ← coroot_positive_iff he, ← coroot_positive_iff (h.coroot he)]
  exact (isPos_indexEquiv_iff_of_based (B).base v.val v.property j).symm

/-- The ambient projection and the lifted action together determine a component. -/
theorem component_ext {p q : KappaPi0 A kpt b}
    (hr : kappaOG A kpt b p = kappaOG A kpt b q)
    (ha : extendedAut A (kappaTheta A kpt b p) = extendedAut A (kappaTheta A kpt b q)) :
    p = q := by
  apply Subtype.ext
  apply Subtype.ext
  change p.val.val.right = q.val.val.right at hr
  change p.val.val.left.val * p.val.val.right.val = q.val.val.left.val * q.val.val.right.val at ha
  rw [hr] at ha
  exact SemidirectProduct.ext (Subtype.ext (mul_right_cancel ha)) hr

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- The canonical lift over a given Galois element preserves the chamber of
endoscopic roots and therefore belongs to the component subgroup. -/
theorem HasPinnedDualGroups.exists_component (h : C.HasPinnedDualGroups)
    (hk : C.IsAdjustedPoint kpt) (hb : IsKappaBase A kpt b) (σ : K ≃ₐ[F] K) :
    ∃ p : KappaPi0 A kpt b, kappaOG A kpt b p = pinningStar C.pinS σ ∧
      C.LiftsStar (extendedAut A (kappaTheta A kpt b p)) (pinningStar C.pinH σ).val := by
  obtain ⟨w, hw⟩ := h.exists_lift σ
  let g : ExtendedWeyl A := ⟨w, pinningStar C.pinS σ⟩
  let s : kappaStabilizer A kpt := ⟨g, LiftsStar.fixes hk σ hw⟩
  have hs : s ∈ KappaPi0 A kpt b := by
    apply (mem_kappaPi0_iff A kpt b hb s).mpr
    exact (hk.subsystem h.carriesRoots).positive hw
  exact ⟨⟨s, hs⟩, rfl, hw⟩

variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
  (α : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base)
  (β : Γ →* (pinningDatum C.pinH).datum.Aut)

/-- Joint realizability on the two pinned lattices. -/
def SimultaneousStars : Prop :=
  ∀ g, ∃ σ : K ≃ₐ[F] K, α g = pinningStar C.pinS σ ∧ β g = (pinningStar C.pinH σ).val

/-- A simultaneous quotient of the two star actions carries a pointed datum
whose action on the common lattice realizes the endoscopic star action. -/
theorem HasPinnedDualGroups.exists_pointed (h : C.HasPinnedDualGroups)
    (hσ : SimultaneousStars (C := C) α β) (hk : C.IsAdjustedPoint kpt) :
    ∃ d : PointedDatum A α, d.κ = kpt ∧ ∀ g, C.LiftsStar (d.parameterAction g) (β g) := by
  obtain ⟨b, hb, _⟩ := kappaBase A kpt
  have hp (g : Γ) : ∃ p : KappaPi0 A kpt b, kappaOG A kpt b p = α g ∧
      C.LiftsStar (extendedAut A (kappaTheta A kpt b p)) (β g) := by
    obtain ⟨σ, e, e'⟩ := hσ g
    rw [e, e']
    exact h.exists_component hk hb σ
  choose f hf hg using hp
  let ρ : Γ →* KappaPi0 A kpt b := {
    toFun := f
    map_one' := by
      apply component_ext (C := C)
      · rw [hf, map_one, map_one]
      · rw [map_one, map_one]
        apply (hg 1).unique
        rw [map_one]
        exact fun _ => rfl
    map_mul' := by
      intro x y
      apply component_ext (C := C)
      · rw [hf, map_mul, map_mul, hf, hf]
      · rw [map_mul, map_mul]
        apply (hg (x * y)).unique
        rw [map_mul]
        exact (hg x).mul (hg y) }
  exact ⟨⟨kpt, b, hb, ρ, IsLocallyConstant.of_discrete _, MonoidHom.ext hf⟩, rfl, hg⟩

end Langlands.Endoscopy.LieTrace.OrdinaryContext
