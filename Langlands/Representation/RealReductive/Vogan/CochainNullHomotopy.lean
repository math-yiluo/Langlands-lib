import Langlands.Representation.RealReductive.Vogan.CoinductionKernels

/-! # Null homotopies on injective resolutions of pair modules -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.HarishChandraPair

open Langlands.Automorphic
open private isGKModule_restrict from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}

namespace ModuleRep

theorem Intertwines.add {X Y : ModuleRep.{u, v, w} P} {f g : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) (hg : X.Intertwines Y g) : X.Intertwines Y (f + g) :=
  ⟨fun k x => by simp only [LinearMap.add_apply, map_add, hf.1 k x, hg.1 k x],
    fun a x => by simp only [LinearMap.add_apply, map_add, hf.2 a x, hg.2 a x]⟩

theorem Intertwines.sub {X Y : ModuleRep.{u, v, w} P} {f g : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) (hg : X.Intertwines Y g) : X.Intertwines Y (f - g) :=
  ⟨fun k x => by simp only [LinearMap.sub_apply, map_sub, hf.1 k x, hg.1 k x],
    fun a x => by simp only [LinearMap.sub_apply, map_sub, hf.2 a x, hg.2 a x]⟩

private theorem range_stable {X Y : ModuleRep.{u, v, w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) :
    PlaceComponent.IsStable Y.groupAction Y.lieAction (LinearMap.range f) := by
  constructor
  · rintro k _ ⟨x, rfl⟩
    exact ⟨X.groupAction k x, hf.1 k x⟩
  · rintro a _ ⟨x, rfl⟩
    exact ⟨X.lieAction a x, hf.2 a x⟩

/-- The image of an intertwiner, with its restricted pair actions. -/
abbrev rangeModule {X Y : ModuleRep.{u, v, w} P} {f : X.Space →ₗ[ℂ] Y.Space}
    (hf : X.Intertwines Y f) : ModuleRep.{u, v, w} P where
  Space := LinearMap.range f
  groupAction := PlaceComponent.restrictCompact (range_stable hf)
  lieAction := PlaceComponent.restrictLie (range_stable hf)
  isGKModule := isGKModule_restrict P (range_stable hf) Y.isGKModule

/-- A map into an injective pair module that annihilates a kernel factors
through the corresponding intertwiner by a map on its target. -/
theorem IsInjective.extend_from_range {X Y I : ModuleRep.{u, v, w} P} (hI : I.IsInjective)
    {f : X.Space →ₗ[ℂ] Y.Space} {g : X.Space →ₗ[ℂ] I.Space}
    (hf : X.Intertwines Y f) (hg : X.Intertwines I g) (hKer : f.ker ≤ g.ker) :
    ∃ h : Y.Space →ₗ[ℂ] I.Space, Y.Intertwines I h ∧ h.comp f = g := by
  let Z := rangeModule hf
  let r : Z.Space →ₗ[ℂ] I.Space := (f.ker.liftQ g hKer).comp f.quotKerEquivRange.symm.toLinearMap
  have hr (x : X.Space) : r (f.rangeRestrict x) = g x := by
    change (f.ker.liftQ g hKer) (f.quotKerEquivRange.symm ⟨f x, _⟩) = g x
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hrInt : Z.Intertwines I r := by
    constructor
    · intro k z
      obtain ⟨x, hx⟩ := z.property
      have hZ : z = f.rangeRestrict x := Subtype.ext hx.symm
      have hk : Z.groupAction k (f.rangeRestrict x) = f.rangeRestrict (X.groupAction k x) :=
        Subtype.ext (hf.1 k x).symm
      change r (Z.groupAction k z) = I.groupAction k (r z)
      rw [hZ, hk, hr, hr]
      exact hg.1 k x
    · intro a z
      obtain ⟨x, hx⟩ := z.property
      have hZ : z = f.rangeRestrict x := Subtype.ext hx.symm
      have ha : Z.lieAction a (f.rangeRestrict x) = f.rangeRestrict (X.lieAction a x) :=
        Subtype.ext (hf.2 a x).symm
      change r (Z.lieAction a z) = I.lieAction a (r z)
      rw [hZ, ha, hr, hr]
      exact hg.2 a x
  have hSub : Z.Intertwines Y f.range.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  obtain ⟨h, hh, hComp⟩ := hI Z Y f.range.subtype r hSub Subtype.val_injective hrInt
  refine ⟨h, hh, LinearMap.ext fun x => ?_⟩
  exact (LinearMap.congr_fun hComp (f.rangeRestrict x)).trans (hr x)

end ModuleRep

namespace ModuleCochainComplex

/-- The equation of a null homotopy in one degree. -/
def HasNullHomotopyInDegree (I : ModuleCochainComplex.{u, v, w} P)
    (f : ∀ n, (I.term n).Space →ₗ[ℂ] (I.term n).Space) : ℕ → Prop
  | 0 => ∃ a : (I.term 1).Space →ₗ[ℂ] (I.term 0).Space,
      (I.term 1).Intertwines (I.term 0) a ∧ f 0 = a.comp (I.d 0)
  | n + 1 => ∃ (a : (I.term (n + 1)).Space →ₗ[ℂ] (I.term n).Space)
      (b : (I.term (n + 2)).Space →ₗ[ℂ] (I.term (n + 1)).Space),
      (I.term (n + 1)).Intertwines (I.term n) a ∧
      (I.term (n + 2)).Intertwines (I.term (n + 1)) b ∧
      f (n + 1) = (I.d n).comp a + b.comp (I.d (n + 1))

private theorem HasNullHomotopyInDegree.after_d {I : ModuleCochainComplex.{u, v, w} P}
    {f : ∀ n, (I.term n).Space →ₗ[ℂ] (I.term n).Space} {n : ℕ}
    (h : I.HasNullHomotopyInDegree f n) :
    ∃ a : (I.term (n + 1)).Space →ₗ[ℂ] (I.term n).Space,
      (I.term (n + 1)).Intertwines (I.term n) a ∧
      (I.d n).comp (f n) = (I.d n).comp (a.comp (I.d n)) := by
  cases n with
  | zero =>
    obtain ⟨a, ha, heq⟩ := h
    exact ⟨a, ha, by rw [heq]⟩
  | succ n =>
    obtain ⟨a, b, _, hb, heq⟩ := h
    refine ⟨b, hb, ?_⟩
    rw [heq, LinearMap.comp_add, ← LinearMap.comp_assoc, I.d_comp_d, LinearMap.zero_comp, zero_add]

/-- An endomorphism of an injective resolution which kills the augmentation
has a null homotopy equation in every degree. -/
def CochainNullHomotopyStatement : Prop :=
  ∀ (K : Type u) [Group K] [TopologicalSpace K]
    (L : Type v) [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    (I : ModuleCochainComplex.{u, v, w} P) (V : ModuleRep.{u, v, w} P)
    (f : ∀ n, (I.term n).Space →ₗ[ℂ] (I.term n).Space),
    I.IsInjectiveResolution V →
    (∀ n, (I.term n).Intertwines (I.term n) (f n)) →
    (∀ n, (f (n + 1)).comp (I.d n) = (I.d n).comp (f n)) →
    LinearMap.ker (I.d 0) ≤ LinearMap.ker (f 0) →
    ∀ n, I.HasNullHomotopyInDegree f n

theorem cochainNullHomotopy : CochainNullHomotopyStatement.{u, v, w} := by
  intro K _ _ L _ _ P I V f hI hf hComm hZero n
  obtain ⟨hInj, _, _, _, _, hExact⟩ := hI
  induction n with
  | zero =>
    obtain ⟨a, ha, heq⟩ := (hInj 0).extend_from_range (I.d_intertwines 0) (hf 0) hZero
    exact ⟨a, ha, heq.symm⟩
  | succ n ih =>
    obtain ⟨a, ha, haComp⟩ := ih.after_d
    let g := f (n + 1) - (I.d n).comp a
    have hg : (I.term (n + 1)).Intertwines (I.term (n + 1)) g := (hf _).sub ((I.d_intertwines n).comp ha)
    have hKer : LinearMap.ker (I.d (n + 1)) ≤ g.ker := by
      rw [← hExact n]
      rintro _ ⟨x, rfl⟩
      change f (n + 1) (I.d n x) - I.d n (a (I.d n x)) = 0
      apply sub_eq_zero.mpr
      exact LinearMap.congr_fun ((hComm n).trans haComp) x
    obtain ⟨b, hb, hComp⟩ := (hInj (n + 1)).extend_from_range (I.d_intertwines (n + 1)) hg hKer
    refine ⟨a, b, ha, hb, ?_⟩
    rw [hComp]
    change f (n + 1) = (I.d n).comp a + (f (n + 1) - (I.d n).comp a)
    abel

#check CochainNullHomotopyStatement

end ModuleCochainComplex
end Langlands.Archimedean.HarishChandraPair
