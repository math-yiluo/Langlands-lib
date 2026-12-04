import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.GroupScheme.SubgroupIntersection
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Smooth fixed subgroups of finite actions of invertible order -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

private theorem exists_closed_finite_fixed {X : Scheme.{u}} {H : GroupScheme X}
    [IsSeparated H.X.hom] {Index : Type u} (a : Index → (H ⟶ H)) (s : Finset Index) :
    ∃ (C : GroupScheme X) (c : C ⟶ H), IsClosedSubgroup c ∧
      ∀ (T : Over X) (x : T ⟶ H.X),
        (∃ y : T ⟶ C.X, y ≫ c.hom.hom = x) ↔
          ∀ t ∈ s, x ≫ (a t).hom.hom = x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨H, 𝟙 H, IsClosedSubgroup.of_iso (Iso.refl H), fun T x => ⟨?_, ?_⟩⟩
    · simp
    · exact fun _ => ⟨x, by simp⟩
  | insert t s _ ih =>
    obtain ⟨C, c, hc, hC⟩ := ih
    obtain ⟨D, d, hD, hd⟩ := endomorphismFixedSubgroup_isClosedRepresentable (a t)
    refine ⟨subgroupIntersection c d, subgroupIntersectionHom c d,
      isClosedSubgroup_subgroupIntersectionHom hc hd, fun T x => ?_⟩
    rw [← SubgroupFunctor.mem_range, range_subgroupIntersectionHom]
    change (x ∈ (SubgroupFunctor.range c).carrier T ∧ x ∈ (SubgroupFunctor.range d).carrier T) ↔ _
    rw [SubgroupFunctor.mem_range, hC, hD.2, mem_endomorphismFixedSubgroup]
    constructor
    · rintro ⟨hs, ht⟩ j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ht
      · exact hs j hj
    · exact fun h => ⟨fun j hj => h j (Finset.mem_insert_of_mem hj), h t (Finset.mem_insert_self _ _)⟩

/-- In a separated group scheme, fixed points of a finite group of
automorphisms are represented by a closed subgroup. -/
theorem exists_isFixedPointRepresentation {X : Scheme.{u}} {H : GroupScheme X}
    [IsSeparated H.X.hom] {Θ : Type u} [Group Θ] [Finite Θ] (θ : Θ →* Aut H) :
    ∃ (C : GroupScheme X) (c : C ⟶ H), IsFixedPointRepresentation θ c ∧ IsClosedSubgroup c := by
  let : Fintype Θ := Fintype.ofFinite Θ
  obtain ⟨C, c, hc, hC⟩ := exists_closed_finite_fixed (fun t : Θ => (θ t).asIso.hom) (Finset.univ : Finset Θ)
  let : IsClosedImmersion c.hom.hom.left := hc
  refine ⟨C, c, ⟨Over.mono_of_mono_left _, fun T x => ?_⟩, hc⟩
  simpa only [Finset.mem_univ, true_implies] using hC T x

/-- Any representative of the simultaneous fixed points of a finite group
in a separated group scheme is a closed subgroup. -/
theorem IsFixedPointRepresentation.isClosedSubgroup
    {X : Scheme.{u}} {H C : GroupScheme X} [IsSeparated H.X.hom]
    {Θ : Type u} [Group Θ] [Finite Θ] {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) : IsClosedSubgroup c := by
  obtain ⟨D, d, hd, hcl⟩ := exists_isFixedPointRepresentation θ
  have hr : SubgroupFunctor.range c = SubgroupFunctor.range d := by
    apply SubgroupFunctor.ext
    intro T
    apply Subgroup.ext
    intro x
    rw [SubgroupFunctor.mem_range, SubgroupFunctor.mem_range, hc.2, hd.2]
  let r : (SubgroupFunctor.range d).IsRepresentedBy c := ⟨hc.1, hr⟩
  let s : (SubgroupFunctor.range d).IsRepresentedBy d := ⟨hd.1, rfl⟩
  rw [← r.isoOfIsRepresentedBy_hom_comp s]
  exact hcl.iso_comp (r.isoOfIsRepresentedBy s)

/-- A split subtorus fixed by the action factors as a closed split subtorus
through the connected reductive open subgroup of the fixed representative. -/
theorem IsFixedPointRepresentation.exists_splitSubtorus_factor_open
    {k : Type u} [Field k] {H C G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {Θ : Type u} [Group Θ] [Finite Θ] {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) {j : G ⟶ C}
    (hj : IsOpenImmersion j.hom.hom.left) (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {s : S.toGrp ⟶ H}
    (hs : IsSplitSubtorus s) (hfixed : ∀ t : Θ, s ≫ (θ t).asIso.hom = s) :
    ∃ a : S.toGrp ⟶ G, IsSplitSubtorus a ∧ a ≫ j ≫ c = s := by
  let : IsClosedImmersion c.hom.hom.left := hc.isClosedSubgroup
  let : LocallyOfFiniteType C.X.hom := by rw [← Over.w c.hom.hom]; infer_instance
  let : IsAffineHom C.X.hom := by rw [← Over.w c.hom.hom]; infer_instance
  let : IsOpenImmersion j.hom.hom.left := hj
  let : Mono j.hom.hom := Over.mono_of_mono_left _
  let : Smooth G.X.hom := hG.smooth
  let : ConnectedSpace G.X.left := hG.connectedSpace
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsClosedImmersion j.hom.hom.left := HomImage.isClosedSubgroup_of_mono j
  have hle : SubgroupFunctor.range s ≤ SubgroupFunctor.range c := by
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    apply SubgroupFunctor.mem_range.mpr
    apply (hc.2 T _).mpr
    intro t
    simpa only [Grp.comp_hom_hom, Category.assoc] using
      congrArg (fun q : S.toGrp ⟶ H => y ≫ q.hom.hom) (hfixed t)
  let r : (SubgroupFunctor.range c).IsRepresentedBy c := ⟨hc.1, rfl⟩
  let sC := r.factorHom s hle
  have hsC := r.factorHom_comp s hle
  let : ConnectedSpace S.toGrp.X.left := hs.1.connectedSpace
  have hsub : Set.range sC.hom.hom.left ⊆ Set.range j.hom.hom.left := by
    rw [IdentityComponent.range_eq_identitySet C j]
    exact IdentityComponent.range_subset_identitySet C sC.hom.hom η[S.toGrp.X]
      (IsMonHom.one_hom _)
  let a := IdentityComponent.liftHom j sC hsub
  have ha := IdentityComponent.liftHom_fac j sC hsub
  have hcomp : a ≫ j ≫ c = s := by rw [← Category.assoc, ha, hsC]
  refine ⟨a, ⟨hs.1, IsClosedSubgroup.of_comp ?_ (hcomp.symm ▸ hs.2)⟩, hcomp⟩
  exact (show IsClosedSubgroup j from ‹IsClosedImmersion j.hom.hom.left›).comp hc.isClosedSubgroup

/-- A finite group action on a smooth affine group scheme over a Noetherian
ring has a closed smooth fixed subgroup when its order is invertible. -/
def FiniteFixedSubgroupSmoothStatement : Prop :=
  ∀ (R : CommRingCat.{u}) [IsNoetherianRing R] (H : GroupScheme (Spec R))
    [IsAffineHom H.X.hom] [Smooth H.X.hom] (Θ : Type u) [Group Θ] [Finite Θ],
    IsUnit (Nat.card Θ : R) → ∀ θ : Θ →* Aut H,
      ∃ (C : GroupScheme (Spec R)) (c : C ⟶ H),
        IsFixedPointRepresentation θ c ∧ IsClosedSubgroup c ∧ Smooth C.X.hom

/-- Apply square-zero averaging to the closed simultaneous fixed subgroup. -/
theorem finiteFixedSubgroupSmooth : FiniteFixedSubgroupSmoothStatement.{u} := by
  intro R _ H _ _ Θ _ _ hn θ
  let : Fintype Θ := Fintype.ofFinite Θ
  have hn' : IsUnit (Fintype.card Θ : R) := by simpa only [Nat.card_eq_fintype_card] using hn
  obtain ⟨C, c, hc, hcl⟩ := exists_isFixedPointRepresentation θ
  exact ⟨C, c, hc, hcl, smooth_of_isFixedPointRepresentation θ hn' c hc hcl⟩

end Langlands.Geometry.Building
