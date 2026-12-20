import Langlands.Endoscopy.Weighted.RootFamilySelection
import Langlands.Endoscopy.Weighted.DiagramActionsProof
import Langlands.Endoscopy.Weighted.EllipticLiftCentersProof
import Langlands.Endoscopy.Weighted.LeviCenterProductProof
import Langlands.Endoscopy.Weighted.PlacedFixedCenterProof
import Langlands.Endoscopy.Weighted.TorusLeviChartProof

/-! # The selected diagram in the initial Levi coordinates: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u

/-- For a subgroup cut out by characters, an integral character is trivial on
its identity component exactly when it vanishes on its real directions. -/
theorem forall_dualNeutral_iff {D : BasedDatum.{0,0,0}} {T : Subgroup (DualTorus D)}
    (hT : IsTorusKernel D T) (y : D.Y) :
    (∀ t ∈ dualNeutral D T, t (.ofAdd y) = 1) ↔ ∀ w ∈ torusDirections D T, w y = 0 := by
  constructor
  · intro h w hw
    rw [← torusDirections_dualNeutral (realDualTorus D D) hT] at hw
    exact hw y h
  · intro h t ht
    rw [((realDualTorus D D).2.2.2 T hT).1] at ht
    exact ht (.ofAdd y) h

/-- The pinned fixed centre is cut out by characters. -/
theorem isTorusKernel_pinnedFixedCentre {Δ : Type*} [Group Δ] (M : BasedDatum.{0,0,0})
    (s : Δ →* basedAutomorphisms M.datum M.base) :
    IsTorusKernel M (LocalDuality.pinnedFixedCentre M s) :=
  ⟨_, pinnedFixedCentre_eq_latticeAnnihilator M s⟩

/-- A condition holds on the image of a submodule when it holds on the images of
its elements. -/
theorem forall_mem_map_iff {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) (p : Submodule R M) (Q : N → Prop) :
    (∀ z ∈ p.map f, Q z) ↔ ∀ z ∈ p, Q (f z) :=
  ⟨fun h z hz => h _ ⟨z, hz, rfl⟩, by rintro h _ ⟨z, hz, rfl⟩; exact h z hz⟩

namespace EllipticRootFamily

variable {D K B A Z : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : EllipticRootBase D K B Γ E} {F : EllipticRootFamily S}

/-- In the coordinates of `Mε`, the base space maps onto the real directions of
the pinned fixed centre of `Mε`. -/
theorem map_aR_r [Finite Γ] (x : F.diagram.Common) :
    S.aR.map S.r =
      torusDirections S.Mε.datum (LocalDuality.pinnedFixedCentre S.Mε.datum S.Mε.action) := by
  have hmap : S.aR.map S.h.toLinearMap = torusDirections D S.Mε.fixed :=
    Submodule.map_comap_eq_of_surjective S.h.surjective _
  exact ((torusLeviChart D Γ E S.Mε (F.left x).G (F.left x).chart).2.2 S.h.toLinearMap S.r
    S.aR hmap fun z hz => S.coordinates z hz).1

namespace Covers

variable {x : F.diagram.Common} (P : F.Covers x A Z)

theorem maps_π_apply (y : D.Y) : P.maps.π y = S.Mε.placement.characters y := by
  change (F.left x).chart.u (P.T.π y) = _
  rw [P.quotient]
  exact (F.left x).chart.common y

theorem maps_quotient : P.maps.π = S.Mε.placement.characters :=
  AddMonoidHom.ext P.maps_π_apply

theorem maps_e₁_coroot (i : A.I) : P.maps.e₁ (A.datum.coroot i) =
    (F.left x).chart.u ((F.left x).G.datum.datum.coroot (P.C.firstIndex i)) := by
  change (F.left x).chart.u (P.T.e₁ _) = _
  rw [P.coroot₁]

theorem e₂_coroot (i : Z.I) : P.T.e₂ (Z.datum.coroot i) =
    P.v ((F.right x).datum.datum.coroot (P.C.secondIndex i)) := by
  rw [← P.coroot₂]
  exact (P.C.h.apply_symm_apply _).symm

theorem cover₁ : (F.left x).chart.u '' Set.range (F.left x).G.datum.datum.coroot =
    P.maps.e₁ '' Set.range A.datum.coroot := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := P.C.firstIndex.surjective k
    exact ⟨_, ⟨i, rfl⟩, P.maps_e₁_coroot i⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨P.C.firstIndex i, rfl⟩, (P.maps_e₁_coroot i).symm⟩

theorem cover₂ : P.v '' Set.range (F.right x).datum.datum.coroot =
    P.maps.e₂ '' Set.range Z.datum.coroot := by
  ext y
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := P.C.secondIndex.surjective k
    exact ⟨_, ⟨i, rfl⟩, P.e₂_coroot i⟩
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨_, ⟨P.C.secondIndex i, rfl⟩, (P.e₂_coroot i).symm⟩

variable (hB : P.BaseLevis) (g : F.Geometry) (N : NonstandardCentralizers (F.geometry g))
  (hr : N.r = S.r)

include hB hr in
theorem firstLevi_eq [Finite Γ] : P.maps.firstLevi (F.diagram.aR.map N.r) =
    {i | P.maps.e₁ (A.datum.coroot i) ∈ Set.range S.Mε.datum.datum.coroot} := by
  have hR : F.diagram.aR.map N.r = torusDirections S.Mε.datum
      (LocalDuality.pinnedFixedCentre S.Mε.datum S.Mε.action) := by
    rw [hr]
    exact map_aR_r x
  ext i
  change (∀ ρ ∈ F.diagram.aR.map N.r, ρ (P.maps.e₁ (A.datum.coroot i)) = 0) ↔
    P.maps.e₁ (A.datum.coroot i) ∈ Set.range S.Mε.datum.datum.coroot
  rw [hR, hB.first]
  refine (forall_dualNeutral_iff (isTorusKernel_pinnedFixedCentre _ _) _).symm.trans ?_
  exact ⟨fun hi => ⟨⟨_, ⟨_, rfl⟩, (P.maps_e₁_coroot i).symm⟩, hi⟩, fun hi => hi.2⟩

include hr in
theorem secondLevi_iff (y : B.Y) :
    (∀ ρ ∈ F.diagram.aR.map N.r, ρ (P.maps.π (P.maps.f y)) = 0) ↔
      ∀ t ∈ dualNeutral B (F.bar x.val.2).Y.fixedM, t (.ofAdd y) = 1 := by
  have hT : IsTorusKernel B (F.bar x.val.2).Y.fixedM :=
    (leviCenterProduct B _ _ (g.ad x.val.2).original).1
  have key : ∀ z ∈ S.aR, N.r z (P.maps.π (P.maps.f y)) = S.h z (S.i (S.j y)) := by
    intro z hz
    rw [hr]
    have hc := DFunLike.congr_fun (S.coordinates z hz) (S.i (S.j y))
    rw [AddMonoidHom.comp_apply] at hc
    change S.r z (P.maps.π (P.T.f y)) = _
    rw [P.maps_π_apply, P.projection, AddMonoidHom.comp_apply, hc]
  have hdir : torusDirections B (F.bar x.val.2).Y.fixedM =
      ((S.aR.map S.h.toLinearMap).map (restrictDirections (D := D) (B := K) S.i)).map
        (restrictDirections (D := K) (B := B) S.j) := by
    rw [g.base, S.restrictR, (F.bar x.val.2).restrictR]
  rw [forall_dualNeutral_iff hT, hdir]
  constructor
  · rintro h _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
    change S.h z (S.i (S.j y)) = 0
    rw [← key z hz]
    exact h _ ⟨z, hz, rfl⟩
  · rintro h _ ⟨z, hz, rfl⟩
    rw [key z hz]
    exact h _ ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩

include hB hr in
theorem levi₁ [Finite Γ] : P.maps.e₁ '' (A.datum.coroot '' P.maps.firstLevi (F.diagram.aR.map N.r)) =
    Set.range S.Mε.datum.datum.coroot := by
  rw [P.firstLevi_eq hB g N hr]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact hi
  · intro y hy
    have hy' := hy
    rw [hB.first] at hy'
    obtain ⟨⟨_, ⟨k, rfl⟩, rfl⟩, -⟩ := hy'
    obtain ⟨i, rfl⟩ := P.C.firstIndex.surjective k
    rw [← P.maps_e₁_coroot i] at hy ⊢
    exact ⟨_, ⟨i, hy, rfl⟩, rfl⟩

include hB hr in
theorem levi₂ : P.maps.e₂ '' (Z.datum.coroot '' P.maps.secondLevi (F.diagram.aR.map N.r)) =
    P.v₀ '' Set.range (F.rightBase x).datum.datum.coroot := by
  rw [hB.second]
  ext y
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨⟨_, ⟨P.C.secondIndex i, rfl⟩, (P.e₂_coroot i).symm⟩,
      (P.secondLevi_iff g N hr _).mp hi⟩
  · rintro ⟨⟨_, ⟨k, rfl⟩, rfl⟩, ht⟩
    obtain ⟨i, rfl⟩ := P.C.secondIndex.surjective k
    rw [← P.e₂_coroot i] at ht ⊢
    exact ⟨_, ⟨i, (P.secondLevi_iff g N hr _).mpr ht, rfl⟩, rfl⟩

theorem barredLevi (y : B.Y) : P.v₀ ((F.rightBase x).placement.characters y) = y := by
  let c := (F.bar x.val.2).induced ((F.proj x.val.2).project x.val.1)
  have hc : c.u.symm ((F.rightBase x).placement.characters y) =
      (F.right x).placement.characters y :=
    c.u.symm_apply_eq.mpr (c.common y).symm
  change P.v (c.u.symm _) = y
  rw [hc]
  exact P.barred y

include hB in
theorem actionH (γ : Γ) (y : (F.right x).datum.Y) :
    P.maps.π (P.maps.f (P.v (((F.right x).action γ).val.coweightEquiv.symm y))) =
      (S.Mε.action γ).val.coweightEquiv.symm (P.maps.π (P.maps.f (P.v y))) := by
  let c := (F.bar x.val.2).induced ((F.proj x.val.2).project x.val.1)
  have hv : ∀ z, P.v z = P.v₀ (c.u z) := fun z => (congrArg P.v (c.u.symm_apply_apply z)).symm
  have he : c.u (((F.right x).action γ).val.coweightEquiv.symm y) =
      ((F.rightBase x).action γ).val.coweightEquiv.symm (c.u y) := c.equivariant γ y
  have hπ : ∀ z, P.maps.π (P.maps.f (P.v z)) =
      S.Mε.placement.characters (P.T.f (P.v₀ (c.u z))) := fun z =>
    (P.maps_π_apply _).trans (congrArg (fun w => S.Mε.placement.characters (P.T.f w)) (hv z))
  calc P.maps.π (P.maps.f (P.v (((F.right x).action γ).val.coweightEquiv.symm y)))
      = S.Mε.placement.characters
          (P.T.f (P.v₀ (((F.rightBase x).action γ).val.coweightEquiv.symm (c.u y)))) :=
        (hπ _).trans (congrArg (fun w => S.Mε.placement.characters (P.T.f (P.v₀ w))) he)
    _ = (S.Mε.action γ).val.coweightEquiv.symm
          (S.Mε.placement.characters (P.T.f (P.v₀ (c.u y)))) := hB.action γ (c.u y)
    _ = (S.Mε.action γ).val.coweightEquiv.symm (P.maps.π (P.maps.f (P.v y))) :=
        congrArg _ (hπ y).symm

theorem action₁ (γ : Γ) (y : A.Y) :
    P.maps.e₁ ((P.first γ).coweightEquiv.symm y) =
      (S.Mε.action γ).val.coweightEquiv.symm (P.maps.e₁ y) := by
  change (F.left x).chart.u (P.T.e₁ _) = _
  rw [P.star₁]
  exact (F.left x).chart.equivariant γ (P.T.e₁ y)

theorem action₂ (γ : Γ) (y : Z.Y) :
    P.maps.e₂ ((P.second γ).coweightEquiv.symm y) =
      P.v (((F.right x).action γ).val.coweightEquiv.symm (P.v.symm (P.maps.e₂ y))) := by
  have h := congrArg P.C.h (P.star₂ γ y)
  rw [LinearEquiv.apply_symm_apply] at h
  exact h

theorem actions : DiagramBasedActions P.roots P.first P.second := by
  have H := (diagramActions.{0, 0} P.T P.table P.C P.semisimple₁ P.semisimple₂ Γ P.first
    P.second ((basedAutomorphisms _ _).subtype.comp (F.left x).G.action)
    ((basedAutomorphisms _ _).subtype.comp (F.right x).action) P.ambientAction
    P.based₁ P.based₂ P.transport).1
  exact ⟨H.first, H.second, H.intertwine, H.scale⟩

include hB hr in
theorem ready [Finite Γ] : P.Ready g N where
  quotient := P.maps_quotient
  actions := P.actions
  levi := by rw [P.firstLevi_eq hB g N hr]; exact hB.levi
  chamber := by rw [P.firstLevi_eq hB g N hr]; exact hB.chamber
  barredLevi := P.barredLevi
  actionL := (F.left x).chart.equivariant
  actionH := P.actionH hB
  action₁ := P.action₁
  action₂ := P.action₂
  levi₁ := P.levi₁ hB g N hr
  levi₂ := P.levi₂ hB g N hr
  cover₁ := P.cover₁
  cover₂ := P.cover₂

theorem isDiagramIsogeny {ψ : Isogeny A Z} (hψ : IsDiagramIsogeny P.roots ψ) :
    IsDiagramIsogeny P.table ψ where
  project y := by
    let U : (F.left x).G.datum.Y ≃ₗ[ℤ] S.Mε.datum.Y := (F.left x).chart.u.toIntLinearEquiv
    have hinj : Function.Injective (U.toLinearMap.baseChange ℚ) :=
      (U.baseChange ℤ ℚ _ _).injective
    apply hinj
    have h1 := hψ.project y
    have hcomp : P.maps.e₁.toIntLinearMap = U.toLinearMap ∘ₗ P.T.e₁.toIntLinearMap :=
      LinearMap.ext fun _ => rfl
    rw [hcomp, LinearMap.baseChange_comp, LinearMap.comp_apply] at h1
    rw [h1]
    rfl
  push := hψ.push
  pull := hψ.pull

end Covers
end EllipticRootFamily

/-- At every common index the initial Levi coordinates give the selected
diagram, and every isogeny of that diagram is an isogeny of the original table
with the original actions. -/
theorem rootFamilySelection (D K B : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    RootFamilySelectionStatement D K B Γ E := by
  intro S F g N hr x A Z P hB
  exact ⟨P.ready hB g N hr, fun W =>
    ⟨P.isDiagramIsogeny W.compatible, W.firstAction, W.secondAction⟩⟩

end Langlands.Endoscopy.Weighted
