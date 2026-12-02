import Langlands.Geometry.Building.TameDescent.FiniteGroupBuilding
import Langlands.Geometry.Building.GaloisAffineRootAction
import Langlands.GroupScheme.SubgroupBaseChange

/-! # Base change and fixed loci for unramified building descent -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- Fixed-point representation is preserved by scalar extension on all test schemes. -/
theorem IsFixedPointRepresentation.baseChange {S S' : Scheme.{u}} (b : S' ⟶ S)
    {Θ : Type u} [Group Θ] {H C : GroupScheme S} {θ : Θ →* Aut H} {c : C ⟶ H}
    (hc : IsFixedPointRepresentation θ c) :
    IsFixedPointRepresentation (((GroupScheme.baseChange b).mapAut H).comp θ)
      ((GroupScheme.baseChange b).map c) := by
  let e (U : GroupScheme S) (T : Over S') := baseChangePointsEquiv b U T
  refine ⟨?_, ?_⟩
  · let := hc.1
    change Mono ((Over.pullback b).map c.hom.hom)
    infer_instance
  · intro T x
    have hfactor :
        (∃ y : T ⟶ ((GroupScheme.baseChange b).obj C).X,
          y ≫ ((GroupScheme.baseChange b).map c).hom.hom = x) ↔
        ∃ y : (Over.map b).obj T ⟶ C.X, y ≫ c.hom.hom = e H T x := by
      constructor
      · rintro ⟨y, rfl⟩
        exact ⟨e C T y, (baseChangePointsEquiv_comp b c T y).symm⟩
      · rintro ⟨y, hy⟩
        refine ⟨(e C T).symm y, (e H T).injective ?_⟩
        change e H T ((e C T).symm y ≫ ((GroupScheme.baseChange b).map c).hom.hom) = _
        rw [baseChangePointsEquiv_comp, MulEquiv.apply_symm_apply, hy]
    rw [hfactor, hc.2]
    apply forall_congr'
    intro t
    change e H T x ≫ (θ t).asIso.hom.hom.hom = e H T x ↔
      x ≫ ((GroupScheme.baseChange b).map (θ t).asIso.hom).hom.hom = x
    rw [← baseChangePointsEquiv_comp b (θ t).asIso.hom T x]
    exact (e H T).injective.eq_iff

namespace UnramifiedBuildingDescent

open CategoryTheory.Limits

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "K" => inertiaFixedField k
local notation "b" => algebraBaseMap k K
local notation "HK" => baseChanged k K H

private instance : IsAffineHom (HK).X.hom := by
  change IsAffineHom (pullback.snd H.X.hom b)
  infer_instance

set_option maxHeartbeats 1000000 in
/-- The coefficient action of the Galois group is a chart isomorphism,
with the identity translate of the reference apartment. -/
theorem isChartIso_semilinearData (i : T.toGrp ⟶ H) (hHK : IsConnectedReductive HK)
    (hi : IsMaximalSplitTorus (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    [Mono (CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i).hom.hom.left]
    {A : KPApartmentData (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i)
      (IntegerValuation.order (MaximalUnramified.valuation k))}
    (Z : CentralizerDatum (S := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i))
    (h6 : IntegerValuation.IsOmegaCompatible (MaximalUnramified.valuation k) A Z)
    (hA : KPApartmentData.GaloisStable k K i A) (σ : K ≃ₐ[k] K) :
    KPApartmentData.IsChartIso A A
      (rationalConjugate k K H σ).toMonoidHom 1 (KPApartmentData.galoisAffineAction k K i A hA σ)
      ((semilinearData i hHK hi Z h6 hA).action σ) := by
  let Γ := semilinearData i hHK hi Z h6 hA
  refine ⟨?_, KPApartmentData.transportedRoots_galoisAffineAction k K i A hA σ⟩
  intro g x
  change Γ.action σ (g • A.apartmentMap x) =
    (rationalConjugate k K H σ g * 1) • A.apartmentMap
      (KPApartmentData.galoisAffineAction k K i A hA σ x)
  rw [Γ.action_smul, Γ.action_apartmentMap, mul_one, KPApartmentData.galoisAffineAction_apply]
  rfl

end UnramifiedBuildingDescent

/-- An equivariant bijection onto the fixed points of the second action
restricts to a bijection of fixed loci for the first action. -/
theorem exists_fixedLocusLift {X Y X' Y' Γ Θ : Type*}
    (eX : X → X') (eY : Y → Y')
    (γX : Γ → X' → X') (γY : Γ → Y' → Y')
    (ρ : Θ → Y → Y) (ρ' : Θ → Y' → Y') (f : X' → Y')
    (heX : Function.Injective eX) (heY : Function.Injective eY)
    (hX : Set.range eX = {x | ∀ σ, γX σ x = x})
    (hY : Set.range eY = {y | ∀ σ, γY σ y = y})
    (hf : Function.Injective f) (hρ' : Set.range f = {y | ∀ t, ρ' t y = y})
    (hfγ : ∀ σ x, f (γX σ x) = γY σ (f x))
    (heρ : ∀ t y, eY (ρ t y) = ρ' t (eY y)) :
    ∃ g : X → Y, (∀ x, eY (g x) = f (eX x)) ∧ Function.Injective g ∧
      Set.range g = {y | ∀ t, ρ t y = y} := by
  have hpre (x : X) : f (eX x) ∈ Set.range eY := by
    rw [hY]
    intro σ
    have hx : eX x ∈ Set.range eX := ⟨x, rfl⟩
    rw [hX] at hx
    rw [← hfγ, hx σ]
  choose g hg using hpre
  refine ⟨g, hg, ?_, ?_⟩
  · intro x x' h
    exact heX (hf (by rw [← hg, ← hg, h]))
  · ext y
    constructor
    · rintro ⟨x, rfl⟩ t
      apply heY
      rw [heρ, hg]
      have h : f (eX x) ∈ Set.range f := ⟨eX x, rfl⟩
      rw [hρ'] at h
      exact h t
    · intro hy
      have he : eY y ∈ Set.range f := by
        rw [hρ']
        intro t
        rw [← heρ, hy t]
      obtain ⟨x', hx'⟩ := he
      have hx : x' ∈ Set.range eX := by
        rw [hX]
        intro σ
        apply hf
        rw [hfγ, hx']
        have h : eY y ∈ Set.range eY := ⟨y, rfl⟩
        rw [hY] at h
        exact h σ
      obtain ⟨x, hx⟩ := hx
      exact ⟨x, heY (by rw [hg, hx, hx'])⟩

end Langlands.Geometry.Building
