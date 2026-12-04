import Langlands.Correspondence.Laumon.StalkRestrictionEquivariance
import Langlands.Correspondence.Laumon.StationaryPhaseTargetEquivariance

/-!
# Equivariance of the stationary-phase stalk maps

The Galois compatibility of the strict target comparison passes through nearby cycles,
proper exchange and the map to vanishing cycles. The resulting equivariance on the special
fibre gives the relation between the stalks at two geometric points moved by the action.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 45000

section Abstract

variable {𝒯 𝒞 𝒞₁ 𝒮₀ 𝒮 : Type*} [Category 𝒯] [Category 𝒞] [Category 𝒞₁] [Category 𝒮₀]
  [Category 𝒮] {Ψ₀ : 𝒞 ⥤ 𝒮₀} {Ψ₁ : 𝒞₁ ⥤ 𝒮} {Rc : 𝒞₁ ⥤ 𝒞} {Rₛ : 𝒮 ⥤ 𝒮₀} {Lp : 𝒯 ⥤ 𝒞}
  {Ld : 𝒞 ⥤ 𝒞} {Ldₛ : 𝒮₀ ⥤ 𝒮₀} {Laₛ : 𝒮 ⥤ 𝒮}

/-- A composite `Ψ₀ m ≫ χ_B ≫ Rₛ v` intertwines two actions when the exchange `χ` intertwines
the actions on its source and target up to the exchanges `U` and `β`, the map `v` intertwines
the actions on its source and target, and `m` intertwines the comparison `ε` with `g`. -/
theorem exchange_comp_action_of_comparison (χ : Rc ⋙ Ψ₀ ⟶ Ψ₁ ⋙ Rₛ)
    (β : Rₛ ⋙ Ldₛ ⟶ Laₛ ⋙ Rₛ) (U : Ψ₀ ⋙ Ldₛ ⟶ Ld ⋙ Ψ₀) (ε : Lp ⋙ Ld ⟶ Lp)
    {T : 𝒯} {B : 𝒞₁} {Q : 𝒮} {m : Lp.obj T ⟶ Rc.obj B} {v : Ψ₁.obj B ⟶ Q}
    {nP : Laₛ.obj (Ψ₁.obj B) ⟶ Ψ₁.obj B} {φ : Laₛ.obj Q ⟶ Q}
    {g : Ld.obj (Rc.obj B) ⟶ Rc.obj B}
    (hχ : Ldₛ.map (χ.app B) ≫ β.app (Ψ₁.obj B) ≫ Rₛ.map nP =
      U.app (Rc.obj B) ≫ Ψ₀.map g ≫ χ.app B)
    (hv : Laₛ.map v ≫ φ = nP ≫ v) (hm : Ld.map m ≫ g = ε.app T ≫ m) :
    Ldₛ.map (Ψ₀.map m ≫ χ.app B ≫ Rₛ.map v) ≫ β.app Q ≫ Rₛ.map φ =
      (U.app (Lp.obj T) ≫ Ψ₀.map (ε.app T)) ≫ Ψ₀.map m ≫ χ.app B ≫ Rₛ.map v := by
  have hβ := β.naturality v
  have hU := U.naturality m
  dsimp only [Functor.comp_map, Functor.comp_obj] at hβ hU
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hβ, ← Rₛ.map_comp, hv, Rₛ.map_comp, reassoc_of% hχ, reassoc_of% hU,
    ← Ψ₀.map_comp_assoc, hm, Ψ₀.map_comp_assoc]

/-- An equation `a' ≫ u = c' ≫ b'` gives `a ≫ u = c ≫ b` for morphisms `a = a'`, `c = c'` and
`b = b'`. -/
private theorem comp_eq_comp_of_eq {W Y Y' Z : 𝒞} {a a' : W ⟶ Y} {u : Y ⟶ Z} {c c' : W ⟶ Y'}
    {b b' : Y' ⟶ Z} (ha : a' = a) (hc : c = c') (hb : b' = b) (h : a' ≫ u = c' ≫ b') :
    a ≫ u = c ≫ b := by
  subst ha hc hb
  exact h

end Abstract

section Triangle

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

variable (ι) in
/-- The second morphism `Ψ(B) ⟶ Φ(B)` of the vanishing-cycles triangle of the strict pullback
of `B`, with its source and target written as the nearby and the vanishing cycles of `B`. -/
def chartNearbyToVanishing
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
      (condensedRingObj Λ X))) :
    chartNearbyCycles Λ ι f B ⟶ vanishingCycles Λ (ι := ι) f B :=
  (chartVanishingTriangle Λ f (strictChartPullback Λ ι f B)).mor₂

private theorem chartNearbyToVanishing_equivariant (S : VanishingCyclesMaps ι f)
    (hS : S.IsEquivariant)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab)
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map (chartNearbyToVanishing Λ ι f B) ≫
        S.act Λ B σ hσ =
      nearbyCyclesAction Λ f B σ hσ ≫ chartNearbyToVanishing Λ ι f B := by
  obtain ⟨θ, -, h₂, h₃⟩ := (hS.1 Λ B).1 σ hσ
  have h := θ.comm₂
  rw [h₂, h₃] at h
  exact h

end Triangle

section PointTransport

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

set_option maxHeartbeats 200000 in
/-- A square of pullbacks to two points over the pullback transport of `B` gives the square of
coefficient complexes over the arithmetic transport of the stalk complexes. -/
theorem pointComplexMap_comp_pointStalkTransport {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X : Scheme.{u}} (f : X ⟶ Spec (.of A))
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab)
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj B ⟶ B)
    {F : Type u} [CommRing F] (x x' : Spec (.of F) ⟶ strictChartSpecial ι f)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F)
    (hx : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x')
    {D D' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (Spec (.of F))) Ab) (condensedRingObj Λ (Spec (.of F))))}
    (m' : D' ⟶ L((x')^*⟦Λ⟧).obj B) (m : D ⟶ L((x)^*⟦Λ⟧).obj B)
    (α : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).obj D' ⟶ D)
    (h : L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧).map m' ≫
        derivedPointPullbackTransport Λ x x' (strictChartSpecialGalois f σ hσ)
          (Spec.map (CommRingCat.ofHom τ)) hx B (act σ hσ) = α ≫ m) :
    pointComplexMap Λ m' ≫ pointStalkTransport Λ f B act x x' σ hσ τ hx =
      pointCoefficientTransport Λ (Spec.map (CommRingCat.ofHom τ)) α ≫ pointComplexMap Λ m := by
  rw [pointStalkTransport_eq_pointCoefficientTransport]
  exact pointComplexMap_comp_coefficientTransport Λ _ m' m α _ h

set_option maxHeartbeats 100000 in
/-- For a map `e : C ⟶ Rc_* B` intertwining an action on `C` with the base change of an action
on `B`, the stalk restrictions of `e` at two points related by the action give a square of
coefficient complexes over the arithmetic transport of the stalk complexes. -/
theorem pointComplexMap_stalkRestriction_comp_pointStalkTransport {A : Type u} [CommRing A]
    {ι : A →+* endStrictRing k} {X Y : Scheme.{u}} (f : X ⟶ Spec (.of A)) {F : Type u}
    [CommRing F] (c : strictChartSpecial ι f ⟶ Y) (t : Spec (.of F) ⟶ Y)
    (x x' : Spec (.of F) ⟶ strictChartSpecial ι f) (hx : x ≫ c = t) (hx' : x' ≫ c = t)
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : F →+* F) (s' : Y ⟶ Y)
    (h : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x')
    (ht : t ≫ s' = Spec.map (CommRingCat.ofHom τ) ≫ t)
    (sq : CommSq (strictChartSpecialGalois f σ hσ) c c s')
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab)
      (condensedRingObj Λ (strictChartSpecial ι f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj B ⟶ B)
    {C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab)
      (condensedRingObj Λ Y))}
    (e : C ⟶ R((c)_*⟦Λ⟧).obj B) (χ : L((s')^*⟦Λ⟧).obj C ⟶ C)
    (he : L((s')^*⟦Λ⟧).map e ≫ (baseChangeMap Λ sq).app B ≫ R((c)_*⟦Λ⟧).map (act σ hσ) =
      χ ≫ e) :
    pointComplexMap Λ (L((t)^*⟦Λ⟧).map e ≫ derivedStalkRestriction Λ c t x' hx' B) ≫
        pointStalkTransport Λ f B act x x' σ hσ τ h =
      pointCoefficientTransport Λ (Spec.map (CommRingCat.ofHom τ))
          (derivedPointPullbackTransport Λ t t s' (Spec.map (CommRingCat.ofHom τ)) ht C χ) ≫
        pointComplexMap Λ (L((t)^*⟦Λ⟧).map e ≫ derivedStalkRestriction Λ c t x hx B) :=
  pointComplexMap_comp_pointStalkTransport Λ f B act x x' σ hσ τ h _ _ _
    (derivedStalkRestriction_comp_transport Λ c t x x' hx hx' _ s' _ h ht sq B e χ
      (act σ hσ) he)

set_option maxHeartbeats 200000 in
/-- The action on the stalk complex at the lift of a rational special point is the coefficient
transport of the pullback transport from that point to itself. -/
theorem rationalPointStalkAction_eq_pointCoefficientTransport {X : Scheme.{u}}
    (f : X ⟶ Spec (.of (endRing k)))
    (B : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab)
      (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f))))
    (act : ∀ (σ : Gal(endGenericClosure k/endField k))
      (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj B ⟶ B)
    (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (σ : Gal(endGenericClosure k/endField k)) :
    rationalPointStalkAction Λ B act x₀ hx₀ σ =
      pointCoefficientTransport Λ (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)))
        (derivedPointPullbackTransport Λ (rationalStrictChartPoint (f := f) x₀ hx₀)
          (rationalStrictChartPoint (f := f) x₀ hx₀)
          (strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))
          (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)))
          (rationalStrictChartPoint_galois x₀ hx₀ σ) B
          (act σ (strictRingGalois_comp_endStrictRingHom σ))) := by
  have h₁ := pointStalkTransport_self Λ f B act (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)
  have h₂ := pointStalkTransport_eq_pointCoefficientTransport Λ f B act
    (rationalStrictChartPoint (f := f) x₀ hx₀) (rationalStrictChartPoint (f := f) x₀ hx₀) σ
    (strictRingGalois_comp_endStrictRingHom σ) (strictResidueGalois (k := k) σ)
    (rationalStrictChartPoint_galois x₀ hx₀ σ)
  unfold rationalPointStalkAction
  exact h₁.symm.trans h₂

end PointTransport

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => Over.left (fourierLine k)
local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "f" => fourierTraitProjection p b
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "h₀" => Category.comp_id f
local notation "c" => infiniteFourierChartMap k
local notation "cₛ" => infiniteFourierChartSpecialMap k
local notation "t" => finiteFourierTargetPoint k

variable (ψ : AddChar k (PadicAlgCl ℓ))
  (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  (σ : Gal(endGenericClosure k/endField k))

local notation "hσ" => strictRingGalois_comp_endStrictRingHom σ
local notation "d" => strictChartGalois f₀ σ hσ
local notation "aₛ" => strictChartSpecialGalois f σ hσ
local notation "dₛ" => strictChartSpecialGalois f₀ σ hσ
local notation "sqₛ" => strictChartSpecialGaloisSquare ι f h₀ σ hσ
local notation "T" => infiniteFourierTargetComplex ℓ ψ K
local notation "C" => infiniteFourierChartKernel ℓ ψ K
local notation "ΦB" => infiniteFourierChartVanishingCycles ℓ ψ K
local notation "M" => infiniteFourierTargetComparison ℓ ψ K

variable (S : VanishingCyclesMaps (endStrictRingHom k)
  (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))

/-- Equivariance at two geometric points of the strict special fibre related by arithmetic
Galois transport. -/
def IsInfiniteFourierStalkRestrictionEquivariant
    (x x' : Spec (.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
    (hx : x ≫ cₛ = t) (hx' : x' ≫ cₛ = t)
    (h : x ≫ aₛ = Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫ x') : Prop :=
  pointComplexMap Λ (infiniteFourierStalkRestriction ℓ ψ K x' hx') ≫
      pointStalkTransport Λ f ΦB (S.act Λ C) x x' σ hσ (strictResidueGalois (k := k) σ) h =
    rationalPointStalkAction Λ (infiniteFourierTargetNearbyCycles ℓ ψ K)
        (nearbyCyclesAction Λ f₀ T) (Spec.map (CommRingCat.ofHom (endResidue k)))
        (Category.comp_id _) σ ≫
      pointComplexMap Λ (infiniteFourierStalkRestriction ℓ ψ K x hx)

set_option maxHeartbeats 100000 in
/-- If the exchange is equivariant, the stalk restrictions at two geometric points related by
the action give a square of coefficient complexes over the arithmetic transport. -/
theorem infiniteFourierStalkRestriction_comp_transport_of_exchange
    (x x' : Spec (.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
    (hx : x ≫ cₛ = t) (hx' : x' ≫ cₛ = t)
    (h : x ≫ aₛ = Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫ x')
    (hE : L((dₛ)^*⟦Λ⟧).map (infiniteFourierExchange ℓ ψ K) ≫ (baseChangeMap Λ sqₛ).app ΦB ≫
        R((cₛ)_*⟦Λ⟧).map (S.act Λ C σ hσ) =
      nearbyCyclesAction Λ f₀ T σ hσ ≫ infiniteFourierExchange ℓ ψ K) :
    pointComplexMap Λ (L((t)^*⟦Λ⟧).map (infiniteFourierExchange ℓ ψ K) ≫
          derivedStalkRestriction Λ cₛ t x' hx' ΦB) ≫
        pointStalkTransport Λ f ΦB (S.act Λ C) x x' σ hσ (strictResidueGalois (k := k) σ) h =
      pointCoefficientTransport Λ (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)))
          (derivedPointPullbackTransport Λ t t dₛ
            (Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)))
            (rationalStrictChartPoint_galois (Spec.map (CommRingCat.ofHom (endResidue k)))
              (Category.comp_id _) σ)
            (infiniteFourierTargetNearbyCycles ℓ ψ K) (nearbyCyclesAction Λ f₀ T σ hσ)) ≫
        pointComplexMap Λ (L((t)^*⟦Λ⟧).map (infiniteFourierExchange ℓ ψ K) ≫
          derivedStalkRestriction Λ cₛ t x hx ΦB) := by
  fo_apply pointComplexMap_stalkRestriction_comp_pointStalkTransport using
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE

variable (hS : S.IsEquivariant)

include hS

set_option maxHeartbeats 200000 in
/-- The exchange to the direct image of vanishing cycles is equivariant if the strict
identity-chart comparison is equivariant. -/
theorem infiniteFourierExchange_equivariant_of_targetComparison
    (hM : IsInfiniteFourierTargetComparisonEquivariant ℓ ψ K σ) :
    L((dₛ)^*⟦Λ⟧).map (infiniteFourierExchange ℓ ψ K) ≫ (baseChangeMap Λ sqₛ).app ΦB ≫
        R((cₛ)_*⟦Λ⟧).map (S.act Λ C σ hσ) =
      nearbyCyclesAction Λ f₀ T σ hσ ≫ infiniteFourierExchange ℓ ψ K := by
  unfold IsInfiniteFourierTargetComparisonEquivariant at hM
  have hχ := strictChartPushforwardExchange_comp_nearbyCyclesAction ι f h₀ σ hσ Λ C
  have hV := chartNearbyToVanishing_equivariant Λ f S hS C σ hσ
  fo_have key := exchange_comp_action_of_comparison using _, _, _, _, hχ, hV, hM
  unfold infiniteFourierExchange nearbyCyclesAction
  transport_exact key

set_option maxHeartbeats 100000 in
/-- The stationary-phase restriction maps intertwine the target nearby action and the
transport between vanishing stalks at geometric points over the special point. -/
theorem infiniteFourierStalkRestriction_equivariant_of_targetComparison
    (hM : IsInfiniteFourierTargetComparisonEquivariant ℓ ψ K σ)
    (x x' : Spec (.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
    (hx : x ≫ cₛ = t) (hx' : x' ≫ cₛ = t)
    (h : x ≫ aₛ = Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) ≫ x') :
    IsInfiniteFourierStalkRestrictionEquivariant ℓ ψ K σ S x x' hx hx' h := by
  have hE := infiniteFourierExchange_equivariant_of_targetComparison ℓ ψ K σ S hS hM
  have hsq := infiniteFourierStalkRestriction_comp_transport_of_exchange ℓ ψ K σ S x x' hx hx'
    h hE
  have hA := rationalPointStalkAction_eq_pointCoefficientTransport Λ f₀
    (infiniteFourierTargetNearbyCycles ℓ ψ K) (nearbyCyclesAction Λ f₀ T)
    (Spec.map (CommRingCat.ofHom (endResidue k))) (Category.comp_id _) σ
  unfold IsInfiniteFourierStalkRestrictionEquivariant infiniteFourierStalkRestriction
  unfold derivedStalkRestriction at hsq
  fo_apply comp_eq_comp_of_eq using rfl, hA, rfl, hsq

end Fourier

/-- The stationary-phase restrictions intertwine the target nearby-cycles action and
the transport of geometric vanishing-cycles stalks. -/
def InfiniteFourierStalkRestrictionEquivarianceStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)],
    let Λ := Profinite.padicAlgClRingObj ℓ
    let ι := endStrictRingHom k
    let p := infiniteFourierProjection k
    let b := infiniteFourierTargetTrait k
    let f := fourierTraitProjection p b
    ∀ (ψ : AddChar k (PadicAlgCl ℓ)) (S : VanishingCyclesMaps ι f), S.IsEquivariant →
      ∀ (K : Dᵇc((fourierLine k).left)⟦Λ⟧) (σ : Gal(endGenericClosure k/endField k)),
        let hσ := strictRingGalois_comp_endStrictRingHom σ
        let τ := strictResidueGalois (k := k) σ
        let t := finiteFourierTargetPoint k
        ∀ (x x' : Spec (CommRingCat.of (strictResidueRing k)) ⟶ fourierChartSpecial p b)
          (hx : x ≫ infiniteFourierChartSpecialMap k = t)
          (hx' : x' ≫ infiniteFourierChartSpecialMap k = t)
          (h : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x'),
          IsInfiniteFourierStalkRestrictionEquivariant ℓ ψ K σ S x x' hx hx' h

/-- The stationary-phase restrictions are equivariant for every equivariant system of
vanishing-cycles maps, since the strict target comparison is equivariant. -/
theorem infiniteFourierStalkRestrictionEquivariance :
    InfiniteFourierStalkRestrictionEquivarianceStatement.{u} := by
  intro k _ _ ℓ _ _ Λ ι p b f ψ S hS K σ hσ τ t x x' hx hx' h
  exact infiniteFourierStalkRestriction_equivariant_of_targetComparison ℓ ψ K σ S hS
    (infiniteFourierTargetComparison_equivariant ℓ ψ K σ) x x' hx hx' h

end Langlands.Henniart.Laumon
