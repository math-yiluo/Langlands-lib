import Langlands.Correspondence.Laumon.FourierFiniteCyclesFactorization
import Langlands.Correspondence.Laumon.FourierFiniteCyclesStalkEquivariance
import Langlands.Tactic.KernelApplication

/-!
# Galois equivariance of the finite Fourier stalk restriction

For a natural, Galois-equivariant proper exchange along the strict finite chart, the
restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` intertwines the actions of the arithmetic
Galois group of the trait on the two stalk complexes.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance]
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory

namespace Langlands.Henniart.Laumon

open Langlands.Tactic.KernelApplication

section General

variable {C₀ C₁ : Type*} [Category C₀] [Category C₁]

/-- A formal intertwining identity. Let `M = P ≫ Q` and let `β : Rc ⋙ Lg ⟶ Lg' ⋙ Rc`. If
`V = Q ≫ t` intertwines the actions `act₁` and `a` through `β`, and `P` intertwines `act₀` and
`act₁`, then `M ≫ t` intertwines `act₀` and `a` through `β`. The hypotheses are taken at objects
`Φ₀`, `Φ₂`, `X`, a functor `Rc`, a transformation `β` and an action `act₀`; the conclusion at
equal objects `Φ₀'`, `Φ₂'`, `Y`, an equal functor `Rc'`, a heterogeneously equal transformation
`β'` and a heterogeneously equal action `act₀'`, with the maps `t` and `a` at the two objects
heterogeneously equal. -/
theorem comp_intertwines_of_heq {Lg : C₀ ⥤ C₀} {Lg' : C₁ ⥤ C₁} {Rc Rc' : C₁ ⥤ C₀}
    (β : Rc ⋙ Lg ⟶ Lg' ⋙ Rc) (β' : Rc' ⋙ Lg ⟶ Lg' ⋙ Rc')
    {Φ₀ Φ₀' Φ₁ Φ₂ Φ₂' : C₀} {X Y : C₁}
    {M : Φ₀' ⟶ Φ₂'} {P : Φ₀ ⟶ Φ₁} {Q : Φ₁ ⟶ Φ₂} {V : Φ₁ ⟶ Rc.obj X}
    {tX : Φ₂ ⟶ Rc.obj X} {tY : Φ₂' ⟶ Rc'.obj Y}
    {aX : Lg'.obj X ⟶ X} {aY : Lg'.obj Y ⟶ Y}
    {act₀ : Lg.obj Φ₀ ⟶ Φ₀} {act₀' : Lg.obj Φ₀' ⟶ Φ₀'} {act₁ : Lg.obj Φ₁ ⟶ Φ₁}
    (hx : Lg.map V ≫ β.app X ≫ Rc.map aX = act₁ ≫ V) (hV : V = Q ≫ tX)
    (hr : Lg.map P ≫ act₁ = act₀ ≫ P) (hM : HEq M (P ≫ Q)) (hΦ : Φ₂ = Φ₂')
    (hR : Rc = Rc') (hβ : HEq β β') (hXY : X = Y) (ht : HEq tX tY) (ha : HEq aX aY)
    (hΦ₀ : Φ₀ = Φ₀') (hact : HEq act₀ act₀') :
    Lg.map (M ≫ tY) ≫ β'.app Y ≫ Rc'.map aY = act₀' ≫ M ≫ tY := by
  subst hR hXY hΦ hV hΦ₀
  obtain rfl := eq_of_heq hβ
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq ha
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hact
  simp only [Functor.map_comp, Category.assoc] at hx ⊢
  rw [hx, reassoc_of% hr]

end General

section Generic

variable {k' A : Type u} [Field k'] [CommRing A] (ι' : A →+* endStrictRing k')
  {X₁ X₂ : Scheme.{u}} {f₁ : X₁ ⟶ Spec (.of A)} {f₂ : X₂ ⟶ Spec (.of A)}
  (π : X₁ ⟶ X₂) (hπ : π ≫ f₂ = f₁)
  (Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ'] [IsCommMonObj Λ']

set_option maxHeartbeats 100000 in
/-- The arithmetic exchange of `S₂` and a family of third components `t` at `B` is `S₂.map` of
the base change map of the strict chart projection square at `B`, followed by `t` at the strict
chart pullback of `B`. -/
theorem vanishingCyclesArithmeticExchange_eq_comp (S₂ : VanishingCyclesMaps ι' f₂)
    (t : ∀ K, VanishingCyclesExchangeThird ι' π hπ Λ' K)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X₁) Ab.{u + 1})
      (condensedRingObj Λ' X₁))) :
    vanishingCyclesArithmeticExchange ι' π hπ Λ' S₂ t B =
      S₂.map Λ' ((CondensedRing.baseChangeMap Λ' (strictChartProjectionSquare ι' π hπ)).app B) ≫
        t (strictChartPullback Λ' ι' f₁ B) :=
  rfl

end Generic

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {κ : Type u} [Field κ] [Algebra k κ]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "ι" => endStrictRingHom κ
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing κ)))
local notation "π[" a "]" =>
  fourierTraitProjection (finiteFourierProjection k) (finiteFourierTargetTrait k κ a)

set_option Elab.async false

set_option maxHeartbeats 4000000 in
/-- Let `fAC` be a map from the complex `finiteFourierTargetComplex ℓ ψ a K` on the trait to the
direct image of the chart kernel `B`, through which the comparison of the identity chart factors
as the derived pullback of `fAC` along the strict chart projection of the identity chart
followed by the base change map of the strict chart projection square at `B`. Then
the map `T.map (comparison) ≫ t (B^nr)` into the special-fibre direct image intertwines the
actions of `σ` through the base change map of the Galois square of the special fibres. -/
theorem finiteFourierExchange_intertwines_of_eq {a : κ} {S : VanishingCyclesMaps ι π[a]}
    {T : VanishingCyclesMaps ι f₀} (hT : T.IsSystem)
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (σ : Gal(endGenericClosure κ/endField κ))
    (fAC : finiteFourierTargetComplex ℓ ψ a K ⟶
      R((π[a])_*⟦Λ⟧).obj (finiteFourierChartKernel ℓ ψ a K))
    (e : finiteFourierTargetComparison ℓ ψ a K =
      L((strictChartProjection (endStrictRingHom κ) f₀)^*⟦Λ⟧).map fAC ≫
        (baseChangeMap Λ (strictChartProjectionSquare (endStrictRingHom κ) (f₂ := f₀) π[a]
          (Category.comp_id _))).app (finiteFourierChartKernel ℓ ψ a K)) :
    L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map
        (X := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (Y := R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫
          t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) ≫
      (CondensedRing.baseChangeMap Λ (finiteFourierChartSpecial_galoisSquare a σ)).app
        (finiteFourierChartVanishingCycles ℓ ψ a K) ≫
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).map
        (X := L((strictChartSpecialGalois π[a] σ
            (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (Y := finiteFourierChartVanishingCycles ℓ ψ a K)
        (S.act Λ (finiteFourierChartKernel ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ)) =
      CategoryStruct.comp
        (X := L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierTargetVanishingCycles ℓ ψ a K))
        (Y := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (T.act Λ (finiteFourierTargetComplex ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫
          t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) := by
  have hV := vanishingCyclesArithmeticExchange_eq_comp ι (f₂ := f₀) π[a] (Category.comp_id _) Λ
    T t (finiteFourierChartKernel ℓ ψ a K)
  have mc := hT.1.2.2 Λ (L((strictChartProjection ι f₀)^*⟦Λ⟧).map fAC)
    ((CondensedRing.baseChangeMap Λ (strictChartProjectionSquare ι (f₂ := f₀) π[a]
      (Category.comp_id _))).app (finiteFourierChartKernel ℓ ψ a K))
  have hM := (congrArg (T.map Λ) e).trans mc
  have hr := hT.2.1.2 Λ fAC σ (strictRingGalois_comp_endStrictRingHom σ)
  have hx := ht.2.2 (finiteFourierChartKernel ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ)
  canon_all hx hV hr hM
  have hM' := heq_of_eq hM
  note_term key :=
    comp_intertwines_of_heq _
      (CondensedRing.baseChangeMap Λ (finiteFourierChartSpecial_galoisSquare a σ))
      (Φ₀' := finiteFourierTargetVanishingCycles ℓ ψ a K)
      (Y := finiteFourierChartVanishingCycles ℓ ψ a K)
      (Rc' := R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧))
      (act₀' := T.act Λ (finiteFourierTargetComplex ℓ ψ a K) σ
        (strictRingGalois_comp_endStrictRingHom σ))
      hx hV hr hM' rfl rfl HEq.rfl rfl HEq.rfl HEq.rfl rfl HEq.rfl
  exact_mod_proofs_defeq 300000 key

set_option maxHeartbeats 400000 in
/-- The map `T.map (comparison) ≫ t (B^nr)` into the special-fibre direct image intertwines the
actions of `σ` through the base change map of the Galois square of the special fibres. The
statement is written in the form of the hypothesis of
`finiteFourierStalkRestriction_intertwines`. -/
theorem finiteFourierExchange_intertwines {a : κ} {S : VanishingCyclesMaps ι π[a]}
    {T : VanishingCyclesMaps ι f₀} (hT : T.IsSystem)
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (σ : Gal(endGenericClosure κ/endField κ)) :
    L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map
        (X := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (Y := R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫
          t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) ≫
      (CondensedRing.baseChangeMap Λ (finiteFourierChartSpecial_galoisSquare a σ)).app
        (finiteFourierChartVanishingCycles ℓ ψ a K) ≫
      R((finiteFourierChartSpecialMap k a)_*⟦Λ⟧).map
        (X := L((strictChartSpecialGalois π[a] σ
            (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierChartVanishingCycles ℓ ψ a K))
        (Y := finiteFourierChartVanishingCycles ℓ ψ a K)
        (S.act Λ (finiteFourierChartKernel ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ)) =
      CategoryStruct.comp
        (X := L((strictChartSpecialGalois f₀ σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).obj
          (finiteFourierTargetVanishingCycles ℓ ψ a K))
        (Y := finiteFourierTargetVanishingCycles ℓ ψ a K)
        (T.act Λ (finiteFourierTargetComplex ℓ ψ a K) σ (strictRingGalois_comp_endStrictRingHom σ))
        (T.map Λ (finiteFourierTargetComparison ℓ ψ a K) ≫
          t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K))) :=
  finiteFourierExchange_intertwines_of_eq ℓ hT ht ψ K σ (finiteFourierArithmeticComparison ℓ ψ a K)
    (finiteFourierTargetComparison_eq_chartKernel ℓ ψ a K)

set_option maxHeartbeats 400000 in
/-- **Galois equivariance of the finite Fourier stalk restriction.** For a natural proper
exchange `t` along the strict finite chart and a system `T` on the identity chart of the trait,
the map induced on stalk complexes by the restriction `RΦ_{η̄}(K') ⟶ RΦ(B_K[1])_{(∞, s̄)}` built
from `t` intertwines the actions of `σ` on the stalks at `s̄` and at `(∞, s̄)`. -/
theorem finiteFourierStalkRestriction_equivariant {a : κ} {S : VanishingCyclesMaps ι π[a]}
    {T : VanishingCyclesMaps ι f₀} (hT : T.IsSystem)
    {t : ∀ K, VanishingCyclesExchangeThird ι π[a] (Category.comp_id _) Λ K}
    (ht : IsNaturalVanishingCyclesProperExchange ι π[a] (Category.comp_id _) Λ S T t)
    (ψ : AddChar k (PadicAlgCl ℓ)) (K : Dᵇc((fourierLine k).left)⟦Λ⟧)
    (σ : Gal(endGenericClosure κ/endField κ)) :
    pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K
        (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K)))) ≫
        rationalPointStalkAction Λ (finiteFourierChartVanishingCycles ℓ ψ a K)
          (S.act Λ (finiteFourierChartKernel ℓ ψ a K))
          (finiteFourierInfinityPoint k a) (finiteFourierInfinityPoint_comp k a) σ =
      rationalPointStalkAction Λ (finiteFourierTargetVanishingCycles ℓ ψ a K)
          (T.act Λ (finiteFourierTargetComplex ℓ ψ a K))
          (Spec.map (CommRingCat.ofHom (endResidue κ))) (Category.comp_id _) σ ≫
        pointComplexMap Λ (finiteFourierStalkRestriction ℓ T ψ a K
          (t (strictChartPullback Λ ι π[a] (finiteFourierChartKernel ℓ ψ a K)))) :=
  finiteFourierStalkRestriction_intertwines ℓ S T ψ K _ σ
    (finiteFourierExchange_intertwines ℓ hT ht ψ K σ)

end Langlands.Henniart.Laumon
