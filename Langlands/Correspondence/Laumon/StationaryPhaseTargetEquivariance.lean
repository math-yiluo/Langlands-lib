import Langlands.Correspondence.Laumon.DerivedBaseChangeFactorization
import Langlands.Correspondence.Laumon.SelfModelBaseChange
import Langlands.Correspondence.Laumon.StationaryPhase
import Langlands.Correspondence.Laumon.StrictChartGaloisExchange

/-!
# Equivariance of the strict Fourier target comparison

The strict target comparison is the base-change map for the square with the strict
identity chart as base, up to the realization of the shifted pushforward and the
composition isomorphisms of pullback. This description gives its equivariance.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 45000

section Abstract

variable {𝒴 𝒮 𝒮' 𝒬 𝒳 𝒳b 𝒲 : Type*} [Category 𝒴] [Category 𝒮] [Category 𝒮'] [Category 𝒬]
  [Category 𝒳] [Category 𝒳b] [Category 𝒲]
  {Fb : 𝒴 ⥤ 𝒮} {P₀ : 𝒮 ⥤ 𝒬} {V₀ : 𝒴 ⥤ 𝒬} {G₀ : 𝒴 ⥤ 𝒮'} {Le : 𝒮' ⥤ 𝒬} {Re : 𝒬 ⥤ 𝒮'}
  {Rp : 𝒳 ⥤ 𝒴} {U : 𝒳 ⥤ 𝒲} {Rq Rce : 𝒲 ⥤ 𝒮'} {Rc : 𝒲 ⥤ 𝒬}
  {Lj : 𝒳 ⥤ 𝒳b} {Lp₁ : 𝒳b ⥤ 𝒲} {D : 𝒬 ⥤ 𝒬} {A : 𝒲 ⥤ 𝒲}

/-- A composite of a restriction `r` through a base change `bcR`, the counit of `Le ⊣ Re` and
composition isomorphisms commutes with two descent maps, when the base change `bc` through the
factored vertical map is the counit composite (`hF`) and commutes with the descent maps (`hB`),
and the composition isomorphisms `ιV`, `ιU` respect descent (`hT`, `hC`). -/
theorem comp_descent_of_factored_baseChange
    (ιV : V₀ ≅ Fb ⋙ P₀) (E : V₀ ≅ G₀ ⋙ Le) (adj : Le ⊣ Re) (ρ : Rc ⋙ Re ≅ Rce)
    (ιU : U ≅ Lj ⋙ Lp₁) (bcR : Rp ⋙ G₀ ⟶ U ⋙ Rq)
    (bc : Rp ⋙ V₀ ⟶ U ⋙ Rc) (β : Rc ⋙ D ⟶ A ⋙ Rc) (εP₀ : P₀ ⋙ D ⟶ P₀)
    (εV : V₀ ⋙ D ⟶ V₀) (εU : U ⋙ A ⟶ U) (εP₁ : Lp₁ ⋙ A ⟶ Lp₁)
    {Z : 𝒴} {B : 𝒳} (m : Z ⟶ Rp.obj B) (r : G₀.obj Z ⟶ Rq.obj (U.obj B))
    (qq : Rq.obj (U.obj B) ⟶ Rce.obj (U.obj B))
    (hr : r = G₀.map m ≫ bcR.app B)
    (hF : bc.app B = E.hom.app (Rp.obj B) ≫ Le.map (bcR.app B) ≫
      Le.map qq ≫ Le.map (ρ.inv.app (U.obj B)) ≫
      adj.counit.app (Rc.obj (U.obj B)))
    (hT : D.map (ιV.hom.app Z) ≫ εP₀.app (Fb.obj Z) = εV.app Z ≫ ιV.hom.app Z)
    (hB : D.map (bc.app B) ≫ β.app (U.obj B) ≫ Rc.map (εU.app B) =
      εV.app (Rp.obj B) ≫ bc.app B)
    (hC : A.map (ιU.hom.app B) ≫ εP₁.app (Lj.obj B) =
      εU.app B ≫ ιU.hom.app B) :
    D.map (ιV.inv.app Z ≫ E.hom.app Z ≫ Le.map r ≫ Le.map qq ≫
        Le.map (ρ.inv.app (U.obj B)) ≫ adj.counit.app (Rc.obj (U.obj B)) ≫
        Rc.map (ιU.hom.app B)) ≫
        β.app (Lp₁.obj (Lj.obj B)) ≫ Rc.map (εP₁.app (Lj.obj B)) =
      εP₀.app (Fb.obj Z) ≫ ιV.inv.app Z ≫ E.hom.app Z ≫ Le.map r ≫ Le.map qq ≫
        Le.map (ρ.inv.app (U.obj B)) ≫ adj.counit.app (Rc.obj (U.obj B)) ≫
        Rc.map (ιU.hom.app B) := by
  have hbody : ιV.inv.app Z ≫ E.hom.app Z ≫ Le.map r ≫ Le.map qq ≫
        Le.map (ρ.inv.app (U.obj B)) ≫ adj.counit.app (Rc.obj (U.obj B)) ≫
        Rc.map (ιU.hom.app B) =
      ιV.inv.app Z ≫ V₀.map m ≫ bc.app B ≫
        Rc.map (ιU.hom.app B) := by
    have hn := E.hom.naturality m
    simp only [Functor.comp_map, Functor.comp_obj] at hn
    rw [hF, hr]
    simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
    rw [← reassoc_of% hn]
  have hTinv : D.map (ιV.inv.app Z) ≫ εV.app Z = εP₀.app (Fb.obj Z) ≫ ιV.inv.app Z := by
    rw [← cancel_mono (ιV.hom.app Z), Category.assoc, Category.assoc, ← hT,
      ← D.map_comp_assoc, Iso.inv_hom_id_app]
    simp
  have hm := εV.naturality m
  have hβ := β.naturality (ιU.hom.app B)
  simp only [Functor.comp_map, Functor.comp_obj] at hm hβ
  rw [hbody]
  simp only [Functor.map_comp, Category.assoc, Functor.comp_obj]
  rw [reassoc_of% hβ, ← Rc.map_comp, hC, Rc.map_comp, reassoc_of% hB, reassoc_of% hm,
    reassoc_of% hTinv]

/-- A morphism `t = F x ≫ F y ≫ z`, where `x` lands in `S₂.obj (R.obj E)`, `y` goes from
`(R ⋙ S₂).obj E` to `(S₁ ⋙ R).obj E` and `z` leaves `(R ⋙ F).obj (S₁.obj E)`, is `F m ≫ z` for a
morphism `m` into `R.obj (S₁.obj E)`. -/
theorem exists_map_comp_of_eq_map_comp_map {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂]
    [Category C₃] {S₁ : C₁ ⥤ C₁} {S₂ : C₂ ⥤ C₂} {R : C₁ ⥤ C₂} {F : C₂ ⥤ C₃} {E : C₁} {X : C₂}
    {Q : C₃} {x : X ⟶ S₂.obj (R.obj E)} {y : (R ⋙ S₂).obj E ⟶ (S₁ ⋙ R).obj E}
    {z : (R ⋙ F).obj (S₁.obj E) ⟶ Q} {t : F.obj X ⟶ Q}
    (h : t = F.map x ≫ F.map y ≫ z) : ∃ m : X ⟶ R.obj (S₁.obj E), t = F.map m ≫ z :=
  ⟨x ≫ y, by rw [h, F.map_comp, Category.assoc]⟩

/-- The chase behind `leftDerivedUpperStarComp_hom_app_respects_descent`: an isomorphism `H'`
followed by `A` agrees with `P` followed by an isomorphism `H`, when `H'` and `H` are `X` and `Y`
up to `eqToHom`, `W ≫ Y = X ≫ A` up to `eqToHom` and `P` is `W` up to `eqToHom`; the inverse
form follows. -/
theorem descent_chase {C : Type*} [Category C] {n₀ n₁ n₂ n₃ n₄ n₅ n₆ : C}
    (P : n₀ ⟶ n₂) (A : n₁ ⟶ n₃) (H' : n₀ ⟶ n₁) (H'i : n₁ ⟶ n₀) (H : n₂ ⟶ n₃) (Hi : n₃ ⟶ n₂)
    (X : n₄ ⟶ n₁) (Y : n₅ ⟶ n₃) (W : n₆ ⟶ n₅)
    (e₁ : n₀ = n₄) (e₂ : n₂ = n₅) (e₃ : n₆ = n₄) (e₄ : n₀ = n₆)
    (hH' : H' = eqToHom e₁ ≫ X) (hH : H = eqToHom e₂ ≫ Y)
    (hAssoc : W ≫ Y = eqToHom e₃ ≫ X ≫ A) (hTransport : P ≫ eqToHom e₂ = eqToHom e₄ ≫ W)
    (hH'i : H'i ≫ H' = 𝟙 _) (hHi : H ≫ Hi = 𝟙 _) :
    A ≫ Hi = H'i ≫ P := by
  subst hH' hH e₁ e₂ e₃
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hAssoc hTransport hH'i hHi
  subst hTransport
  calc A ≫ Hi = (H'i ≫ X) ≫ A ≫ Hi := by rw [hH'i, Category.id_comp]
    _ = H'i ≫ (P ≫ Y) ≫ Hi := by rw [hAssoc]; simp only [Category.assoc]
    _ = H'i ≫ P := by rw [Category.assoc, hHi, Category.comp_id]

end Abstract

section Pullback

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X Y P : Scheme.{u}} (p : P ⟶ X) (g : X ⟶ Y) {a : P ⟶ P} (h : a ≫ p = p)

/-- The pullback composition isomorphism respects descent for an endomorphism fixing the
first map of the factorization. -/
theorem leftDerivedUpperStarComp_hom_app_respects_descent (h' : a ≫ (p ≫ g) = p ≫ g)
    (N : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1}) (condensedRingObj Λ Y))) :
    L((a)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ p g).hom.app N) ≫
        (leftDerivedUpperStarCompOfEq Λ h).inv.app (L((g)^*⟦Λ⟧).obj N) =
      (leftDerivedUpperStarCompOfEq Λ h').inv.app N ≫ (leftDerivedUpperStarComp Λ p g).hom.app N := by
  exact descent_chase _ _ _ _ _ _ _ _ _ _ _ _ _
    (leftDerivedUpperStarCompOfEq_hom_app_eqToHom Λ h' N)
    (leftDerivedUpperStarCompOfEq_hom_app_eqToHom Λ h (L((g)^*⟦Λ⟧).obj N))
    (leftDerivedUpperStarComp_assoc_app Λ a p g N)
    (leftDerivedUpperStarComp_hom_app_eqToHom Λ h.symm g N)
    (Iso.inv_hom_id_app _ _) (Iso.hom_inv_id_app _ _)

end Pullback

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "p" => infiniteFourierProjection k
local notation "b" => infiniteFourierTargetTrait k
local notation "f" => fourierTraitProjection p b
local notation "ι" => endStrictRingHom k
local notation "f₀" => 𝟙 (Spec (CommRingCat.of (endRing k)))
local notation "h₀" => Category.comp_id f
local notation "c" => infiniteFourierChartMap k
local notation "e" => strictChartStructure ι f₀
local notation "q" => fourierStrictProjection p b
local notation "v" => fourierStrictTargetMap b
local notation "u" => fourierStrictSourceMap p b
local notation "p₀" => strictChartProjection ι f₀
local notation "p₁" => strictChartProjection ι f
local notation "j₁" => pullback.fst p b
local notation "v₀" => p₀ ≫ b

omit [Fintype k] in
private theorem strictIdentityFourierSquare : CommSq u c p v₀ := by
  constructor
  have h := (fourierStrictRestrictionSquare p b).w
  have hc : strictChartStructure ι f = c ≫ e := (strictChartMap_structure ι (f₂ := f₀) f h₀).symm
  rw [h, hc, Category.assoc, infiniteFourierTargetChart_comp k]

variable (ψ : AddChar k (PadicAlgCl ℓ))
  (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)

local notation "B₀" => infiniteFourierShiftedKernel ℓ ψ K
local notation "Z" => ObjectProperty.FullSubcategory.obj (Functor.obj (compactifiedArithmeticFourier ℓ ψ) K)
local notation "C" => infiniteFourierChartKernel ℓ ψ K
local notation "T" => infiniteFourierTargetComplex ℓ ψ K
local notation "Rp" => R((p)_*⟦Λ⟧)

set_option maxHeartbeats 300000 in
/-- The trait restriction map of the compactified transform is the pullback of a map to the
direct image of the shifted kernel, followed by base change. -/
private theorem exists_infiniteFourierTraitRestriction_factor :
    ∃ m : Z ⟶ (Rp).obj B₀, infiniteFourierTraitRestrictionMap ℓ ψ K =
      L((v)^*⟦Λ⟧).map m ≫ (baseChangeMap Λ (fourierStrictRestrictionSquare p b)).app B₀ := by
  have hbody := infiniteFourierTraitRestrictionMap.eq_1 ℓ ψ K
  exact (exists_map_comp_of_eq_map_comp_map hbody).elim fun m hm => ⟨m, by transport_exact hm⟩

variable (σ : Gal(endGenericClosure k/endField k))

local notation "hσ" => strictRingGalois_comp_endStrictRingHom σ
local notation "a" => strictChartGalois f σ hσ
local notation "d" => strictChartGalois f₀ σ hσ
local notation "M" => infiniteFourierTargetComparison ℓ ψ K

/-- The strict identity-chart comparison intertwines the descent map of the compactified
transform with the action on the strict direct image of the kernel. -/
def IsInfiniteFourierTargetComparisonEquivariant : Prop :=
  L((d)^*⟦Λ⟧).map M ≫ strictChartDirectImageGalois ι f h₀ σ hσ Λ C =
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app T ≫ M

omit [Fintype k] in
private theorem targetProjection_fixed : d ≫ v₀ = v₀ := by
  rw [← Category.assoc, strictChartGalois_projection σ hσ]

set_option maxHeartbeats 200000 in
/-- The strict target comparison is Galois-equivariant for the descent of the Fourier
transform and the direct-image action of the chart kernel. -/
theorem infiniteFourierTargetComparison_equivariant :
    IsInfiniteFourierTargetComparisonEquivariant ℓ ψ K σ := by
  obtain ⟨m, hr⟩ := exists_infiniteFourierTraitRestriction_factor ℓ ψ K
  have hq : q = c ≫ e := (strictChartMap_structure ι (f₂ := f₀) f h₀).symm
  have hF := baseChangeMap_factored_vertical Λ hq (infiniteFourierTargetChart_comp k)
    (fourierStrictRestrictionSquare p b) (strictIdentityFourierSquare (k := k)) B₀
  have hu := fourierStrictSourceMap_galois p b σ
  have hv := targetProjection_fixed (k := k) σ
  have hp₀ : d ≫ p₀ = p₀ := strictChartGalois_projection σ hσ
  have hp₁ : a ≫ p₁ = p₁ := strictChartGalois_projection σ hσ
  have hC := leftDerivedUpperStarComp_hom_app_respects_descent Λ p₁ j₁ hp₁ hu B₀
  have hT := leftDerivedUpperStarComp_hom_app_respects_descent Λ p₀ b hp₀ hv Z
  have hB := baseChangeMap_app_paste_of_eq Λ (strictIdentityFourierSquare (k := k))
    (strictChartGaloisSquare ι f h₀ σ hσ) hv hu (strictIdentityFourierSquare (k := k))
    (baseChangeMap Λ _) rfl B₀
  fo_have key := comp_descent_of_factored_baseChange using _, _, _, _, _, _, _, _, _, _, _, _,
    m, _, _, hr, hF, hT, hB, hC
  unfold IsInfiniteFourierTargetComparisonEquivariant strictChartDirectImageGalois
  dsimp only [infiniteFourierTargetComparison]
  transport_exact key

end Fourier

end Langlands.Henniart.Laumon
