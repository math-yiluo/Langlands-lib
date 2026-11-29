import Langlands.Correspondence.Laumon.StrictTraitBaseChange
import Langlands.Correspondence.Laumon.DerivedPullbackCoherence

/-!
# Galois compatibility of the strict chart base change

For compatible maps `ι₀ = ι₁ ∘ r` of two arithmetic bases to the strict end ring, the
identification of the strict charts commutes with the automorphisms induced by an arithmetic
Galois element `σ` on total spaces, geometric generic fibres and special fibres, and the
comparison of nearby cycles intertwines the two nearby-cycles actions of `σ`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 80000

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-- The diagram chase behind the equivariance of the nearby comparison, in one category `D`
receiving a functor `Ψ`. The morphisms stand for: `La₁m`, `act₁`, `S`, `Lbact₀`, `m` the five
arrows of the action square; `u₁ ≫ u₂`, `xγ₁ ≫ Ψ.map p₁`, `xφ ≫ Ψ.map e`, `v₁ ≫ v₂` their
factorizations; `xχ` the exchange of a composite; `cab`, `cw`, `cgc`, `ch` composition
isomorphisms; `cabinv`, `cwinv` inverses. -/
theorem action_square_chase {D E : Type*} [Category D] [Category E] (Ψ : E ⥤ D)
    {o₁ o₂ o₃ o₅ o₆ o₇ oab : D} {e₁ e₂ e₃ e₄ e₅ e₆ : E}
    {La₁m : o₁ ⟶ o₃} {act₁ : o₃ ⟶ Ψ.obj e₂} {S : o₁ ⟶ o₂} {Lbact₀ : o₂ ⟶ o₅}
    {m : o₅ ⟶ Ψ.obj e₂} {u₁ : o₁ ⟶ o₆} {u₂ : o₆ ⟶ o₃} {xγ₁ : o₃ ⟶ Ψ.obj e₁} {p₁ : e₁ ⟶ e₂}
    {xφ : o₅ ⟶ Ψ.obj e₃} {e : e₃ ⟶ e₂} {v₁ : o₂ ⟶ o₇} {v₂ : o₇ ⟶ o₅}
    {yγ₁ : o₆ ⟶ Ψ.obj e₄} {Lg₁e : e₄ ⟶ e₁} {xχ : oab ⟶ Ψ.obj e₅} {cgc : e₅ ⟶ e₄}
    {cab : oab ⟶ o₁} {ch : e₅ ⟶ e₆} {Lcp₀ : e₆ ⟶ e₃} {cw : oab ⟶ o₂} {zφ : o₇ ⟶ Ψ.obj e₆}
    {cabinv : o₁ ⟶ oab} {cwinv : o₂ ⟶ oab}
    (H1 : La₁m = u₁ ≫ u₂) (H2 : act₁ = xγ₁ ≫ Ψ.map p₁) (H3 : m = xφ ≫ Ψ.map e)
    (H4 : Lbact₀ = v₁ ≫ v₂) (N1 : u₂ ≫ xγ₁ = yγ₁ ≫ Ψ.map Lg₁e)
    (hA : xχ ≫ Ψ.map cgc = cab ≫ u₁ ≫ yγ₁) (hb : cgc ≫ Lg₁e ≫ p₁ = ch ≫ Lcp₀ ≫ e)
    (hB : xχ ≫ Ψ.map ch = cw ≫ v₁ ≫ zφ) (N2 : zφ ≫ Ψ.map Lcp₀ = v₂ ≫ xφ)
    (ha : S ≫ cwinv = cabinv) (hcab : cabinv ≫ cab = 𝟙 o₁) (hcw : cwinv ≫ cw = 𝟙 o₂) :
    La₁m ≫ act₁ = S ≫ Lbact₀ ≫ m := by
  subst H1 H2 H3 H4
  have hA' : u₁ ≫ yγ₁ = cabinv ≫ xχ ≫ Ψ.map cgc := by
    rw [hA, reassoc_of% hcab]
  have hS : S = cabinv ≫ cw := by
    rw [← ha, Category.assoc, hcw, Category.comp_id]
  have hb' : Ψ.map cgc ≫ Ψ.map Lg₁e ≫ Ψ.map p₁ = Ψ.map ch ≫ Ψ.map Lcp₀ ≫ Ψ.map e := by
    simp only [← Functor.map_comp, hb]
  rw [hS]
  simp only [Category.assoc]
  rw [reassoc_of% N1, reassoc_of% hA', hb', reassoc_of% hB, reassoc_of% N2]

end Abstract

section ChartChange

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁]
  (r : A₀ →+* A₁) {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀))
  (ι₀ : A₀ →+* endStrictRing k) (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (σ : Gal(endGenericClosure k/endField k))
  (h₀ : (strictRingGalois σ).comp ι₀ = ι₀) (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)

/-- The identification of the strict charts commutes with the automorphisms `id × σ`. -/
theorem strictChartBaseChangeIso_galois :
    strictChartGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁ ≫
        (strictChartBaseChangeIso r f ι₀ ι₁ h).hom =
      (strictChartBaseChangeIso r f ι₀ ι₁ h).hom ≫ strictChartGalois (ι := ι₀) f σ h₀ := by
  have e₀ : strictChartGalois (ι := ι₀) f σ h₀ ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom ι₀)) = pullback.fst _ _ :=
    strictChartGalois_projection (f := f) σ h₀
  have e₁ : strictChartGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁ ≫
      pullback.fst (chartBaseChangeMap r f) (Spec.map (CommRingCat.ofHom ι₁)) =
        pullback.fst _ _ :=
    strictChartGalois_projection (f := chartBaseChangeMap r f) σ h₁
  have g₀ : strictChartGalois (ι := ι₀) f σ h₀ ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom ι₀)) =
        pullback.snd _ _ ≫ strictTraitGalois σ :=
    pullback.lift_snd _ _ _
  have g₁ : strictChartGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁ ≫
      pullback.snd (chartBaseChangeMap r f) (Spec.map (CommRingCat.ofHom ι₁)) =
        pullback.snd _ _ ≫ strictTraitGalois σ :=
    pullback.lift_snd _ _ _
  have p : (strictChartBaseChangeIso r f ι₀ ι₁ h).hom ≫
      pullback.fst f (Spec.map (CommRingCat.ofHom ι₀)) =
        pullback.fst (chartBaseChangeMap r f) (Spec.map (CommRingCat.ofHom ι₁)) ≫
          chartBaseChangeProjection r f :=
    strictChartBaseChangeIso_hom_projection r f ι₀ ι₁ h
  have s : (strictChartBaseChangeIso r f ι₀ ι₁ h).hom ≫
      pullback.snd f (Spec.map (CommRingCat.ofHom ι₀)) =
        pullback.snd (chartBaseChangeMap r f) (Spec.map (CommRingCat.ofHom ι₁)) :=
    strictChartBaseChangeIso_hom_structure r f ι₀ ι₁ h
  refine pullback.hom_ext ?_ ?_
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ p).trans
      ((Category.assoc _ _ _).symm.trans ((eq_whisker e₁ _).trans (p.symm.trans
        ((whisker_eq _ e₀.symm).trans (Category.assoc _ _ _).symm)))))
  · exact (Category.assoc _ _ _).trans ((whisker_eq _ s).trans (g₁.trans
      ((eq_whisker s.symm _).trans ((Category.assoc _ _ _).trans
        ((whisker_eq _ g₀.symm).trans (Category.assoc _ _ _).symm)))))

/-- The base change on special fibres commutes with the automorphisms induced by `σ`. -/
theorem strictChartBaseChangeSpecial_galois :
    CommSq (strictChartBaseChangeSpecial r f ι₀ ι₁ h)
      (strictChartSpecialGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁)
      (strictChartSpecialGalois (ι := ι₀) f σ h₀) (strictChartBaseChangeSpecial r f ι₀ ι₁ h) := by
  have t := strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁
  constructor
  apply pullback.hom_ext
  · simp only [strictChartBaseChangeSpecial, strictChartSpecialGalois, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [t]
  · simp only [strictChartBaseChangeSpecial, strictChartSpecialGalois, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

/-- The base change on generic fibres over `K^nr` commutes with the automorphisms induced
by `σ`. -/
theorem strictChartBaseChangeStrictGeneric_galois :
    strictChartGenericGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁ ≫
        strictChartBaseChangeStrictGeneric r f ι₀ ι₁ h =
      strictChartBaseChangeStrictGeneric r f ι₀ ι₁ h ≫
        strictChartGenericGalois (ι := ι₀) f σ h₀ := by
  have t := strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁
  apply pullback.hom_ext
  · simp only [strictChartBaseChangeStrictGeneric, strictChartGenericGalois, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [t]
  · simp only [strictChartBaseChangeStrictGeneric, strictChartGenericGalois, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

/-- The base change on geometric generic fibres commutes with the automorphisms induced
by `σ`. -/
theorem strictChartBaseChangeGeneric_galois :
    traitNearbyGenericGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁ ≫
        strictChartBaseChangeGeneric r f ι₀ ι₁ h =
      strictChartBaseChangeGeneric r f ι₀ ι₁ h ≫
        traitNearbyGenericGalois (ι := ι₀) f σ h₀ := by
  have t := strictChartBaseChangeStrictGeneric_galois r f ι₀ ι₁ h σ h₀ h₁
  apply pullback.hom_ext
  · simp only [strictChartBaseChangeGeneric, traitNearbyGenericGalois, pullback.map,
      Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    rw [t]
  · simp only [strictChartBaseChangeGeneric, traitNearbyGenericGalois, pullback.map,
      Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc, Category.comp_id]

end ChartChange

section Main

open private CoefficientDerivedCategory originalInput nearbyInputComparison
  strictChartBaseChangeInputSquare from Langlands.Correspondence.Laumon.StrictTraitBaseChange

variable {k : Type u} [Field k] {A₀ A₁ : Type u} [CommRing A₀] [CommRing A₁]
  (r : A₀ →+* A₁) {X : Scheme.{u}} (f : X ⟶ Spec (.of A₀))
  (ι₀ : A₀ →+* endStrictRing k) (ι₁ : A₁ →+* endStrictRing k) (h : ι₁.comp r = ι₀)
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (B : CoefficientDerivedCategory Λ X)
  (σ : Gal(endGenericClosure k/endField k))
  (h₀ : (strictRingGalois σ).comp ι₀ = ι₀) (h₁ : (strictRingGalois σ).comp ι₁ = ι₁)

set_option hygiene false in
local notation "𝐜" => (strictChartBaseChangeIso r f ι₀ ι₁ h).hom
set_option hygiene false in
local notation "𝐛" => strictChartBaseChangeSpecial r f ι₀ ι₁ h
set_option hygiene false in
local notation "𝐟₁" => chartBaseChangeMap r f
set_option hygiene false in
local notation "𝐠₁" => strictChartGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁
set_option hygiene false in
local notation "𝐠₀" => strictChartGalois (ι := ι₀) f σ h₀
set_option hygiene false in
local notation "𝐚₁" => strictChartSpecialGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁
set_option hygiene false in
local notation "𝐚₀" => strictChartSpecialGalois (ι := ι₀) f σ h₀
set_option hygiene false in
local notation "𝛗" => strictChartBaseChangeModelHom r f ι₀ ι₁ h
set_option hygiene false in
local notation "𝛄₁" => traitNearbyModelGalois (ι := ι₁) (chartBaseChangeMap r f) σ h₁
set_option hygiene false in
local notation "𝛄₀" => traitNearbyModelGalois (ι := ι₀) f σ h₀
set_option hygiene false in
local notation "𝚿₁" => (traitNearbyModel ι₁ (chartBaseChangeMap r f)).nearbyCycles Λ
set_option hygiene false in
local notation "𝚿₀" => (traitNearbyModel ι₀ f).nearbyCycles Λ
set_option hygiene false in
local notation "𝐁₁" => chartBaseChangePullback r f Λ B
set_option hygiene false in
local notation "𝐊₀" => originalInput f ι₀ Λ B
set_option hygiene false in
local notation "𝐊₀'" => strictChartPullback Λ ι₀ f B
set_option hygiene false in
local notation "𝐊₁'" =>
  strictChartPullback Λ ι₁ (chartBaseChangeMap r f) (chartBaseChangePullback r f Λ B)
set_option hygiene false in
local notation "𝐏₀" => chartNearbyCycles Λ ι₀ f B
set_option hygiene false in
local notation "𝐞" => (strictChartBaseChangeInputIso r f ι₀ ι₁ h Λ B).hom
set_option hygiene false in
local notation "𝐩₀" =>
  (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection (f := f) σ h₀)).inv.app B
set_option hygiene false in
local notation "𝐩₁" =>
  (leftDerivedUpperStarCompOfEq Λ
    (strictChartGalois_projection (f := chartBaseChangeMap r f) σ h₁)).inv.app
      (chartBaseChangePullback r f Λ B)
set_option hygiene false in
local notation "𝐬" => strictChartBaseChangeSpecial_galois r f ι₀ ι₁ h σ h₀ h₁
set_option hygiene false in
local notation "𝐭" => (strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁).symm

set_option maxHeartbeats 400000 in
/-- **Galois compatibility of the strict chart base change.** The identification of the
strict charts, its restriction to geometric generic fibres and the nearby comparison
intertwine the automorphisms and nearby-cycles actions induced by `σ`. -/
theorem strictChartBaseChangeGaloisCompatibility_proof :
    StrictChartBaseChangeGaloisCompatibility r f ι₀ ι₁ h Λ B σ h₀ h₁ := by
  have H3 : strictChartBaseChangeNearby r f ι₀ ι₁ h Λ B =
      (𝛗.pullbackExchange Λ).app 𝐊₀ ≫ 𝚿₁.map 𝐞 := by
    unfold strictChartBaseChangeNearby nearbyInputComparison
    rfl
  have H1 : L((𝐚₁)^*⟦Λ⟧).map (strictChartBaseChangeNearby r f ι₀ ι₁ h Λ B) =
      L((𝐚₁)^*⟦Λ⟧).map ((𝛗.pullbackExchange Λ).app 𝐊₀) ≫ L((𝐚₁)^*⟦Λ⟧).map (𝚿₁.map 𝐞) :=
    (congrArg L((𝐚₁)^*⟦Λ⟧).map H3).trans (Functor.map_comp _ _ _)
  have H2 : nearbyCyclesAction (ι := ι₁) Λ 𝐟₁ 𝐁₁ σ h₁ =
      (𝛄₁.pullbackExchange Λ).app 𝐊₁' ≫ 𝚿₁.map 𝐩₁ := by
    unfold nearbyCyclesAction
    rfl
  have H4' : nearbyCyclesAction (ι := ι₀) Λ f B σ h₀ =
      (𝛄₀.pullbackExchange Λ).app 𝐊₀' ≫ 𝚿₀.map 𝐩₀ := by
    unfold nearbyCyclesAction
    rfl
  have H4 : L((𝐛)^*⟦Λ⟧).map (nearbyCyclesAction (ι := ι₀) Λ f B σ h₀) =
      L((𝐛)^*⟦Λ⟧).map ((𝛄₀.pullbackExchange Λ).app 𝐊₀') ≫ L((𝐛)^*⟦Λ⟧).map (𝚿₀.map 𝐩₀) :=
    (congrArg L((𝐛)^*⟦Λ⟧).map H4').trans (Functor.map_comp _ _ _)
  have N1 : L((𝐚₁)^*⟦Λ⟧).map (𝚿₁.map 𝐞) ≫ (𝛄₁.pullbackExchange Λ).app 𝐊₁' =
      (𝛄₁.pullbackExchange Λ).app (L((𝐜)^*⟦Λ⟧).obj 𝐊₀) ≫ 𝚿₁.map (L((𝐠₁)^*⟦Λ⟧).map 𝐞) :=
    Eq.trans (eq_whisker (Functor.comp_map 𝚿₁ L((𝐚₁)^*⟦Λ⟧) 𝐞).symm _)
      (Eq.trans (@NatTrans.naturality _ _ _ _ _ _ (𝛄₁.pullbackExchange Λ)
          (L((𝐜)^*⟦Λ⟧).obj 𝐊₀) 𝐊₁' 𝐞)
        (whisker_eq _ (Functor.comp_map L((𝐠₁)^*⟦Λ⟧) 𝚿₁ 𝐞)))
  have N2 : (𝛗.pullbackExchange Λ).app (L((𝐠₀)^*⟦Λ⟧).obj 𝐊₀) ≫ 𝚿₁.map (L((𝐜)^*⟦Λ⟧).map 𝐩₀) =
      L((𝐛)^*⟦Λ⟧).map (𝚿₀.map 𝐩₀) ≫ (𝛗.pullbackExchange Λ).app 𝐊₀ :=
    Eq.symm (Eq.trans (eq_whisker (Functor.comp_map 𝚿₀ L((𝐛)^*⟦Λ⟧) 𝐩₀).symm _)
      (Eq.trans (@NatTrans.naturality _ _ _ _ _ _ (𝛗.pullbackExchange Λ)
          (L((𝐠₀)^*⟦Λ⟧).obj 𝐊₀) 𝐊₀ 𝐩₀)
        (whisker_eq _ (Functor.comp_map L((𝐜)^*⟦Λ⟧) 𝚿₁ 𝐩₀))))
  have hA : ((𝛄₁.comp 𝛗).pullbackExchange Λ).app 𝐊₀ ≫
        𝚿₁.map ((leftDerivedUpperStarComp Λ 𝐠₁ 𝐜).hom.app 𝐊₀) =
      (leftDerivedUpperStarComp Λ 𝐚₁ 𝐛).hom.app 𝐏₀ ≫
        L((𝐚₁)^*⟦Λ⟧).map ((𝛗.pullbackExchange Λ).app 𝐊₀) ≫
          (𝛄₁.pullbackExchange Λ).app (L((𝐜)^*⟦Λ⟧).obj 𝐊₀) :=
    comp_eq_comp_comp_of_heq (NearbyCyclesModel.Hom.pullbackExchange_comp_app Λ 𝛄₁ 𝛗 𝐊₀)
      rfl rfl rfl rfl rfl HEq.rfl HEq.rfl (natTrans_app_heq_of_eq _ rfl) HEq.rfl
      (natTrans_app_heq_of_eq _ rfl)
  have htot : 𝛗.total ≫ 𝛄₀.total = (𝛄₁.comp 𝛗).total := 𝐭
  have hgen : 𝛗.generic ≫ 𝛄₀.generic = (𝛄₁.comp 𝛗).generic :=
    (strictChartBaseChangeGeneric_galois r f ι₀ ι₁ h σ h₀ h₁).symm
  have hB : ((𝛄₁.comp 𝛗).pullbackExchange Λ).app 𝐊₀ ≫
        𝚿₁.map ((leftDerivedUpperStarCompOfEq Λ 𝐭).hom.app 𝐊₀) =
      (leftDerivedUpperStarCompOfEq Λ 𝐬.w).hom.app 𝐏₀ ≫
        L((𝐛)^*⟦Λ⟧).map ((𝛄₀.pullbackExchange Λ).app 𝐊₀') ≫
          (𝛗.pullbackExchange Λ).app (L((𝐠₀)^*⟦Λ⟧).obj 𝐊₀) :=
    comp_eq_comp_comp_of_heq
      (NearbyCyclesModel.Hom.pullbackExchange_comp_app_of_eq Λ 𝛗 𝛄₀ (𝛄₁.comp 𝛗) 𝐭 𝐬.w
        htot hgen 𝐊₀)
      rfl rfl rfl rfl rfl HEq.rfl HEq.rfl (natTrans_app_heq_of_eq _ rfl)
      (functor_map_app_heq_of_eq _ _ rfl) (natTrans_app_heq_of_eq _ rfl)
  have he : (pullbackSquareComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)).hom.app B =
      𝐞 :=
    (Iso.app_hom _ _).symm
  have hb : (leftDerivedUpperStarComp Λ 𝐠₁ 𝐜).hom.app 𝐊₀ ≫ L((𝐠₁)^*⟦Λ⟧).map 𝐞 ≫ 𝐩₁ =
      (leftDerivedUpperStarCompOfEq Λ 𝐭).hom.app 𝐊₀ ≫ L((𝐜)^*⟦Λ⟧).map 𝐩₀ ≫ 𝐞 :=
    comp_comp_eq_comp_comp_of_heq
      (compOfEq_inputComparison Λ (strictChartBaseChangeInputSquare r f ι₀ ι₁ h)
        (strictChartBaseChangeInputSquare r f ι₀ ι₁ h) 𝐭
        (strictChartGalois_projection (f := chartBaseChangeMap r f) σ h₁)
        (strictChartGalois_projection (f := f) σ h₀) B)
      rfl rfl rfl rfl rfl rfl (natTrans_app_heq_of_eq _ rfl) (functor_map_heq_of_eq _ he)
      (natTrans_app_heq_of_eq _ rfl) (natTrans_app_heq_of_eq _ rfl) HEq.rfl (heq_of_eq he)
  have ha : (pullbackSquareComparison Λ 𝐬).hom.app 𝐏₀ ≫
      (leftDerivedUpperStarCompOfEq Λ 𝐬.w).inv.app 𝐏₀ =
        (leftDerivedUpperStarComp Λ 𝐚₁ 𝐛).inv.app 𝐏₀ :=
    pullbackSquareComparison_hom_app_comp_compOfEq_inv Λ 𝐬 𝐬.w 𝐏₀
  have hcab : (leftDerivedUpperStarComp Λ 𝐚₁ 𝐛).inv.app 𝐏₀ ≫
      (leftDerivedUpperStarComp Λ 𝐚₁ 𝐛).hom.app 𝐏₀ = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  have hcw : (leftDerivedUpperStarCompOfEq Λ 𝐬.w).inv.app 𝐏₀ ≫
      (leftDerivedUpperStarCompOfEq Λ 𝐬.w).hom.app 𝐏₀ = 𝟙 _ :=
    Iso.inv_hom_id_app _ _
  unfold StrictChartBaseChangeGaloisCompatibility
  exact ⟨strictChartBaseChangeIso_galois r f ι₀ ι₁ h σ h₀ h₁,
    strictChartBaseChangeGeneric_galois r f ι₀ ι₁ h σ h₀ h₁,
    Exists.intro 𝐬 (action_square_chase 𝚿₁ H1 H2 H3 H4 N1 hA hb hB N2 ha hcab hcw)⟩

end Main

end Langlands.Henniart.Laumon
