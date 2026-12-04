import Langlands.Correspondence.Laumon.LocalFourierBaseChange
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Correspondence.Laumon.NearbyCycleCoefficientsProof
import Langlands.Correspondence.Laumon.ChartSpecializationTwist
import WeilConjectures.SixFunctors.NearbyCycles.ExchangeCoherence
import WeilConjectures.SixFunctors.NearbyCycles.KunnethCoefficientChange
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.MonoidalCompDerived
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure
import Langlands.Tactic.GeneralizeUnchecked

/-!
# Twisting nearby cycles on charts over the end trait by a base complex: lemmas

Lemmas for `Langlands.Correspondence.Laumon.NearbyBaseLineTensorProof`.

* The section `Abstract` holds identities of morphisms in arbitrary (monoidal) categories.
* The section `Cores` holds the three squares of `IsNearbyBaseLineTwist` and
  `IsNearbyBaseLineTwistCoefficient` (specialization, arithmetic action, coefficient change)
  with every functor, object and morphism a variable and every needed identity a hypothesis:
  `nearbyBaseLineTwist_specialization_core`, `nearbyBaseLineTwist_action_core` and
  `nearbyBaseLineTwist_coefficient_core`.
* The section `Chart` identifies the specialization map of the chart with the specialization
  map of the identity twist, proves that it is compatible with the tensor products, records the
  monoidality of the composition isomorphisms of derived pullbacks, and unfolds the arithmetic
  actions `nearbyCyclesAction` and `specialFibreAction`.
* The section `BaseLine` identifies `strictBaseLineTensorIso` with the oplax tensor comparison
  of the pullback to the strict chart.
* The section `Dualizable` proves that the pullback of a dualizable `W₀` to the strict chart is
  dualizable, and that the extension of scalars `T_a W₀` of a dualizable `W₀` is dualizable.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic in
/-- `generalize_closed_app c => x hx` replaces the first closed application `t` of the constant
`c` occurring in the goal by a new variable `x`, adding the hypothesis `hx : t = x`; the proof
term is `(fun key => key t rfl) p`, so that the kernel checks the rest with `x` in place of `t`.
-/
local elab "generalize_closed_app " c:ident " => " x:ident hx:ident : tactic => withMainContext do
  let declName ← realizeGlobalConstNoOverloadWithInfo c
  let g ← getMainGoal
  let tag ← g.getTag
  let tgt := (← instantiateMVars (← g.getType)).headBeta
  let some t := tgt.find? (fun e => e.isAppOf declName && !e.hasLooseBVars)
    | throwError "generalize_closed_app: no closed application of {declName} in the goal"
  let α ← inferType t
  let keyTy ← withLocalDeclD x.getId α fun xv => do
    let tgt' := tgt.replace (fun e => if e == t then some xv else none)
    withLocalDeclD hx.getId (← mkEq t xv) fun hxv => mkForallFVars #[xv, hxv] tgt'
  let gNew ← mkFreshExprSyntheticOpaqueMVar keyTy tag
  let key := Expr.lam `key keyTy (mkApp2 (.bvar 0) t (← mkEqRefl t)) .default
  g.assign (mkApp key gNew)
  let (_, g') ← gNew.mvarId!.introN 2 [x.getId, hx.getId]
  replaceMainGoal [g']

namespace Langlands.Henniart.Laumon

section Abstract

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- If `d ≫ (eA ⊗ eB) = e ≫ d₁ ≫ d₂` for isomorphisms `e`, `eA`, `eB`, then
`d₁ ≫ d₂ ≫ (eA⁻¹ ⊗ eB⁻¹) = e⁻¹ ≫ d`. -/
theorem comp_tensorHom_inv_eq_inv_comp_aux {X X' A A' B B' : C} (e : X ≅ X') (eA : A ≅ A')
    (eB : B ≅ B') (d : X ⟶ A ⊗ B) {Y : C} (d₁ : X' ⟶ Y) (d₂ : Y ⟶ A' ⊗ B')
    (H : d ≫ (eA.hom ⊗ₘ eB.hom) = e.hom ≫ d₁ ≫ d₂) :
    d₁ ≫ d₂ ≫ (eA.inv ⊗ₘ eB.inv) = e.inv ≫ d := by
  rw [← cancel_epi e.hom, e.hom_inv_id_assoc, ← reassoc_of% H]
  simp

omit [MonoidalCategory C] in
/-- `I(u) = I(u ≫ R(e))` when `e` is an identity. -/
theorem map_eq_map_comp_map_of_eq_id_aux {E D' : Type*} [Category E] [Category D'] (I : C ⥤ E)
    (R : D' ⥤ C) {Y : C} {Z : D'} (u : Y ⟶ R.obj Z) (e : Z ⟶ Z) (he : e = 𝟙 Z) :
    I.map u = I.map (u ≫ R.map e) := by
  rw [he, R.map_id, Category.comp_id]

omit [MonoidalCategory C] in
/-- `m ≫ s = r` from `s = s'` and `m ≫ s' = r`. -/
theorem comp_eq_of_eq_of_comp_eq_aux {X Y Z : C} (m : X ⟶ Y) (s s' : Y ⟶ Z) (r : X ⟶ Z)
    (hs : s = s') (h : m ≫ s' = r) : m ≫ s = r := hs ▸ h

/-- The identification `F(X ⊗ Y) ≅ F X ⊗ F Y ≅ F(X ⊗ Y)` through the identity of `F X ⊗ F Y` has
identity inverse. -/
theorem μIso_symm_trans_refl_tensor_trans_μIso_inv_aux (F : C ⥤ D) [F.Monoidal] (X Y : C) :
    ((Functor.Monoidal.μIso F X Y).symm ≪≫ (Iso.refl (F.obj X) ⊗ᵢ Iso.refl (F.obj Y)) ≪≫
      Functor.Monoidal.μIso F X Y).inv = 𝟙 _ := by
  simp

end Abstract

section Cores

variable {C D : Type*} {instC : Category C} {instD : Category D} {monD : MonoidalCategory D}

/-- The specialization square of a twist, with all maps as variables. -/
theorem nearbyBaseLineTwist_specialization_core (Ψ I : C ⥤ D) {Y₀ AW A W : C} (τ : Y₀ ≅ AW)
    (tw : Ψ.obj AW ≅ Ψ.obj A ⊗ I.obj W) (θ : Ψ.obj Y₀ ≅ Ψ.obj A ⊗ I.obj W)
    (n₀ sp₀ : I.obj Y₀ ⟶ Ψ.obj Y₀) (nA spA : I.obj A ⟶ Ψ.obj A) (spAW : I.obj AW ⟶ Ψ.obj AW)
    (spW σ : I.obj W ⟶ Ψ.obj W) (tm : Ψ.obj A ⊗ Ψ.obj W ⟶ Ψ.obj AW)
    (e : I.obj A ⊗ I.obj W ≅ I.obj AW) (m : I.obj A ⊗ I.obj W ⟶ I.obj AW)
    (hsp : sp₀ ≫ Ψ.map τ.hom = I.map τ.hom ≫ spAW) (hσ : spW = σ)
    (htm : m ≫ spAW = (spA ⊗ₘ spW) ≫ tm) (htw : tw.inv = Ψ.obj A ◁ σ ≫ tm)
    (hθ : θ = Ψ.mapIso τ ≪≫ tw) (hn₀ : n₀ = sp₀) (hnA : nA = spA) (hm : e.hom = m) :
    n₀ ≫ θ.hom = I.map τ.hom ≫ e.inv ≫ (nA ▷ I.obj W) := by
  subst hθ hn₀ hnA hσ hm
  rw [Iso.trans_hom, Functor.mapIso_hom, reassoc_of% hsp]
  congr 1
  rw [← Iso.eq_comp_inv, htw, Category.assoc, ← Category.assoc (_ ▷ _),
    ← MonoidalCategory.tensorHom_def, ← htm, e.inv_hom_id_assoc]

/-- The action square of a twist, with all maps as variables. -/
theorem nearbyBaseLineTwist_action_core (Ψ I : C ⥤ D) (G : C ⥤ C) (S : D ⥤ D)
    {Y₀ AW A W GAGW : C} (τ : Y₀ ≅ AW) (tw : Ψ.obj AW ≅ Ψ.obj A ⊗ I.obj W)
    (θ : Ψ.obj Y₀ ≅ Ψ.obj A ⊗ I.obj W) (ex : Ψ ⋙ S ⟶ G ⋙ Ψ)
    (tm : Ψ.obj A ⊗ Ψ.obj W ⟶ Ψ.obj AW)
    (tmG : Ψ.obj (G.obj A) ⊗ Ψ.obj (G.obj W) ⟶ Ψ.obj GAGW)
    (δG : G.obj AW ⟶ GAGW) (cAW : GAGW ⟶ AW) (dP : Y₀ ⟶ AW)
    (dS : S.obj (Ψ.obj A ⊗ Ψ.obj W) ⟶ S.obj (Ψ.obj A) ⊗ S.obj (Ψ.obj W))
    (eS : S.obj (Ψ.obj A) ⊗ S.obj (I.obj W) ≅ S.obj (Ψ.obj A ⊗ I.obj W))
    (cY : G.obj Y₀ ⟶ Y₀) (cA : G.obj A ⟶ A) (cW : G.obj W ⟶ W)
    (tsp nK spW : I.obj W ⟶ Ψ.obj W) (q : S.obj (I.obj W) ⟶ I.obj (G.obj W))
    (actW : S.obj (Ψ.obj W) ⟶ Ψ.obj W) (aW : S.obj (I.obj W) ⟶ I.obj W)
    (aA : S.obj (Ψ.obj A) ⟶ Ψ.obj A) (aY : S.obj (Ψ.obj Y₀) ⟶ Ψ.obj Y₀)
    (hexn : (Ψ ⋙ S).map τ.hom ≫ ex.app AW = ex.app Y₀ ≫ (G ⋙ Ψ).map τ.hom)
    (hex : S.map tm ≫ ex.app AW ≫ Ψ.map δG = dS ≫ (ex.app A ⊗ₘ ex.app W) ≫ tmG)
    (htmn : (Ψ.map cA ⊗ₘ Ψ.map cW) ≫ tm = tmG ≫ Ψ.map cAW)
    (hc : G.map dP ≫ δG ≫ cAW = cY ≫ dP) (hτ : τ.hom = dP)
    (dS' : S.obj (Ψ.obj A ⊗ I.obj W) ⟶ S.obj (Ψ.obj A) ⊗ S.obj (I.obj W)) (heS : eS.inv = dS')
    (hδn : dS' ≫ S.obj (Ψ.obj A) ◁ S.map tsp = S.map (Ψ.obj A ◁ tsp) ≫ dS)
    (hlib : S.map nK ≫ actW = q ≫ I.map cW ≫ nK) (hnK : nK = spW) (hσ : spW = tsp)
    (hactW : actW = ex.app W ≫ Ψ.map cW) (haW : aW = q ≫ I.map cW)
    (htw : tw.inv = Ψ.obj A ◁ tsp ≫ tm) (hθ : θ = Ψ.mapIso τ ≪≫ tw)
    (haA : aA = ex.app A ≫ Ψ.map cA) (haY : aY = ex.app Y₀ ≫ Ψ.map cY) :
    S.map θ.hom ≫ eS.inv ≫ (aA ⊗ₘ aW) = aY ≫ θ.hom := by
  subst hθ haA haY hσ hnK hactW haW hτ heS
  have key : eS.inv ≫ ((ex.app A ≫ Ψ.map cA) ⊗ₘ (q ≫ I.map cW)) ≫ tw.inv =
      S.map tw.inv ≫ ex.app AW ≫ Ψ.map (δG ≫ cAW) := by
    rw [htw, S.map_comp, Category.assoc, Ψ.map_comp, reassoc_of% hex, ← htmn,
      ← reassoc_of% hδn]
    congr 1
    simp only [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    simp only [Category.assoc, ← hlib]
  rw [← cancel_mono tw.inv]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Functor.map_comp]
  rw [key, ← S.map_comp_assoc tw.hom, tw.hom_inv_id, S.map_id, Category.id_comp]
  simp only [Functor.comp_map] at hexn
  rw [reassoc_of% hexn, ← Ψ.map_comp, ← Ψ.map_comp, hc, Ψ.map_comp]

/-- `f ⊗ s = (f ⊗ g) ≫ w` when `s = g ≫ h` and `w = A' ◁ h`. -/
theorem tensorHom_eq_tensorHom_comp_of_whiskerLeft_aux {E : Type*} [Category E]
    [MonoidalCategory E] {A A' B B' B'' : E} (f : A ⟶ A') (g : B ⟶ B') (h : B' ⟶ B'')
    (s : B ⟶ B'') (w : A' ⊗ B' ⟶ A' ⊗ B'') (hs : s = g ≫ h) (hw : w = A' ◁ h) :
    f ⊗ₘ s = (f ⊗ₘ g) ≫ w := by
  subst hs hw
  rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]

/-- The coefficient square of a twist, with all maps as variables. -/
theorem nearbyBaseLineTwist_coefficient_core {C' E' D' : Type*} {instC' : Category C'}
    {instE' : Category E'} {instD' : Category D'} {monD' : MonoidalCategory D'}
    (Ψ I : C ⥤ D) (Ψ' I' : C' ⥤ D') (TS : D ⥤ D') (Tx : C ⥤ C') (P' : E' ⥤ C')
    {Y₀ A W AW : C} {A' W' AW' AK TAW : C'} {Z₀ Z₁ Z₂ : E'}
    (τ : Y₀ ≅ AW) (tw : Ψ.obj AW ≅ Ψ.obj A ⊗ I.obj W) (θ : Ψ.obj Y₀ ≅ Ψ.obj A ⊗ I.obj W)
    (τ' : P'.obj Z₁ ≅ AW') (tw' : Ψ'.obj AW' ≅ Ψ'.obj A' ⊗ I'.obj W')
    (θ' : Ψ'.obj (P'.obj Z₁) ≅ Ψ'.obj A' ⊗ I'.obj W')
    (tsp spW : I.obj W ⟶ Ψ.obj W) (tm : Ψ.obj A ⊗ Ψ.obj W ⟶ Ψ.obj AW)
    (tsp' spW' : I'.obj W' ⟶ Ψ'.obj W') (tm' : Ψ'.obj A' ⊗ Ψ'.obj W' ⟶ Ψ'.obj AW')
    (mS : TS.obj (Ψ.obj A ⊗ I.obj W) ⟶ TS.obj (Ψ.obj A) ⊗ TS.obj (I.obj W))
    (mS₂ : TS.obj (Ψ.obj A ⊗ Ψ.obj W) ⟶ TS.obj (Ψ.obj A) ⊗ TS.obj (Ψ.obj W))
    (ncmB : TS.obj (Ψ.obj A) ⟶ Ψ'.obj A') (cmA : TS.obj (Ψ.obj A) ⟶ Ψ'.obj (Tx.obj A))
    (PpB : Tx.obj A ⟶ A')
    (ncmY : TS.obj (Ψ.obj Y₀) ⟶ Ψ'.obj (P'.obj Z₀))
    (cmY : TS.obj (Ψ.obj Y₀) ⟶ Ψ'.obj (Tx.obj Y₀)) (PpY : Tx.obj Y₀ ⟶ P'.obj Z₀)
    (sbci : TS.obj (I.obj W) ≅ I'.obj W') (PiW : TS.obj (I.obj W) ⟶ I'.obj (Tx.obj W))
    (sbli : Tx.obj W ⟶ W')
    (biciH : Z₀ ⟶ Z₁) (mX : Z₀ ⟶ Z₂) (wζ : Z₂ ⟶ Z₁)
    (cmAW : TS.obj (Ψ.obj AW) ⟶ Ψ'.obj (Tx.obj AW)) (cmW : TS.obj (Ψ.obj W) ⟶ Ψ'.obj (Tx.obj W))
    (ΦAW : TS.obj (Ψ.obj AW) ⟶ Ψ'.obj (Tx.obj AW)) (ΦA : TS.obj (Ψ.obj A) ⟶ Ψ'.obj (Tx.obj A))
    (ΦW : TS.obj (Ψ.obj W) ⟶ Ψ'.obj (Tx.obj W))
    (mx : Tx.obj AW ⟶ TAW) (tmT : Ψ'.obj (Tx.obj A) ⊗ Ψ'.obj (Tx.obj W) ⟶ Ψ'.obj TAW)
    (ppS : TAW ⟶ AW') (ppK : TAW ⟶ AK) (wPζ : AK ⟶ AW')
    (μP' : AK ⟶ P'.obj Z₂) (δP'₂ : P'.obj Z₂ ⟶ AK) (δP'₁ : P'.obj Z₁ ⟶ AW')
    (δP : Y₀ ⟶ AW) (μP : AW ⟶ Y₀) (spTW : I'.obj (Tx.obj W) ⟶ Ψ'.obj (Tx.obj W))
    (hθ : θ = Ψ.mapIso τ ≪≫ tw) (hθ' : θ' = Ψ'.mapIso τ' ≪≫ tw')
    (htw : tw.inv = Ψ.obj A ◁ tsp ≫ tm) (htw' : tw'.inv = Ψ'.obj A' ◁ tsp' ≫ tm')
    (hσ : spW = tsp) (hσ' : spW' = tsp')
    (hncmB : ncmB = cmA ≫ Ψ'.map PpB) (hncmY : ncmY = cmY ≫ Ψ'.map PpY)
    (hsbci : sbci.hom = PiW ≫ I'.map sbli) (hbici : biciH = mX ≫ wζ)
    (hτ : τ.hom = δP) (hτ' : τ'.hom = δP'₁)
    (hcm : TS.map (Ψ.map τ.hom) ≫ cmAW = cmY ≫ Ψ'.map (Tx.map τ.hom))
    (hkun : TS.map tm ≫ ΦAW ≫ Ψ'.map mx = mS₂ ≫ (ΦA ⊗ₘ ΦW) ≫ tmT)
    (hΦAW : ΦAW = cmAW) (hΦA : ΦA = cmA) (hΦW : ΦW = cmW)
    (hmS : TS.map (𝟙 (Ψ.obj A) ⊗ₘ tsp) ≫ mS₂ = mS ≫ (TS.map (𝟙 (Ψ.obj A)) ⊗ₘ TS.map tsp))
    (htm' : (Ψ'.map PpB ⊗ₘ Ψ'.map sbli) ≫ tm' = tmT ≫ Ψ'.map ppS)
    (hsp' : spTW ≫ Ψ'.map sbli = I'.map sbli ≫ spW')
    (hspc : TS.map spW ≫ cmW = PiW ≫ spTW)
    (hPμ : mx ≫ ppK ≫ μP' = Tx.map μP ≫ PpY ≫ P'.map mX)
    (hδμP : δP ≫ μP = 𝟙 Y₀) (hμδP' : μP' ≫ δP'₂ = 𝟙 AK)
    (hδn' : P'.map wζ ≫ δP'₁ = δP'₂ ≫ wPζ) (hpp : ppS = ppK ≫ wPζ) :
    TS.map θ.hom ≫ mS ≫ (ncmB ⊗ₘ sbci.hom) = ncmY ≫ Ψ'.map (P'.map biciH) ≫ θ'.hom := by
  subst hθ hθ' hncmB hncmY hσ hσ'
  rw [hΦAW, hΦA, hΦW] at hkun
  have h₁ : Tx.map δP ≫ mx ≫ ppK = PpY ≫ P'.map mX ≫ δP'₂ := by
    have h := congrArg (fun t => Tx.map δP ≫ t ≫ δP'₂) hPμ
    simp only [Category.assoc, hμδP', Category.comp_id] at h
    rw [h, ← Tx.map_comp_assoc, hδμP, Tx.map_id, Category.id_comp]
  have inner : Tx.map τ.hom ≫ mx ≫ ppS = PpY ≫ P'.map biciH ≫ τ'.hom := by
    rw [hτ, hτ', hbici, P'.map_comp, Category.assoc, hδn', hpp, reassoc_of% h₁]
  have key : mS ≫ ((cmA ≫ Ψ'.map PpB) ⊗ₘ sbci.hom) ≫ tw'.inv =
      TS.map tw.inv ≫ cmAW ≫ Ψ'.map (mx ≫ ppS) := by
    rw [htw', htw, hsbci, TS.map_comp, Category.assoc, Ψ'.map_comp, reassoc_of% hkun, ← htm']
    rw [TS.map_id, id_tensorHom, id_tensorHom] at hmS
    rw [reassoc_of% hmS]
    congr 1
    simp only [← id_tensorHom, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id]
    simp only [Category.assoc, hsp', reassoc_of% hspc]
  rw [← cancel_mono tw'.inv]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Functor.map_comp]
  rw [key, ← TS.map_comp_assoc tw.hom, tw.hom_inv_id, TS.map_id, Category.id_comp,
    reassoc_of% hcm, ← Ψ'.map_comp, inner, Ψ'.map_comp, Ψ'.map_comp]

end Cores

section Chart

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- On the chart, specialization is the specialization map of every identification
`e : Lε^* K ≅ Lj^* K` whose inverse is the identity (`ε = j` for the trait model). -/
theorem chartSpecialization_eq_twistSpecializationMap_of_inv
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f))))
    (e : L(((traitNearbyModel ι f).ε)^*⟦Λ⟧).obj K ≅ L(((traitNearbyModel ι f).j)^*⟦Λ⟧).obj K)
    (he : e.inv = 𝟙 _) :
    chartSpecialization Λ f K = (traitNearbyModel ι f).twistSpecializationMap Λ e := by
  rw [chartSpecialization_eq]
  exact map_eq_map_comp_map_of_eq_id_aux _ _ _ _ he

/-- On the chart, specialization is the specialization map of the identity identification
`Lε^* K = Lj^* K` (`ε = j` for the trait model). -/
theorem chartSpecialization_eq_twistSpecializationMap
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartSpecialization Λ f K = (traitNearbyModel ι f).twistSpecializationMap Λ (Iso.refl _) :=
  chartSpecialization_eq_twistSpecializationMap_of_inv Λ f K _ rfl

/-- Specialization on the chart is compatible with the tensor products: the lax tensor map of
`Li^*` followed by specialization of `K ⊗ K'` is the tensor product of the specializations
followed by the lax tensor map of the nearby cycles. -/
theorem μ_comp_chartSpecialization_tensor
    (K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    Functor.LaxMonoidal.μ L(((traitNearbyModel ι f).i)^*⟦Λ⟧) K K' ≫
        chartSpecialization Λ f (K ⊗ K') =
      (chartSpecialization Λ f K ⊗ₘ chartSpecialization Λ f K') ≫
        (traitNearbyModel ι f).tensorMap Λ K K' := by
  have h := tensorMap_twistSpecializationMap Λ (traitNearbyModel ι f) (A := K) (B := K')
    (WA := K) (WB := K') (Iso.refl _) (Iso.refl _)
  rw [← chartSpecialization_eq_twistSpecializationMap,
    ← chartSpecialization_eq_twistSpecializationMap] at h
  exact comp_eq_of_eq_of_comp_eq_aux _ _ _ _
    (chartSpecialization_eq_twistSpecializationMap_of_inv Λ f (K ⊗ K') _
      (μIso_symm_trans_refl_tensor_trans_μIso_inv_aux L(((traitNearbyModel ι f).j)^*⟦Λ⟧) K K')) h

/-- The composition isomorphism `L(gp)^* ≅ Lp^* ⋙ Lg^*` of a factorization `g ≫ p = gp`
(`g : Y ⟶ Z`, `p : Z ⟶ W`; on a complex on `W` the functor `Lp^*` is applied first) is
monoidal: `Lg^*` of the tensor comparison of `Lp^*`, followed by the tensor comparison of `Lg^*`
and the inverse composition isomorphisms, is the inverse composition isomorphism followed by the
tensor comparison of `L(gp)^*`. -/
theorem map_δ_comp_δ_comp_compOfEq_inv {Y Z W : Scheme.{u}} (g : Y ⟶ Z) (p : Z ⟶ W)
    {gp : Y ⟶ W} (h : g ≫ p = gp)
    (B K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W))) :
    L((g)^*⟦Λ⟧).map (Functor.OplaxMonoidal.δ L((p)^*⟦Λ⟧) B K) ≫
        Functor.OplaxMonoidal.δ L((g)^*⟦Λ⟧) _ _ ≫
        ((leftDerivedUpperStarCompOfEq Λ h).inv.app B ⊗ₘ
          (leftDerivedUpperStarCompOfEq Λ h).inv.app K) =
      (leftDerivedUpperStarCompOfEq Λ h).inv.app (B ⊗ K) ≫
        Functor.OplaxMonoidal.δ L((gp)^*⟦Λ⟧) B K := by
  subst h
  exact comp_tensorHom_inv_eq_inv_comp_aux ((leftDerivedUpperStarComp Λ g p).app (B ⊗ K))
    ((leftDerivedUpperStarComp Λ g p).app B) ((leftDerivedUpperStarComp Λ g p).app K) _ _ _
    (leftDerivedUpperStarTensor_comp Λ g p B K)

/-- The action of `σ` on the nearby cycles of the chart is the pullback exchange of the Galois
morphism of models followed by the nearby cycles of the inverse composition isomorphism. -/
theorem nearbyCyclesAction_eq_comp
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    nearbyCyclesAction Λ f B σ hσ =
      ((traitNearbyModelGalois f σ hσ).pullbackExchange Λ).app (strictChartPullback Λ ι f B) ≫
        ((traitNearbyModel ι f).nearbyCycles Λ).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) :=
  rfl

/-- The action of `σ` on the special fibre of the chart is the comparison of the square of
special fibres followed by `Li^*` of the inverse composition isomorphism. -/
theorem specialFibreAction_eq_comp
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι) :
    specialFibreAction Λ f B σ hσ =
      CategoryStruct.comp (X := L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj
          (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj (strictChartPullback Λ ι f B)))
        ((pullbackSquareComparison Λ (traitNearbyModelGalois f σ hσ).commSq_i).hom.app
          (strictChartPullback Λ ι f B))
        (L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
          ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B)) := by
  delta specialFibreAction
  generalize_closed_app leftDerivedUpperStarCompOfEq => ε hε
  generalize_closed_app pullbackSquareComparison => π₁ hπ₁
  generalize_closed_app pullbackSquareComparison => π₂ hπ₂
  have e₁₂ : π₁ = π₂ := hπ₁.symm.trans hπ₂
  subst e₁₂
  rfl

end Chart

section BaseLine

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  (W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k)))))

/-- The identification `(B ⊗ W₀|_X)^nr ≅ B^nr ⊗ W` is the oplax tensor comparison of the
pullback to the strict chart. -/
theorem strictBaseLineTensorIso_hom
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (strictBaseLineTensorIso f Λ W₀ B).hom =
      Functor.OplaxMonoidal.δ L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧) B
        (chartBaseLine f Λ W₀) := by
  unfold strictBaseLineTensorIso
  rw [Iso.symm_hom]
  exact Functor.Monoidal.μIso_inv _ _ _

end BaseLine

section Dualizable

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of (endRing k)))

/-- The pullback `W` of a dualizable `W₀` to the strict chart is dualizable: it is the image of
`W₀` under the monoidal functors `L(f ≫ endTraitBase k)^*` and `Lp^*`. -/
theorem isDualizable_strictBaseLine (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ]
    {W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))} (hW₀ : IsDualizable W₀) :
    IsDualizable (strictBaseLine f Λ W₀) :=
  (hW₀.map (F := L((f ≫ endTraitBase k)^*⟦Λ⟧))).map
    (F := L((strictChartProjection (endStrictRingHom k) f)^*⟦Λ⟧))

/-- The derived extension of scalars `T_a W₀` of a dualizable `W₀` is dualizable: `T_a` is the
left derived functor of the monoidal, flatness-preserving left adjoint `Mod.extendScalars`, hence
monoidal (`Functor.leftDerivedFunctorMonoidal`). -/
theorem isDualizable_baseLineCoefficientChange
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
    {W₀ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of k)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of k))))} (hW₀ : IsDualizable W₀) :
    IsDualizable (baseLineCoefficientChange (k := k) a W₀) := by
  let := Mod.extendScalarsMonoidal (coefficientMap a (Spec (.of k)))
  have := (Mod.extendRestrictAdjunction (coefficientMap a (Spec (.of k)))).isLeftAdjoint
  have : (Mod.extendScalars (coefficientMap a (Spec (.of k)))).PreservesFlat := by
    let := proEtSheafSymmetricCategory (Spec (.of k))
    exact Mod.extendScalars_preservesFlat (coefficientMap a (Spec (.of k)))
  have i3 := (Mod.extendScalars (coefficientMap a (Spec (.of k)))).leftDerivedFunctorMonoidal
  exact @IsDualizable.map _ _ _ _ _ _ _ i3 _ hW₀

end Dualizable

end Langlands.Henniart.Laumon
