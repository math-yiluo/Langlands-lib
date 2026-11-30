import Langlands.Correspondence.Laumon.CoefficientChangePushHom
import Langlands.Correspondence.Laumon.NearbySpecializationProof
import Langlands.Tactic.RewriteSyntactic

/-!
# Coefficient changes for nearby cycles on the strict charts: compatibilities

This module proves `NearbyCyclesCoefficientNaturalityStatement`
(`nearbyCyclesCoefficientNaturality`). For a coefficient change `a : Λ ⟶ Λ'` with derived
extension of scalars `T`, and a chart `f`, the coefficient comparison
`nearbyCyclesCoefficientMap a f B : T Ψ(B) ⟶ Ψ(T B)` is `cm(B^nr) ≫ Ψ'(P_p)`, where
`cm = chartNearbyCyclesCoefficientMap f a` is the comparison on the strict chart and `P_p` the
comparison of `T` with the pullback along the strict-chart projection.

* Clause 1 (naturality) follows from the naturality of the comparisons out of which `cm` and
  `P_p` are built.
* Clause 2 (specialization) pastes `chartSpecialization_extendScalars` with the naturality of
  specialization (`chartSpecialization_naturality`).
* Clause 3 (arithmetic action) combines weil-conjectures'
  `NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app` for the model morphism
  `traitNearbyModelGalois f σ hσ` with the compatibility of the pullback comparisons with
  composition (`derivedUpperStarExtendScalarsIsoCompCoherence`).
* Clause 4 (transitivity) follows from the composition laws of the pullback and push
  comparisons along `a ≫ b = c`
  (`derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso`,
  `derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso`).

The diagram chases are done once in private lemmas about arbitrary categories (section
`Abstract`), which the clause theorems instantiate.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

private lemma comparison_naturality_aux {DT DT₀ DG DS DT' DT₀' DG' DS' : Type*} [Category DT]
    [Category DT₀] [Category DG] [Category DS] [Category DT'] [Category DT₀'] [Category DG']
    [Category DS']
    {Lε : DT ⥤ DG} {Rj : DG ⥤ DT₀} {Li : DT₀ ⥤ DS} {Lε' : DT' ⥤ DG'} {Rj' : DG' ⥤ DT₀'}
    {Li' : DT₀' ⥤ DS'} {TT : DT ⥤ DT'} {TT₀ : DT₀ ⥤ DT₀'} {TG : DG ⥤ DG'} {TS : DS ⥤ DS'}
    (Ψ : DT ⥤ DS) (Ψ' : DT' ⥤ DS') (hΨ : Ψ = Lε ⋙ Rj ⋙ Li) (hΨ' : Ψ' = Lε' ⋙ Rj' ⋙ Li')
    (ιi : Li ⋙ TS ≅ TT₀ ⋙ Li') (π : Rj ⋙ TT₀ ⟶ TG ⋙ Rj') (ιε : Lε ⋙ TG ≅ TT ⋙ Lε')
    (cm : ∀ K, TS.obj (Ψ.obj K) ⟶ Ψ'.obj (TT.obj K))
    (hcm : ∀ K, HEq (cm K) (ιi.hom.app (Rj.obj (Lε.obj K)) ≫ Li'.map (π.app (Lε.obj K)) ≫
      Li'.map (Rj'.map (ιε.hom.app K)) :
        TS.obj ((Lε ⋙ Rj ⋙ Li).obj K) ⟶ (Lε' ⋙ Rj' ⋙ Li').obj (TT.obj K)))
    {K K' : DT} (k : K ⟶ K') :
    TS.map (Ψ.map k) ≫ cm K' = cm K ≫ Ψ'.map (TT.map k) := by
  subst hΨ hΨ'
  obtain rfl : cm = fun K ↦ ιi.hom.app (Rj.obj (Lε.obj K)) ≫ Li'.map (π.app (Lε.obj K)) ≫
      Li'.map (Rj'.map (ιε.hom.app K)) := funext fun K ↦ eq_of_heq (hcm K)
  have h1 := ιi.hom.naturality (Rj.map (Lε.map k))
  have h2 := π.naturality (Lε.map k)
  have h3 := ιε.hom.naturality k
  simp only [Functor.comp_obj, Functor.comp_map] at h1 h2 h3 ⊢
  rw [reassoc_of% h1, ← Li'.map_comp_assoc, h2, Li'.map_comp_assoc, ← Li'.map_comp,
    ← Rj'.map_comp, h3]
  simp

private lemma coefficientMap_naturality_aux {DT DS DT' DS' DX DX' : Type*} [Category DT]
    [Category DS] [Category DT'] [Category DS'] [Category DX] [Category DX']
    {Ψ : DT ⥤ DS} {Ψ' : DT' ⥤ DS'} {TT : DT ⥤ DT'} {TS : DS ⥤ DS'} {TX : DX ⥤ DX'}
    {Lp : DX ⥤ DT} {Lp' : DX' ⥤ DT'} (P : Lp ⋙ TT ≅ TX ⋙ Lp')
    (cm : ∀ K, TS.obj (Ψ.obj K) ⟶ Ψ'.obj (TT.obj K))
    (hnat : ∀ {K K' : DT} (k : K ⟶ K'), TS.map (Ψ.map k) ≫ cm K' = cm K ≫ Ψ'.map (TT.map k))
    {B B' : DX} (g : B ⟶ B') :
    TS.map (Ψ.map (Lp.map g)) ≫ (cm (Lp.obj B') ≫ Ψ'.map (P.hom.app B')) =
      (cm (Lp.obj B) ≫ Ψ'.map (P.hom.app B)) ≫ Ψ'.map (Lp'.map (TX.map g)) := by
  have h := P.hom.naturality g
  simp only [Functor.comp_obj, Functor.comp_map] at h
  rw [reassoc_of% (hnat (Lp.map g)), Category.assoc, ← Ψ'.map_comp, ← Ψ'.map_comp, h]

private lemma comp_comp_aux {C : Type*} [Category C] {P Q R S T V : C} {x : P ⟶ Q}
    {y : Q ⟶ R} {z : R ⟶ T} {u : P ⟶ S} {v : S ⟶ R} {w : S ⟶ V} {t : V ⟶ T}
    (hxy : x ≫ y = u ≫ v) (hvz : v ≫ z = w ≫ t) : x ≫ y ≫ z = u ≫ w ≫ t := by
  rw [← Category.assoc, hxy, Category.assoc, hvz]

private lemma inv_aux {C D : Type*} [Category C] [Category D] (T : C ⥤ D) {P Q : C} (e : P ≅ Q)
    {R S M : D} (i : R ≅ S) {f : T.obj P ⟶ R} {y : T.obj Q ⟶ M} {z : M ⟶ S}
    (h : f ≫ i.hom = T.map e.hom ≫ y ≫ z) : T.map e.inv ≫ f = y ≫ z ≫ i.inv := by
  rw [← cancel_mono i.hom, Category.assoc, h, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← T.map_comp_assoc, Iso.inv_hom_id, T.map_id, Category.id_comp]

private lemma pullbackExchange_aux {DT DS DT' DS' : Type*} [Category DT] [Category DS]
    [Category DT'] [Category DS']
    {Ψ : DT ⥤ DS} {Ψ' : DT' ⥤ DS'} {TT : DT ⥤ DT'} {TS : DS ⥤ DS'}
    {LgT : DT ⥤ DT} {LgT' : DT' ⥤ DT'} {LgS : DS ⥤ DS} {LgS' : DS' ⥤ DS'}
    (PgT : LgT ⋙ TT ≅ TT ⋙ LgT') (PgS : LgS ⋙ TS ≅ TS ⋙ LgS')
    (α : Ψ ⋙ LgS ⟶ LgT ⋙ Ψ) (α' : Ψ' ⋙ LgS' ⟶ LgT' ⋙ Ψ')
    (Φ cm : ∀ K, TS.obj (Ψ.obj K) ⟶ Ψ'.obj (TT.obj K)) (hΦ : ∀ K, Φ K = cm K)
    (h : ∀ K, TS.map (α.app K) ≫ Φ (LgT.obj K) ≫ Ψ'.map (PgT.hom.app K) =
      PgS.hom.app (Ψ.obj K) ≫ LgS'.map (Φ K) ≫ α'.app (TT.obj K)) (K : DT) :
    TS.map (α.app K) ≫ cm (LgT.obj K) ≫ Ψ'.map (PgT.hom.app K) =
      PgS.hom.app (Ψ.obj K) ≫ LgS'.map (cm K) ≫ α'.app (TT.obj K) := by
  rw [← hΦ, ← hΦ]
  exact h K

private lemma galois_aux {DT DS DT' DS' DX DX' : Type*} [Category DT] [Category DS]
    [Category DT'] [Category DS'] [Category DX] [Category DX']
    {Ψ : DT ⥤ DS} {Ψ' : DT' ⥤ DS'} {TT : DT ⥤ DT'} {TS : DS ⥤ DS'} {TX : DX ⥤ DX'}
    {Lp : DX ⥤ DT} {Lp' : DX' ⥤ DT'} {LgT : DT ⥤ DT} {LgT' : DT' ⥤ DT'} {LgS : DS ⥤ DS}
    {LgS' : DS' ⥤ DS'}
    (Pp : Lp ⋙ TT ≅ TX ⋙ Lp') (PgT : LgT ⋙ TT ≅ TT ⋙ LgT') (PgS : LgS ⋙ TS ≅ TS ⋙ LgS')
    (α : Ψ ⋙ LgS ⟶ LgT ⋙ Ψ) (α' : Ψ' ⋙ LgS' ⟶ LgT' ⋙ Ψ')
    (ce : Lp ≅ Lp ⋙ LgT) (ce' : Lp' ≅ Lp' ⋙ LgT')
    (cm : ∀ K, TS.obj (Ψ.obj K) ⟶ Ψ'.obj (TT.obj K))
    (hnat : ∀ {K K' : DT} (k : K ⟶ K'), TS.map (Ψ.map k) ≫ cm K' = cm K ≫ Ψ'.map (TT.map k))
    (hW : ∀ K, TS.map (α.app K) ≫ cm (LgT.obj K) ≫ Ψ'.map (PgT.hom.app K) =
      PgS.hom.app (Ψ.obj K) ≫ LgS'.map (cm K) ≫ α'.app (TT.obj K))
    (hC : ∀ B, TT.map (ce.inv.app B) ≫ Pp.hom.app B =
      PgT.hom.app (Lp.obj B) ≫ LgT'.map (Pp.hom.app B) ≫ ce'.inv.app (TX.obj B))
    (B : DX) :
    TS.map (α.app (Lp.obj B) ≫ Ψ.map (ce.inv.app B)) ≫ (cm (Lp.obj B) ≫ Ψ'.map (Pp.hom.app B)) =
      PgS.hom.app (Ψ.obj (Lp.obj B)) ≫ LgS'.map (cm (Lp.obj B) ≫ Ψ'.map (Pp.hom.app B)) ≫
        (α'.app (Lp'.obj (TX.obj B)) ≫ Ψ'.map (ce'.inv.app (TX.obj B))) := by
  have hα := α'.naturality (Pp.hom.app B)
  have hn := hnat (ce.inv.app B)
  simp only [Functor.comp_obj, Functor.comp_map] at hα hn hW hC ⊢
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, ← Ψ'.map_comp, hC, Ψ'.map_comp,
    Ψ'.map_comp, reassoc_of% (hW (Lp.obj B)), LgS'.map_comp, Category.assoc, reassoc_of% hα]

private lemma comparison_comp_aux
    {DT DT₀ DG DS DT' DT₀' DG' DS' DT'' DT₀'' DG'' DS'' : Type*} [Category DT] [Category DT₀]
    [Category DG] [Category DS] [Category DT'] [Category DT₀'] [Category DG'] [Category DS']
    [Category DT''] [Category DT₀''] [Category DG''] [Category DS'']
    {Lε : DT ⥤ DG} {Rj : DG ⥤ DT₀} {Li : DT₀ ⥤ DS}
    {Lε' : DT' ⥤ DG'} {Rj' : DG' ⥤ DT₀'} {Li' : DT₀' ⥤ DS'}
    {Lε'' : DT'' ⥤ DG''} {Rj'' : DG'' ⥤ DT₀''} {Li'' : DT₀'' ⥤ DS''}
    {TaT : DT ⥤ DT'} {TaT₀ : DT₀ ⥤ DT₀'} {TaG : DG ⥤ DG'} {TaS : DS ⥤ DS'}
    {TbT : DT' ⥤ DT''} {TbT₀ : DT₀' ⥤ DT₀''} {TbG : DG' ⥤ DG''} {TbS : DS' ⥤ DS''}
    {TcT : DT ⥤ DT''} {TcT₀ : DT₀ ⥤ DT₀''} {TcG : DG ⥤ DG''} {TcS : DS ⥤ DS''}
    (ιia : Li ⋙ TaS ≅ TaT₀ ⋙ Li') (ιib : Li' ⋙ TbS ≅ TbT₀ ⋙ Li'')
    (ιic : Li ⋙ TcS ≅ TcT₀ ⋙ Li'')
    (ιεa : Lε ⋙ TaG ≅ TaT ⋙ Lε') (ιεb : Lε' ⋙ TbG ≅ TbT ⋙ Lε'')
    (ιεc : Lε ⋙ TcG ≅ TcT ⋙ Lε'')
    (πa : Rj ⋙ TaT₀ ⟶ TaG ⋙ Rj') (πb : Rj' ⋙ TbT₀ ⟶ TbG ⋙ Rj'') (πc : Rj ⋙ TcT₀ ⟶ TcG ⋙ Rj'')
    (CT : TcT ≅ TaT ⋙ TbT) (CT₀ : TcT₀ ≅ TaT₀ ⋙ TbT₀) (CG : TcG ≅ TaG ⋙ TbG)
    (CS : TcS ≅ TaS ⋙ TbS)
    (hi : ∀ Z, ιic.hom.app Z = CS.hom.app (Li.obj Z) ≫ TbS.map (ιia.hom.app Z) ≫
      ιib.hom.app (TaT₀.obj Z) ≫ Li''.map (CT₀.inv.app Z))
    (hε : ∀ K, ιεc.hom.app K = CG.hom.app (Lε.obj K) ≫ TbG.map (ιεa.hom.app K) ≫
      ιεb.hom.app (TaT.obj K) ≫ Lε''.map (CT.inv.app K))
    (hπ : ∀ E, πc.app E ≫ Rj''.map (CG.hom.app E) =
      CT₀.hom.app (Rj.obj E) ≫ TbT₀.map (πa.app E) ≫ πb.app (TaG.obj E))
    (K : DT) :
    (ιic.hom.app (Rj.obj (Lε.obj K)) ≫ Li''.map (πc.app (Lε.obj K)) ≫
        Li''.map (Rj''.map (ιεc.hom.app K))) ≫ Li''.map (Rj''.map (Lε''.map (CT.hom.app K))) =
      CS.hom.app (Li.obj (Rj.obj (Lε.obj K))) ≫
        TbS.map (ιia.hom.app (Rj.obj (Lε.obj K)) ≫ Li'.map (πa.app (Lε.obj K)) ≫
          Li'.map (Rj'.map (ιεa.hom.app K))) ≫
        (ιib.hom.app (Rj'.obj (Lε'.obj (TaT.obj K))) ≫ Li''.map (πb.app (Lε'.obj (TaT.obj K))) ≫
          Li''.map (Rj''.map (ιεb.hom.app (TaT.obj K)))) := by
  have hπ' := congrArg Li''.map (hπ (Lε.obj K))
  have hπb := πb.naturality (ιεa.hom.app K)
  have n1 := ιib.hom.naturality (πa.app (Lε.obj K))
  have n2 := ιib.hom.naturality (Rj'.map (ιεa.hom.app K))
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp] at hπ' hπb n1 n2 hi hε hπ ⊢
  rw [hi, hε]
  simp only [Functor.map_comp, Category.assoc]
  have c1 : Li''.map (Rj''.map (Lε''.map (CT.inv.app K))) ≫
      Li''.map (Rj''.map (Lε''.map (CT.hom.app K))) = 𝟙 _ := by
    simp only [← Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
  have c2 : ∀ {W : DS''} (w : Li''.obj (TbT₀.obj (TaT₀.obj (Rj.obj (Lε.obj K)))) ⟶ W),
      Li''.map (CT₀.inv.app (Rj.obj (Lε.obj K))) ≫ Li''.map (CT₀.hom.app (Rj.obj (Lε.obj K))) ≫ w =
        w := by
    intro W w
    simp only [← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id]
    exact Category.id_comp w
  rw [c1]
  erw [Category.comp_id]
  rw [reassoc_of% hπ', c2, ← Li''.map_comp_assoc (πb.app _), ← hπb,
    Li''.map_comp_assoc, reassoc_of% n2, reassoc_of% n1]

private lemma comparison_comp_opaque_aux
    {DT DT₀ DG DS DT' DT₀' DG' DS' DT'' DT₀'' DG'' DS'' : Type*} [Category DT] [Category DT₀]
    [Category DG] [Category DS] [Category DT'] [Category DT₀'] [Category DG'] [Category DS']
    [Category DT''] [Category DT₀''] [Category DG''] [Category DS'']
    {Lε : DT ⥤ DG} {Rj : DG ⥤ DT₀} {Li : DT₀ ⥤ DS}
    {Lε' : DT' ⥤ DG'} {Rj' : DG' ⥤ DT₀'} {Li' : DT₀' ⥤ DS'}
    {Lε'' : DT'' ⥤ DG''} {Rj'' : DG'' ⥤ DT₀''} {Li'' : DT₀'' ⥤ DS''}
    {TaT : DT ⥤ DT'} {TaT₀ : DT₀ ⥤ DT₀'} {TaG : DG ⥤ DG'} {TaS : DS ⥤ DS'}
    {TbT : DT' ⥤ DT''} {TbT₀ : DT₀' ⥤ DT₀''} {TbG : DG' ⥤ DG''} {TbS : DS' ⥤ DS''}
    {TcT : DT ⥤ DT''} {TcT₀ : DT₀ ⥤ DT₀''} {TcG : DG ⥤ DG''} {TcS : DS ⥤ DS''}
    (Ψ : DT ⥤ DS) (Ψ' : DT' ⥤ DS') (Ψ'' : DT'' ⥤ DS'')
    (hΨ : Ψ = Lε ⋙ Rj ⋙ Li) (hΨ' : Ψ' = Lε' ⋙ Rj' ⋙ Li') (hΨ'' : Ψ'' = Lε'' ⋙ Rj'' ⋙ Li'')
    (ιia : Li ⋙ TaS ≅ TaT₀ ⋙ Li') (ιib : Li' ⋙ TbS ≅ TbT₀ ⋙ Li'')
    (ιic : Li ⋙ TcS ≅ TcT₀ ⋙ Li'')
    (ιεa : Lε ⋙ TaG ≅ TaT ⋙ Lε') (ιεb : Lε' ⋙ TbG ≅ TbT ⋙ Lε'')
    (ιεc : Lε ⋙ TcG ≅ TcT ⋙ Lε'')
    (πa : Rj ⋙ TaT₀ ⟶ TaG ⋙ Rj') (πb : Rj' ⋙ TbT₀ ⟶ TbG ⋙ Rj'') (πc : Rj ⋙ TcT₀ ⟶ TcG ⋙ Rj'')
    (CT : TcT ≅ TaT ⋙ TbT) (CT₀ : TcT₀ ≅ TaT₀ ⋙ TbT₀) (CG : TcG ≅ TaG ⋙ TbG)
    (CS : TcS ≅ TaS ⋙ TbS)
    (hi : ∀ Z, ιic.hom.app Z = CS.hom.app (Li.obj Z) ≫ TbS.map (ιia.hom.app Z) ≫
      ιib.hom.app (TaT₀.obj Z) ≫ Li''.map (CT₀.inv.app Z))
    (hε : ∀ K, ιεc.hom.app K = CG.hom.app (Lε.obj K) ≫ TbG.map (ιεa.hom.app K) ≫
      ιεb.hom.app (TaT.obj K) ≫ Lε''.map (CT.inv.app K))
    (hπ : ∀ E, πc.app E ≫ Rj''.map (CG.hom.app E) =
      CT₀.hom.app (Rj.obj E) ≫ TbT₀.map (πa.app E) ≫ πb.app (TaG.obj E))
    (cma : ∀ K, TaS.obj (Ψ.obj K) ⟶ Ψ'.obj (TaT.obj K))
    (hcma : ∀ K, HEq (cma K) (ιia.hom.app (Rj.obj (Lε.obj K)) ≫ Li'.map (πa.app (Lε.obj K)) ≫
      Li'.map (Rj'.map (ιεa.hom.app K)) :
        TaS.obj ((Lε ⋙ Rj ⋙ Li).obj K) ⟶ (Lε' ⋙ Rj' ⋙ Li').obj (TaT.obj K)))
    (cmb : ∀ K, TbS.obj (Ψ'.obj K) ⟶ Ψ''.obj (TbT.obj K))
    (hcmb : ∀ K, HEq (cmb K) (ιib.hom.app (Rj'.obj (Lε'.obj K)) ≫ Li''.map (πb.app (Lε'.obj K)) ≫
      Li''.map (Rj''.map (ιεb.hom.app K)) :
        TbS.obj ((Lε' ⋙ Rj' ⋙ Li').obj K) ⟶ (Lε'' ⋙ Rj'' ⋙ Li'').obj (TbT.obj K)))
    (cmc : ∀ K, TcS.obj (Ψ.obj K) ⟶ Ψ''.obj (TcT.obj K))
    (hcmc : ∀ K, HEq (cmc K) (ιic.hom.app (Rj.obj (Lε.obj K)) ≫ Li''.map (πc.app (Lε.obj K)) ≫
      Li''.map (Rj''.map (ιεc.hom.app K)) :
        TcS.obj ((Lε ⋙ Rj ⋙ Li).obj K) ⟶ (Lε'' ⋙ Rj'' ⋙ Li'').obj (TcT.obj K)))
    (K : DT) :
    cmc K ≫ Ψ''.map (CT.hom.app K) = CS.hom.app (Ψ.obj K) ≫ TbS.map (cma K) ≫ cmb (TaT.obj K) := by
  subst hΨ hΨ' hΨ''
  obtain rfl : cma = fun K ↦ ιia.hom.app (Rj.obj (Lε.obj K)) ≫ Li'.map (πa.app (Lε.obj K)) ≫
      Li'.map (Rj'.map (ιεa.hom.app K)) := funext fun K ↦ eq_of_heq (hcma K)
  obtain rfl : cmb = fun K ↦ ιib.hom.app (Rj'.obj (Lε'.obj K)) ≫ Li''.map (πb.app (Lε'.obj K)) ≫
      Li''.map (Rj''.map (ιεb.hom.app K)) := funext fun K ↦ eq_of_heq (hcmb K)
  obtain rfl : cmc = fun K ↦ ιic.hom.app (Rj.obj (Lε.obj K)) ≫ Li''.map (πc.app (Lε.obj K)) ≫
      Li''.map (Rj''.map (ιεc.hom.app K)) := funext fun K ↦ eq_of_heq (hcmc K)
  exact comparison_comp_aux ιia ιib ιic ιεa ιεb ιεc πa πb πc CT CT₀ CG CS hi hε hπ K

private lemma coefficient_comp_aux {DT DS DT' DS' DT'' DS'' DX DX' DX'' : Type*} [Category DT]
    [Category DS] [Category DT'] [Category DS'] [Category DT''] [Category DS''] [Category DX]
    [Category DX'] [Category DX'']
    {Ψ : DT ⥤ DS} {Ψ' : DT' ⥤ DS'} {Ψ'' : DT'' ⥤ DS''}
    {TaT : DT ⥤ DT'} {TbT : DT' ⥤ DT''} {TcT : DT ⥤ DT''}
    {TaS : DS ⥤ DS'} {TbS : DS' ⥤ DS''} {TcS : DS ⥤ DS''}
    {TaX : DX ⥤ DX'} {TbX : DX' ⥤ DX''} {TcX : DX ⥤ DX''}
    {Lp : DX ⥤ DT} {Lp' : DX' ⥤ DT'} {Lp'' : DX'' ⥤ DT''}
    (Ppa : Lp ⋙ TaT ≅ TaX ⋙ Lp') (Ppb : Lp' ⋙ TbT ≅ TbX ⋙ Lp'') (Ppc : Lp ⋙ TcT ≅ TcX ⋙ Lp'')
    (CT : TcT ≅ TaT ⋙ TbT) (CS : TcS ≅ TaS ⋙ TbS) (CX : TcX ≅ TaX ⋙ TbX)
    (hp : ∀ B, Ppc.hom.app B = CT.hom.app (Lp.obj B) ≫ TbT.map (Ppa.hom.app B) ≫
      Ppb.hom.app (TaX.obj B) ≫ Lp''.map (CX.inv.app B))
    (cma : ∀ K, TaS.obj (Ψ.obj K) ⟶ Ψ'.obj (TaT.obj K))
    (cmb : ∀ K, TbS.obj (Ψ'.obj K) ⟶ Ψ''.obj (TbT.obj K))
    (cmc : ∀ K, TcS.obj (Ψ.obj K) ⟶ Ψ''.obj (TcT.obj K))
    (hnatb : ∀ {K K' : DT'} (k : K ⟶ K'), TbS.map (Ψ'.map k) ≫ cmb K' = cmb K ≫ Ψ''.map (TbT.map k))
    (hcomp : ∀ K, cmc K ≫ Ψ''.map (CT.hom.app K) =
      CS.hom.app (Ψ.obj K) ≫ TbS.map (cma K) ≫ cmb (TaT.obj K))
    (B : DX) :
    (cmc (Lp.obj B) ≫ Ψ''.map (Ppc.hom.app B)) ≫ Ψ''.map (Lp''.map (CX.hom.app B)) =
      CS.hom.app (Ψ.obj (Lp.obj B)) ≫ TbS.map (cma (Lp.obj B) ≫ Ψ'.map (Ppa.hom.app B)) ≫
        (cmb (Lp'.obj (TaX.obj B)) ≫ Ψ''.map (Ppb.hom.app (TaX.obj B))) := by
  have hp' : Ppc.hom.app B ≫ Lp''.map (CX.hom.app B) =
      CT.hom.app (Lp.obj B) ≫ TbT.map (Ppa.hom.app B) ≫ Ppb.hom.app (TaX.obj B) := by
    rw [hp]
    simp only [Functor.comp_obj, Category.assoc, ← Lp''.map_comp, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id]
    exact congrArg (fun x ↦ CT.hom.app (Lp.obj B) ≫ TbT.map (Ppa.hom.app B) ≫ x)
      (Category.comp_id _)
  have hn := hnatb (Ppa.hom.app B)
  simp only [Functor.comp_obj] at hp' hn hcomp ⊢
  rw [Category.assoc, ← Ψ''.map_comp, hp', Ψ''.map_comp, Ψ''.map_comp, reassoc_of% hcomp,
    TbS.map_comp, Category.assoc, reassoc_of% hn]

end Abstract

variable {k : Type u} [Field k]
  {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
  [MonObj Λ'] [IsCommMonObj Λ'] (a : Λ ⟶ Λ') [IsMonHom a]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The coefficient comparison of the nearby cycles of the chart is natural in the complex. -/
theorem chartNearbyCyclesCoefficientMap_naturality
    {K K' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))} (g : K ⟶ K') :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (((traitNearbyModel ι f).nearbyCycles Λ).map g) ≫ chartNearbyCyclesCoefficientMap f a K' =
      chartNearbyCyclesCoefficientMap f a K ≫ ((traitNearbyModel ι f).nearbyCycles Λ').map
        ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map g) :=
  comparison_naturality_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    ((traitNearbyModel ι f).nearbyCycles Λ') rfl rfl
    (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i)
    (derivedUpperStarExtendScalarsPushHom a (traitNearbyModel ι f).j)
    (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).ε)
    (chartNearbyCyclesCoefficientMap f a) (fun _ ↦ HEq.rfl) g

/-- Clause 1: the coefficient comparison is natural in the input. -/
theorem nearbyCyclesCoefficientMap_naturality
    {B B' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))} (g : B ⟶ B') :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (((traitNearbyModel ι f).nearbyCycles Λ).map (L((strictChartProjection ι f)^*⟦Λ⟧).map g)) ≫
      nearbyCyclesCoefficientMap a f B' =
    nearbyCyclesCoefficientMap a f B ≫ ((traitNearbyModel ι f).nearbyCycles Λ').map
      (L((strictChartProjection ι f)^*⟦Λ'⟧).map ((L(Mod.extendScalars (coefficientMap a X))).map g)) :=
  coefficientMap_naturality_aux (derivedUpperStarExtendScalarsIso a (strictChartProjection ι f))
    (chartNearbyCyclesCoefficientMap f a) (chartNearbyCyclesCoefficientMap_naturality a f) g

/-- Clause 2: the coefficient comparison carries specialization to specialization. -/
theorem nearbyCyclesCoefficientMap_nearbySpecialization
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (nearbySpecialization Λ f B) ≫ nearbyCyclesCoefficientMap a f B =
      (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i).hom.app
          (strictChartPullback Λ ι f B) ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ'⟧).map
          ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) ≫
        nearbySpecialization Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) :=
  comp_comp_aux (chartSpecialization_extendScalars f a (strictChartPullback Λ ι f B))
    (chartSpecialization_naturality Λ' f
      ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B))

/-- On the chart, weil-conjectures's comparison `NearbyCyclesModel.extendScalarsComparison` is the
coefficient comparison `chartNearbyCyclesCoefficientMap`. -/
theorem extendScalarsComparison_traitNearbyModel
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    (traitNearbyModel ι f).extendScalarsComparison a K = chartNearbyCyclesCoefficientMap f a K := by
  rw [NearbyCyclesModel.extendScalarsComparison, chartNearbyCyclesCoefficientMap, Functor.map_comp]
  rfl

/-- The pullback comparisons are compatible with the composition isomorphism
`L(gp)^* ≅ Lp^* ⋙ Lg^*` of a factorization `g ≫ p = gp`. -/
theorem derivedUpperStarExtendScalarsIso_hom_app_compOfEq {Y Z W : Scheme.{u}} (g : Y ⟶ Z)
    (p : Z ⟶ W) {gp : Y ⟶ W} (h : g ≫ p = gp)
    (M : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W))) :
    (derivedUpperStarExtendScalarsIso a gp).hom.app M ≫
        (leftDerivedUpperStarCompOfEq Λ' h).hom.app
          ((L(Mod.extendScalars (coefficientMap a W))).obj M) =
      (L(Mod.extendScalars (coefficientMap a Y))).map
          ((leftDerivedUpperStarCompOfEq Λ h).hom.app M) ≫
        (derivedUpperStarExtendScalarsIso a g).hom.app (L((p)^*⟦Λ⟧).obj M) ≫
        L((g)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso a p).hom.app M) := by
  subst h
  exact derivedUpperStarExtendScalarsIsoCompCoherence a g p M

/-- The inverse composition isomorphism of `strictChartGalois f σ hσ ≫ strictChartProjection ι f =
strictChartProjection ι f` is compatible with the pullback comparisons. -/
theorem derivedUpperStarExtendScalarsIso_strictChartGalois_projection
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).map
        ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) ≫
      (derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B =
    (derivedUpperStarExtendScalarsIso a (strictChartGalois f σ hσ)).hom.app
        (L((strictChartProjection ι f)^*⟦Λ⟧).obj B) ≫
      L((strictChartGalois f σ hσ)^*⟦Λ'⟧).map
        ((derivedUpperStarExtendScalarsIso a (strictChartProjection ι f)).hom.app B) ≫
      (leftDerivedUpperStarCompOfEq Λ' (strictChartGalois_projection σ hσ)).inv.app
        ((L(Mod.extendScalars (coefficientMap a X))).obj B) :=
  inv_aux _ ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).app B)
    ((leftDerivedUpperStarCompOfEq Λ' (strictChartGalois_projection σ hσ)).app _)
    (derivedUpperStarExtendScalarsIso_hom_app_compOfEq a _ _ _ B)

/-- The compatibility of the pullback exchange of `traitNearbyModelGalois f σ hσ` with the
coefficient change (`NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app`), with the two
pullback exchanges abstracted. -/
private theorem extendScalarsComparison_pullbackExchange_core
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (α : _) (hα : (traitNearbyModelGalois f σ hσ).pullbackExchange Λ = α)
    (α' : _) (hα' : (traitNearbyModelGalois f σ hσ).pullbackExchange Λ' = α')
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map (α.app K) ≫
      (traitNearbyModel ι f).extendScalarsComparison a (L((strictChartGalois f σ hσ)^*⟦Λ⟧).obj K) ≫
      ((traitNearbyModel ι f).nearbyCycles Λ').map
        ((derivedUpperStarExtendScalarsIso a (strictChartGalois f σ hσ)).hom.app K) =
    (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
        (((traitNearbyModel ι f).nearbyCycles Λ).obj K) ≫
      L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map
        ((traitNearbyModel ι f).extendScalarsComparison a K) ≫
      α'.app ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) := by
  have h := NearbyCyclesModel.Hom.extendScalars_map_pullbackExchange_app a
    (traitNearbyModelGalois f σ hσ) K
  rewrite_syntactic hα at h
  rewrite_syntactic hα' at h
  exact h

/-- The arithmetic action clause with the two actions abstracted, so that only their defining
equations are used. -/
private theorem nearbyCyclesCoefficientMap_nearbyCyclesAction_core
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (act : _) (hact : act = nearbyCyclesAction Λ f B σ hσ)
    (act' : _) (hact' : act' =
      nearbyCyclesAction Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map act ≫
        nearbyCyclesCoefficientMap a f B =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
          (chartNearbyCycles Λ ι f B) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map (nearbyCyclesCoefficientMap a f B) ≫
        act' := by
  obtain ⟨α, hα⟩ : ∃ α, (traitNearbyModelGalois f σ hσ).pullbackExchange Λ = α := ⟨_, rfl⟩
  obtain ⟨α', hα'⟩ : ∃ α', (traitNearbyModelGalois f σ hσ).pullbackExchange Λ' = α' := ⟨_, rfl⟩
  have e : act = α.app (strictChartPullback Λ ι f B) ≫
      ((traitNearbyModel ι f).nearbyCycles Λ).map
        ((leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ)).inv.app B) := by
    subst hact hα
    rfl
  have e' : act' = α'.app (strictChartPullback Λ' ι f
        ((L(Mod.extendScalars (coefficientMap a X))).obj B)) ≫
      ((traitNearbyModel ι f).nearbyCycles Λ').map
        ((leftDerivedUpperStarCompOfEq Λ' (strictChartGalois_projection σ hσ)).inv.app
          ((L(Mod.extendScalars (coefficientMap a X))).obj B)) := by
    subst hact' hα'
    rfl
  subst e e'
  exact galois_aux (derivedUpperStarExtendScalarsIso a (strictChartProjection ι f))
    (derivedUpperStarExtendScalarsIso a (strictChartGalois f σ hσ))
    (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)) α α'
    (leftDerivedUpperStarCompOfEq Λ (strictChartGalois_projection σ hσ))
    (leftDerivedUpperStarCompOfEq Λ' (strictChartGalois_projection σ hσ))
    (chartNearbyCyclesCoefficientMap f a) (chartNearbyCyclesCoefficientMap_naturality a f)
    (pullbackExchange_aux (derivedUpperStarExtendScalarsIso a (strictChartGalois f σ hσ))
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)) α α'
      ((traitNearbyModel ι f).extendScalarsComparison a) (chartNearbyCyclesCoefficientMap f a)
      (extendScalarsComparison_traitNearbyModel a f)
      (extendScalarsComparison_pullbackExchange_core a f σ hσ α hα α' hα'))
    (derivedUpperStarExtendScalarsIso_strictChartGalois_projection a f σ hσ) B

/-- Clause 3: the coefficient comparison carries the arithmetic action to the arithmetic action. -/
theorem nearbyCyclesCoefficientMap_nearbyCyclesAction
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι) :
    (L(Mod.extendScalars (coefficientMap a (strictChartSpecial ι f)))).map
        (nearbyCyclesAction Λ f B σ hσ) ≫ nearbyCyclesCoefficientMap a f B =
      (derivedUpperStarExtendScalarsIso a (strictChartSpecialGalois f σ hσ)).hom.app
          (chartNearbyCycles Λ ι f B) ≫
        L((strictChartSpecialGalois f σ hσ)^*⟦Λ'⟧).map (nearbyCyclesCoefficientMap a f B) ≫
        nearbyCyclesAction Λ' f ((L(Mod.extendScalars (coefficientMap a X))).obj B) σ hσ :=
  nearbyCyclesCoefficientMap_nearbyCyclesAction_core a f B σ hσ _ rfl _ rfl

section Comp

variable {Λ'' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ''] [IsCommMonObj Λ'']
  (b : Λ' ⟶ Λ'') [IsMonHom b] (c : Λ ⟶ Λ'') [IsMonHom c]

/-- The coefficient comparison of the nearby cycles of the chart is transitive for a composite
coefficient change `a ≫ b = c`. -/
theorem chartNearbyCyclesCoefficientMap_comp (hc : a ≫ b = c)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartNearbyCyclesCoefficientMap f c K ≫ ((traitNearbyModel ι f).nearbyCycles Λ'').map
        ((coefficientChangeCompIso a b c hc (strictChart ι f)).hom.app K) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          (((traitNearbyModel ι f).nearbyCycles Λ).obj K) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map
          (chartNearbyCyclesCoefficientMap f a K) ≫
        chartNearbyCyclesCoefficientMap f b
          ((L(Mod.extendScalars (coefficientMap a (strictChart ι f)))).obj K) :=
  comparison_comp_opaque_aux ((traitNearbyModel ι f).nearbyCycles Λ)
    ((traitNearbyModel ι f).nearbyCycles Λ') ((traitNearbyModel ι f).nearbyCycles Λ'')
    rfl rfl rfl
    (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).i)
    (derivedUpperStarExtendScalarsIso b (traitNearbyModel ι f).i)
    (derivedUpperStarExtendScalarsIso c (traitNearbyModel ι f).i)
    (derivedUpperStarExtendScalarsIso a (traitNearbyModel ι f).ε)
    (derivedUpperStarExtendScalarsIso b (traitNearbyModel ι f).ε)
    (derivedUpperStarExtendScalarsIso c (traitNearbyModel ι f).ε)
    (derivedUpperStarExtendScalarsPushHom a (traitNearbyModel ι f).j)
    (derivedUpperStarExtendScalarsPushHom b (traitNearbyModel ι f).j)
    (derivedUpperStarExtendScalarsPushHom c (traitNearbyModel ι f).j)
    (coefficientChangeCompIso a b c hc (strictChart ι f))
    (coefficientChangeCompIso a b c hc (traitNearbyModel ι f).total)
    (coefficientChangeCompIso a b c hc (traitNearbyModel ι f).generic)
    (coefficientChangeCompIso a b c hc (strictChartSpecial ι f))
    (derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso a b c _ hc)
    (derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso a b c _ hc)
    (derivedUpperStarExtendScalarsPushHom_app_coefficientChangeCompIso a b c _ hc)
    (chartNearbyCyclesCoefficientMap f a) (fun _ ↦ HEq.rfl)
    (chartNearbyCyclesCoefficientMap f b) (fun _ ↦ HEq.rfl)
    (chartNearbyCyclesCoefficientMap f c) (fun _ ↦ HEq.rfl) K

/-- Clause 4: the coefficient comparison is transitive for a composite coefficient change
`a ≫ b = c`. -/
theorem nearbyCyclesCoefficientMap_comp (hc : a ≫ b = c)
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X))) :
    nearbyCyclesCoefficientMap c f B ≫ ((traitNearbyModel ι f).nearbyCycles Λ'').map
        (L((strictChartProjection ι f)^*⟦Λ''⟧).map
          ((coefficientChangeCompIso a b c hc X).hom.app B)) =
      (coefficientChangeCompIso a b c hc (strictChartSpecial ι f)).hom.app
          (chartNearbyCycles Λ ι f B) ≫
        (L(Mod.extendScalars (coefficientMap b (strictChartSpecial ι f)))).map
          (nearbyCyclesCoefficientMap a f B) ≫
        nearbyCyclesCoefficientMap b f ((L(Mod.extendScalars (coefficientMap a X))).obj B) :=
  coefficient_comp_aux (derivedUpperStarExtendScalarsIso a (strictChartProjection ι f))
    (derivedUpperStarExtendScalarsIso b (strictChartProjection ι f))
    (derivedUpperStarExtendScalarsIso c (strictChartProjection ι f))
    (coefficientChangeCompIso a b c hc (strictChart ι f))
    (coefficientChangeCompIso a b c hc (strictChartSpecial ι f))
    (coefficientChangeCompIso a b c hc X)
    (derivedUpperStarExtendScalarsIso_hom_app_coefficientChangeCompIso a b c _ hc)
    (chartNearbyCyclesCoefficientMap f a) (chartNearbyCyclesCoefficientMap f b)
    (chartNearbyCyclesCoefficientMap f c) (chartNearbyCyclesCoefficientMap_naturality b f)
    (chartNearbyCyclesCoefficientMap_comp a f b c hc) B

end Comp

/-- The coefficient comparison for the nearby cycles on the strict charts is natural, carries
specialization and the arithmetic action to those of the new coefficients, and is transitive for
composite coefficient changes. -/
theorem nearbyCyclesCoefficientNaturality : NearbyCyclesCoefficientNaturalityStatement.{u} := by
  intro Λ Λ' _ _ _ _ a _ k _ A _ ι X f
  refine ⟨fun _ _ g ↦ nearbyCyclesCoefficientMap_naturality a f g,
    fun B ↦ nearbyCyclesCoefficientMap_nearbySpecialization a f B,
    fun B σ hσ ↦ nearbyCyclesCoefficientMap_nearbyCyclesAction a f B σ hσ,
    fun _ _ _ b _ c _ hc B ↦ nearbyCyclesCoefficientMap_comp a f b c hc B⟩

end Langlands.Henniart.Laumon
