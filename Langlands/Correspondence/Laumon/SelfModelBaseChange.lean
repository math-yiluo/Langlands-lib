import Langlands.Correspondence.Laumon.FourierTraitRestriction
import Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof
import Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange
import WeilConjectures.CategoryTheory.Adjunction.ExchangeRightPaste
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BaseChangePaste

/-!
# Specialization on self models and base change maps

Specialization for the nearby-cycles model with its chosen generic and special maps
is natural in the input complex. The specialization map commutes with the pullback
exchange of a morphism between such models. The module also proves that the
canonical base change maps paste across horizontal squares and commute with
extension of scalars via the pullback comparisons and pushforward mates.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

universe v₁ v₂ u₁ u₂ in
/-- The component `α.app X`, as a definition that is not a structure projection. The kernel
compares two applications of a definition argument by argument, while it unfolds a projection such
as `NatTrans.app` before comparing its arguments; for the mates below, whose arguments agree only
up to unfolding of instances, the latter is too expensive. -/
private def natApp {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F G : C ⥤ D}
    (α : F ⟶ G) (X : C) : F.obj X ⟶ G.obj X :=
  α.app X

open Lean Meta in
/-- Write every component `α.app X` in `e` as `natApp α X`, with the same arguments. -/
private def natAppify (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun x => do
    if x.isAppOfArity ``NatTrans.app 8 then
      return .done (← mkAppOptM ``natApp (x.getAppArgs.map some))
    return .done x)

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write every component of a natural transformation in the goal with `natApp`. The new goal is
related to the old one by type ascriptions, so that the kernel first compares a proof of the new
goal with the new goal, argument by argument at each `natApp`, and then the new goal with the old
one, which differ only by the unfolding of `natApp`. -/
local elab "natApp_goal" : tactic => withMainContext do
  let gt ← instantiateMVars (← getMainTarget)
  let gtNew ← natAppify gt
  let g ← getMainGoal
  let g' ← mkFreshExprSyntheticOpaqueMVar gtNew (← g.getTag)
  g.assign (← mkExpectedTypeHint (← mkExpectedTypeHint g' gtNew) gt)
  replaceMainGoal [g'.mvarId!]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Write every component of a natural transformation in the hypothesis `h` with `natApp`. -/
local elab "natApp_at " h:ident : tactic => withMainContext do
  let d ← getLocalDeclFromUserName h.getId
  let t ← instantiateMVars d.type
  let tNew ← natAppify t
  let g ← getMainGoal
  let g ← g.assert d.userName tNew (← mkExpectedTypeHint d.toExpr tNew)
  let g ← g.clear d.fvarId
  let (_, g) ← g.intro1P
  replaceMainGoal [g]

open Lean Meta Elab _root_.Lean.Elab.Tactic in
/-- Close the goal with the term `e`, proved as an auxiliary theorem over the local context, so
that the kernel checks `e` against the goal on its own. -/
local elab "exact_aux " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let gt ← instantiateMVars (← g.getType)
  let v ← Term.elabTermEnsuringType e gt
  Term.synthesizeSyntheticMVarsNoPostponing
  let v ← instantiateMVars v
  if v.hasExprMVar then throwError "exact_aux: the term has unassigned metavariables"
  g.assign (← mkAuxTheorem gt v)
  replaceMainGoal []


section Abstract

/-! The two lemmas of this section are copies of the private lemmas `pullbackExchange_aux` of
`Langlands.Correspondence.Laumon.VanishingCyclesTraitChangeProof` and
`mateEquiv_app_cube_of_iso` of `Langlands.Correspondence.Laumon.VanishingCyclesCoefficientExchange`. -/

/-- Specialization `σₙ = Liₙ(ηₙ) : Liₙ ⟶ Ψₙ = Ljₙ ⋙ Rjₙ ⋙ Liₙ`, with `ηₙ` the unit of
`Ljₙ ⊣ Rjₙ`, commutes with the exchange morphism
`α = (Lj₂ ⋙ Rj₂) ◁ ψ.hom ≫ (Lj₂ ◁ mate(θ.hom) ≫ θ⁻¹ ▷ Rj₁) ▷ Li₁ : Ψ₂ ⋙ La' ⟶ Lt ⋙ Ψ₁`:
`La'(σ₂ K) ≫ α_K = ψ_K ≫ σ₁(Lt K)`. The data are given up to equality and `HEq`, so that the
lemma applies to definitions that unfold to these composites. -/
private lemma pullbackExchange_aux {DT₂ DT₁ DG₂ DG₁ DS₂ DS₁ : Type*} [Category DT₂]
    [Category DT₁] [Category DG₂] [Category DG₁] [Category DS₂] [Category DS₁]
    {Lj₂ : DT₂ ⥤ DG₂} {Rj₂ : DG₂ ⥤ DT₂} {Lj₁ : DT₁ ⥤ DG₁} {Rj₁ : DG₁ ⥤ DT₁}
    {Lt : DT₂ ⥤ DT₁} {Lg : DG₂ ⥤ DG₁} {Li₂ : DT₂ ⥤ DS₂} {Li₁ : DT₁ ⥤ DS₁} {La' : DS₂ ⥤ DS₁}
    (Ψ₂ : DT₂ ⥤ DS₂) (Ψ₁ : DT₁ ⥤ DS₁) (ψ : Li₂ ⋙ La' ≅ Lt ⋙ Li₁) (α : Ψ₂ ⋙ La' ⟶ Lt ⋙ Ψ₁)
    (adj₂ : Lj₂ ⊣ Rj₂) (adj₁ : Lj₁ ⊣ Rj₁)
    (hΨ₂ : Ψ₂ = Lj₂ ⋙ Rj₂ ⋙ Li₂) (hΨ₁ : Ψ₁ = Lj₁ ⋙ Rj₁ ⋙ Li₁)
    (θ : Lt ⋙ Lj₁ ≅ Lj₂ ⋙ Lg) (θε : Lj₂ ⋙ Lg ≅ Lt ⋙ Lj₁) (hθε : θε = θ.symm)
    (hα : HEq α (Functor.whiskerLeft (Lj₂ ⋙ Rj₂) ψ.hom ≫
      Functor.whiskerRight (Functor.whiskerLeft Lj₂ (mateEquiv adj₂ adj₁ θ.hom) ≫
        Functor.whiskerRight θε.hom Rj₁) Li₁ :
          (Lj₂ ⋙ Rj₂ ⋙ Li₂) ⋙ La' ⟶ Lt ⋙ Lj₁ ⋙ Rj₁ ⋙ Li₁))
    (σ₂ : ∀ K, Li₂.obj K ⟶ Ψ₂.obj K)
    (hσ₂ : ∀ K, HEq (σ₂ K) (Li₂.map (adj₂.unit.app K) : Li₂.obj K ⟶ (Lj₂ ⋙ Rj₂ ⋙ Li₂).obj K))
    (σ₁ : ∀ K, Li₁.obj K ⟶ Ψ₁.obj K)
    (hσ₁ : ∀ K, HEq (σ₁ K) (Li₁.map (adj₁.unit.app K) : Li₁.obj K ⟶ (Lj₁ ⋙ Rj₁ ⋙ Li₁).obj K))
    (K : DT₂) :
    La'.map (σ₂ K) ≫ α.app K = ψ.hom.app K ≫ σ₁ (Lt.obj K) := by
  subst hΨ₂ hΨ₁ hθε
  obtain rfl := eq_of_heq hα
  obtain rfl : σ₂ = fun K ↦ Li₂.map (adj₂.unit.app K) := funext fun K ↦ eq_of_heq (hσ₂ K)
  obtain rfl : σ₁ = fun K ↦ Li₁.map (adj₁.unit.app K) := funext fun K ↦ eq_of_heq (hσ₁ K)
  have nat := ψ.hom.naturality (adj₂.unit.app K)
  simp only [Functor.comp_map] at nat
  have hu := unit_mateEquiv adj₂ adj₁ θ.hom K
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  simp only [Functor.comp_obj, Functor.id_obj] at nat hu ⊢
  rw [reassoc_of% nat, ← Li₁.map_comp, reassoc_of% hu, ← Rj₁.map_comp, Iso.symm_hom,
    Iso.hom_inv_id_app]
  simp

variable {DY DX DY' DX' EY EX EY' EX' : Type*} [Category DY] [Category DX] [Category DY']
  [Category DX'] [Category EY] [Category EX] [Category EY'] [Category EX']
  {Lf : DY ⥤ DX} {Rf : DX ⥤ DY} {Lf' : DY' ⥤ DX'} {Rf' : DX' ⥤ DY'}
  {Mf : EY ⥤ EX} {Sf : EX ⥤ EY} {Mf' : EY' ⥤ EX'} {Sf' : EX' ⥤ EY'}
  {Gr : DY ⥤ DY'} {Hr : DX ⥤ DX'} {Gs : EY ⥤ EY'} {Hs : EX ⥤ EX'}
  {PY : DY ⥤ EY} {PX : DX ⥤ EX} {PY' : DY' ⥤ EY'} {PX' : DX' ⥤ EX'}


/-- The cube of mates of `CategoryTheory.mateEquiv_app_cube`, with invertible vertical faces
`πg`, `πg'`, rearranged so that their forward components appear, with all components written with
`natApp`. All four mates are given up to equality. -/
private theorem mateEquiv_app_cube_of_iso (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (bf : Mf ⊣ Sf)
    (bf' : Mf' ⊣ Sf') (σr : Gr ⋙ Lf' ⟶ Lf ⋙ Hr) (σs : Gs ⋙ Mf' ⟶ Mf ⋙ Hs)
    (αf : PY ⋙ Mf ⟶ Lf ⋙ PX) (αf' : PY' ⋙ Mf' ⟶ Lf' ⋙ PX')
    (πg : Gr ⋙ PY' ≅ PY ⋙ Gs) (πg' : Hr ⋙ PX' ≅ PX ⋙ Hs)
    (h : ∀ M, Mf'.map (natApp πg.inv M) ≫ natApp αf' (Gr.obj M) ≫ PX'.map (natApp σr M) =
      natApp σs (PY.obj M) ≫ Hs.map (natApp αf M) ≫ natApp πg'.inv (Lf.obj M))
    (ρf : Rf ⋙ PY ⟶ PX ⋙ Sf) (hρf : ρf = mateEquiv af bf αf)
    (ρf' : Rf' ⋙ PY' ⟶ PX' ⋙ Sf') (hρf' : ρf' = mateEquiv af' bf' αf')
    (μr : Rf ⋙ Gr ⟶ Hr ⋙ Rf') (hμr : μr = mateEquiv af af' σr)
    (μs : Sf ⋙ Gs ⟶ Hs ⋙ Sf') (hμs : μs = mateEquiv bf bf' σs) (K : DX) :
    PY'.map (natApp μr K) ≫ natApp ρf' (Hr.obj K) ≫ Sf'.map (natApp πg'.hom K) =
      natApp πg.hom (Rf.obj K) ≫ Gs.map (natApp ρf K) ≫ natApp μs (PX.obj K) := by
  subst hρf hρf' hμr hμs
  unfold natApp at h ⊢
  have hc := mateEquiv_app_cube af af' bf bf' σr σs αf αf' πg.inv πg'.inv h K
  rw [← cancel_epi (πg.inv.app (Rf.obj K)), reassoc_of% hc]
  simp only [Iso.inv_hom_id_app_assoc, ← Functor.map_comp, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- `CategoryTheory.Adjunction.exchangeRight_app_paste`, solved for the exchange morphism of the
outer square, with the inverses of the comparisons `c` and `c'`. The exchange morphisms and the
comparisons are given up to equality, so that the lemma applies to definitions that unfold to
them; all components are written with `natApp`. -/
private lemma exchangeRight_app_paste_inv {A B A' B' A'' B'' : Type*}
    [Category A] [Category B] [Category A'] [Category B'] [Category A''] [Category B'']
    {Lf : B ⥤ A} {Rf : A ⥤ B} {Lf' : B' ⥤ A'} {Rf' : A' ⥤ B'} {Lf'' : B'' ⥤ A''}
    {Rf'' : A'' ⥤ B''} {G₁ : B ⥤ B'} {G₁' : A ⥤ A'} {G₂ : B' ⥤ B''} {G₂' : A' ⥤ A''}
    {G : B ⥤ B''} {G' : A ⥤ A''} (af : Lf ⊣ Rf) (af' : Lf' ⊣ Rf') (af'' : Lf'' ⊣ Rf'')
    (θ₁ : G₁ ⋙ Lf' ≅ Lf ⋙ G₁') (θ₂ : G₂ ⋙ Lf'' ≅ Lf' ⋙ G₂') (θ : G ⋙ Lf'' ≅ Lf ⋙ G')
    (c : G ≅ G₁ ⋙ G₂) (c' : G' ≅ G₁' ⋙ G₂')
    (h : ∀ N : B, Lf''.map (natApp c.hom N) ≫ natApp θ₂.hom (G₁.obj N) ≫
      G₂'.map (natApp θ₁.hom N) = natApp θ.hom N ≫ natApp c'.hom (Lf.obj N))
    (e₁ : Rf ⋙ G₁ ⟶ G₁' ⋙ Rf') (he₁ : e₁ = Adjunction.exchangeRight af af' θ₁)
    (e₂ : Rf' ⋙ G₂ ⟶ G₂' ⋙ Rf'') (he₂ : e₂ = Adjunction.exchangeRight af' af'' θ₂)
    (e : Rf ⋙ G ⟶ G' ⋙ Rf'') (he : e = Adjunction.exchangeRight af af'' θ)
    (d : G ≅ G₁ ⋙ G₂) (hd : d = c) (d' : G' ≅ G₁' ⋙ G₂') (hd' : d' = c') (K : A) :
    G₂.map (natApp e₁ K) ≫ natApp e₂ (G₁'.obj K) ≫ Rf''.map (natApp d'.inv K) =
      natApp d.inv (Rf.obj K) ≫ natApp e K := by
  subst he₁ he₂ he hd hd'
  unfold natApp at h ⊢
  have hp := Adjunction.exchangeRight_app_paste af af' af'' θ₁ θ₂ θ d d' h K
  rw [← cancel_epi (d.hom.app (Rf.obj K)), Iso.hom_inv_id_app_assoc, reassoc_of% hp,
    ← Rf''.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.comp_id]

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section SelfModel

/-- **Specialization on a self model is natural.** For `e : C ⟶ C'`, the specialization maps
`Li^* C ⟶ Ψ C` of `selfNearbyModel j i` commute with `Li^* e` and `Ψ e`. -/
theorem selfModelSpecialization_naturality {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z)
    {C C' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))} (e : C ⟶ C') :
    selfModelSpecialization Λ j i C ≫ ((selfNearbyModel j i).nearbyCycles Λ).map e =
      L((i)^*⟦Λ⟧).map e ≫ selfModelSpecialization Λ j i C' := by
  rw [selfModelSpecialization_eq, selfModelSpecialization_eq]
  exact (L((i)^*⟦Λ⟧).map_comp _ _).symm.trans
    ((congrArg L((i)^*⟦Λ⟧).map
      ((derivedUpperStarLowerStarAdjunction Λ j).unit.naturality e).symm).trans
      (L((i)^*⟦Λ⟧).map_comp _ _))

/-- **Specialization commutes with the pullback exchange of self models.** Let
`ψ : selfNearbyModel j i ⟶ selfNearbyModel j' i'` be a morphism of models whose map of total
spaces is `gt`, over `gs` on the special fibres. Then the specialization maps of the two models
commute with the pullback exchange of `ψ` and the pullback comparison of the special-fibre
square. -/
theorem selfModelSpecialization_pullbackExchange {Z Z' G W W' H : Scheme.{u}} (j : G ⟶ Z)
    (i : Z' ⟶ Z) (j' : H ⟶ W) (i' : W' ⟶ W) {gt : Z ⟶ W} {gs : Z' ⟶ W'}
    (ψ : (selfNearbyModel j i).Hom (selfNearbyModel j' i') gt gs) (hψ : ψ.total = gt)
    (sq : CommSq i gs gt i')
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology W) Ab.{u + 1})
      (condensedRingObj Λ W))) :
    L((gs)^*⟦Λ⟧).map (selfModelSpecialization Λ j' i' K) ≫ (ψ.pullbackExchange Λ).app K =
      (pullbackSquareComparison Λ sq).hom.app K ≫
        selfModelSpecialization Λ j i (L((gt)^*⟦Λ⟧).obj K) := by
  obtain ⟨t, g, hj, hi, hε⟩ := ψ
  change t = gt at hψ
  subst gt
  generalize hα : NearbyCyclesModel.Hom.pullbackExchange Λ
    (⟨t, g, hj, hi, hε⟩ : (selfNearbyModel j i).Hom (selfNearbyModel j' i') t gs) = α
  generalize hψ : pullbackSquareComparison Λ sq = ψ
  exact pullbackExchange_aux
      ((selfNearbyModel j' i').nearbyCycles Λ) ((selfNearbyModel j i).nearbyCycles Λ) ψ α
      (derivedUpperStarLowerStarAdjunction Λ j')
      (derivedUpperStarLowerStarAdjunction Λ j) rfl rfl
      (pullbackSquareComparison Λ ⟨hj⟩)
      (pullbackSquareComparison Λ ⟨hε.symm⟩) (pullbackSquareComparison_flip Λ ⟨hj⟩)
      (by subst hα hψ; exact HEq.rfl)
      (selfModelSpecialization Λ j' i')
      (fun K ↦ heq_of_eq (selfModelSpecialization_eq Λ j' i' K))
      (selfModelSpecialization Λ j i) (fun K ↦ heq_of_eq (selfModelSpecialization_eq Λ j i K)) K

/-- **Equivariance of specialization on a self model.** Let `ψ` be an endomorphism of the self
model `selfNearbyModel j i` over `gt` and `gs`, and let `d : Lgt^* C ⟶ C` be an action of `gt` on a
complex `C`. Then the specialization map of `C` intertwines the action induced by `d` and `ψ` on
the nearby cycles with the action induced by `d` on the special fibre. -/
theorem selfModelSpecialization_equivariant {Z Z' G : Scheme.{u}} (j : G ⟶ Z) (i : Z' ⟶ Z)
    {gt : Z ⟶ Z} {gs : Z' ⟶ Z'} (ψ : (selfNearbyModel j i).Hom (selfNearbyModel j i) gt gs)
    (hψ : ψ.total = gt) (sq : CommSq i gs gt i)
    (χ : (selfNearbyModel j i).nearbyCycles Λ ⋙ L((gs)^*⟦Λ⟧) ⟶
      L((gt)^*⟦Λ⟧) ⋙ (selfNearbyModel j i).nearbyCycles Λ) (hχ : χ = ψ.pullbackExchange Λ)
    (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1})
      (condensedRingObj Λ Z))) (d : L((gt)^*⟦Λ⟧).obj C ⟶ C) :
    L((gs)^*⟦Λ⟧).map (selfModelSpecialization Λ j i C) ≫ χ.app C ≫
        ((selfNearbyModel j i).nearbyCycles Λ).map d =
      (pullbackSquareComparison Λ sq).hom.app C ≫ L((i)^*⟦Λ⟧).map d ≫
        selfModelSpecialization Λ j i C := by
  subst hχ
  have h₁ := selfModelSpecialization_pullbackExchange Λ j i j i ψ hψ sq C
  have h₂ := selfModelSpecialization_naturality Λ j i d
  rw [reassoc_of% h₁, h₂]

end SelfModel

section BaseChange

variable {X Y X' Y' X'' Y'' : Scheme.{u}} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} {h : Y'' ⟶ Y'} {f'' : X'' ⟶ Y''} {h' : X'' ⟶ X'}

/-- **Pasting of base change maps.** For two horizontally pasted squares `sq₁`, `sq₂` and the
outer square `sq` with edges `G = h ≫ g` and `G' = h' ≫ g'` (given up to equality), the base
change map of `sq` is `Lh^*` of that of `sq₁` followed by that of `sq₂`, up to the composition
isomorphisms of the derived pullbacks. -/
theorem baseChangeMap_app_paste_of_eq (sq₁ : CommSq g' f' f g) (sq₂ : CommSq h' f'' f' h)
    {G : Y'' ⟶ Y} {G' : X'' ⟶ X} (hG : h ≫ g = G) (hG' : h' ≫ g' = G')
    (sq : CommSq G' f'' f G)
    (β₂ : R((f')_*⟦Λ⟧) ⋙ L((h)^*⟦Λ⟧) ⟶ L((h')^*⟦Λ⟧) ⋙ R((f'')_*⟦Λ⟧))
    (hβ₂ : β₂ = baseChangeMap Λ sq₂)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    L((h)^*⟦Λ⟧).map ((baseChangeMap Λ sq₁).app K) ≫
        β₂.app (L((g')^*⟦Λ⟧).obj K) ≫
        R((f'')_*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hG').inv.app K) =
      (leftDerivedUpperStarCompOfEq Λ hG).inv.app (R((f)_*⟦Λ⟧).obj K) ≫
        (baseChangeMap Λ sq).app K := by
  subst hβ₂ hG hG'
  have hp := pullbackSquareComparison_paste Λ sq₁ sq₂ sq
  natApp_at hp
  natApp_goal
  exact_aux exchangeRight_app_paste_inv (derivedUpperStarLowerStarAdjunction Λ f)
    (derivedUpperStarLowerStarAdjunction Λ f') (derivedUpperStarLowerStarAdjunction Λ f'')
    (pullbackSquareComparison Λ sq₁) (pullbackSquareComparison Λ sq₂)
    (pullbackSquareComparison Λ sq) (leftDerivedUpperStarComp Λ h g)
    (leftDerivedUpperStarComp Λ h' g') hp
    (baseChangeMap Λ sq₁) rfl (baseChangeMap Λ sq₂) rfl (baseChangeMap Λ sq) rfl
    (leftDerivedUpperStarCompOfEq Λ rfl) rfl (leftDerivedUpperStarCompOfEq Λ rfl) rfl K

variable {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ'] [IsCommMonObj Λ']
  (α : Λ ⟶ Λ') [IsMonHom α]

/-- **Base change maps commute with derived extension of scalars.** For a commutative square `sq`
and a morphism `α : Λ ⟶ Λ'` of commutative coefficient rings, the base change maps of `sq` with
coefficients `Λ` and `Λ'` correspond under the comparisons `derivedUpperStarExtendScalarsIso α`
of the derived pullbacks and `derivedUpperStarExtendScalarsPushHom α` of the derived
pushforwards. -/
theorem baseChangeMap_app_extendScalars (sq : CommSq g' f' f g)
    (β : R((f)_*⟦Λ⟧) ⋙ L((g)^*⟦Λ⟧) ⟶ L((g')^*⟦Λ⟧) ⋙ R((f')_*⟦Λ⟧)) (hβ : β = baseChangeMap Λ sq)
    (β' : R((f)_*⟦Λ'⟧) ⋙ L((g)^*⟦Λ'⟧) ⟶ L((g')^*⟦Λ'⟧) ⋙ R((f')_*⟦Λ'⟧))
    (hβ' : β' = baseChangeMap Λ' sq)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))) :
    (L(Mod.extendScalars (coefficientMap α Y'))).map (β.app K) ≫
        (derivedUpperStarExtendScalarsPushHom α f').app (L((g')^*⟦Λ⟧).obj K) ≫
        R((f')_*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsIso α g').hom.app K) =
      (derivedUpperStarExtendScalarsIso α g).hom.app (R((f)_*⟦Λ⟧).obj K) ≫
        L((g)^*⟦Λ'⟧).map ((derivedUpperStarExtendScalarsPushHom α f).app K) ≫
        β'.app ((L(Mod.extendScalars (coefficientMap α X))).obj K) := by
  subst hβ hβ'
  have hc := derivedUpperStarExtendScalarsIso_cube α sq
    (derivedUpperStarExtendScalarsIsoCompCoherence α _ _)
    (derivedUpperStarExtendScalarsIsoCompCoherence α _ _)
  natApp_at hc
  natApp_goal
  exact_aux (mateEquiv_app_cube_of_iso (derivedUpperStarLowerStarAdjunction Λ f)
    (derivedUpperStarLowerStarAdjunction Λ f') (derivedUpperStarLowerStarAdjunction Λ' f)
    (derivedUpperStarLowerStarAdjunction Λ' f') (pullbackSquareComparison Λ sq).hom
    (pullbackSquareComparison Λ' sq).hom (derivedUpperStarExtendScalarsIso α f).inv
    (derivedUpperStarExtendScalarsIso α f').inv
    (derivedUpperStarExtendScalarsIso α g) (derivedUpperStarExtendScalarsIso α g') hc _ rfl _ rfl
    (baseChangeMap Λ sq) (Adjunction.exchangeRight_eq_mateEquiv _ _ _)
    (baseChangeMap Λ' sq) (Adjunction.exchangeRight_eq_mateEquiv _ _ _) K)

end BaseChange

end Langlands.Henniart.Laumon
