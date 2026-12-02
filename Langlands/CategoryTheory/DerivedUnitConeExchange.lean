import Langlands.CategoryTheory.DerivedConeExchange
import Langlands.CategoryTheory.DerivedCounitOnComplexes
import Langlands.CategoryTheory.DerivedUnitCone

/-!
# Exchange of the derived cone triangles of units
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

section ChainLevel

variable {𝒜 𝒢 𝒮 𝒜' 𝒢' 𝒮' : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮] [Category* 𝒜']
  [Category* 𝒢'] [Category* 𝒮'] [Abelian 𝒜] [Abelian 𝒢] [Abelian 𝒮] [Abelian 𝒜'] [Abelian 𝒢']
  [Abelian 𝒮']
  {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {i' : 𝒜' ⥤ 𝒮'} {j' : 𝒜' ⥤ 𝒢'} {r' : 𝒢' ⥤ 𝒜'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  {t : 𝒜 ⥤ 𝒜'} {s : 𝒮 ⥤ 𝒮'} {g : 𝒢 ⥤ 𝒢'}
  (a : i ⋙ s ⟶ t ⋙ i') (c : t ⋙ j' ≅ j ⋙ g)

/-- The exchange of the targets `i ∘ r ∘ j` of the units: `a` at `r j`, followed by `i'` of the
mate of `c` and of the inverse of `c`. -/
def unitExchangeSnd : ((j ⋙ r) ⋙ i) ⋙ s ⟶ t ⋙ ((j' ⋙ r') ⋙ i') :=
  Functor.whiskerLeft (j ⋙ r) a ≫
    Functor.whiskerRight (Functor.whiskerLeft j (mateEquiv adj adj' c.hom) ≫
      Functor.whiskerRight c.inv r') i'

omit [Abelian 𝒜] [Abelian 𝒢] [Abelian 𝒮] [Abelian 𝒜'] [Abelian 𝒢'] [Abelian 𝒮'] [i.Additive]
  [j.Additive] [r.Additive] [i'.Additive] [j'.Additive] [r'.Additive] in
theorem unitExchangeSnd_app (M : 𝒜) :
    (unitExchangeSnd adj adj' a c).app M =
      a.app (r.obj (j.obj M)) ≫
        i'.map ((mateEquiv adj adj' c.hom).app (j.obj M) ≫ r'.map (c.inv.app M)) :=
  rfl

omit [Abelian 𝒜] [Abelian 𝒢] [Abelian 𝒮] [Abelian 𝒜'] [Abelian 𝒢'] [Abelian 𝒮'] [i.Additive]
  [j.Additive] [r.Additive] [i'.Additive] [j'.Additive] [r'.Additive] in
theorem unitExchange_comm :
    Functor.whiskerRight (whiskeredUnit i adj) s ≫ unitExchangeSnd adj adj' a c =
      a ≫ Functor.whiskerLeft t (whiskeredUnit i' adj') := by
  ext M
  have h₁ : s.map (i.map (adj.unit.app M)) ≫ a.app (r.obj (j.obj M)) =
      a.app M ≫ i'.map (t.map (adj.unit.app M)) := a.naturality (adj.unit.app M)
  have h₂ := unit_mateEquiv adj adj' c.hom M
  have h₃ : r'.map (c.hom.app M) ≫ r'.map (c.inv.app M) = 𝟙 _ := by
    rw [← r'.map_comp, Iso.hom_inv_id_app, r'.map_id]
  change s.map (i.map (adj.unit.app M)) ≫ (unitExchangeSnd adj adj' a c).app M =
    a.app M ≫ i'.map (adj'.unit.app (t.obj M))
  rw [unitExchangeSnd_app, reassoc_of% h₁, ← i'.map_comp, reassoc_of% h₂, h₃]
  exact congrArg (fun x => a.app M ≫ i'.map x) (Category.comp_id _)

end ChainLevel

private lemma hom₁_assemble {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (G : 𝒞 ⥤ 𝒟)
    {A B Cq : 𝒞} {P P' R R' T : 𝒟} {ei : A ⟶ B} {f : B ⟶ Cq} {oq : A ⟶ Cq}
    {Ex₁ : G.obj B ⟶ P} {cg : P ⟶ P'} {f' : P' ⟶ T} {κ : G.obj Cq ⟶ T} {e' : P ⟶ R}
    {lg : R ⟶ R'} {e'' : P' ⟶ R'} {oq' : R' ⟶ T} {La : G.obj A ⟶ R}
    (hei : ei ≫ f = oq) (happ : Ex₁ ≫ cg ≫ f' = G.map f ≫ κ) (hn : cg ≫ e'' = e' ≫ lg)
    (hfac : e'' ≫ oq' = f') (hLa : La ≫ lg ≫ oq' = G.map oq ≫ κ) :
    (G.map ei ≫ Ex₁ ≫ e') ≫ lg ≫ oq' = La ≫ lg ≫ oq' := by
  rw [hLa, ← hei, G.map_comp]
  simp only [Category.assoc]
  rw [← happ, ← hfac, reassoc_of% hn]

section Compat

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
  {P : C ⥤ D} {R : D ⥤ C} [P.Additive] [R.Additive] (adj : P ⊣ R)
  {LP : DerivedCategory C ⥤ DerivedCategory D}
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (dadj : LP ⊣ R.rightDerivedFunctor)

/-- The unit of a derived adjunction is compatible with the unit of `adj` on the homotopy
category. -/
def UnitCompat : Prop :=
  ∀ X : HomotopyCategory C (ComplexShape.up ℤ),
    dadj.unit.app (DerivedCategory.Qh.obj X) ≫ R.rightDerivedFunctor.map (α.hom.app X) =
      DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app X) ≫
        R.rightDerivedFunctorUnit.app ((P.mapHomotopyCategory (ComplexShape.up ℤ)).obj X)

/-- The counit of a derived adjunction is compatible with the counit of `adj` on the homotopy
category. -/
def CounitCompat : Prop :=
  ∀ Y : HomotopyCategory D (ComplexShape.up ℤ),
    LP.map (R.rightDerivedFunctorUnit.app Y) ≫ dadj.counit.app (DerivedCategory.Qh.obj Y) =
      α.hom.app ((R.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
        DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y)

end Compat

section Mate

theorem mateEquiv_app_eq {C D E F : Type*} [Category* C] [Category* D] [Category* E]
    [Category* F] {G : C ⥤ E} {H : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (d : D) :
    (mateEquiv adj₁ adj₂ α).app d = adj₂.unit.app (G.obj (R₁.obj d)) ≫
      R₂.map (α.app (R₁.obj d)) ≫ R₂.map (H.map (adj₁.counit.app d)) := by
  simp [mateEquiv_apply]

private lemma mate_assemble {𝒟₀ 𝒟₁ 𝒟₂ : Type*} [Category* 𝒟₀] [Category* 𝒟₁] [Category* 𝒟₂]
    (G₁ : 𝒟₁ ⥤ 𝒟₀) (G₂ : 𝒟₂ ⥤ 𝒟₁)
    {X₀ X₁ X₂ X₃ X₄ : 𝒟₀} {Y₀ Y₁ Y₂ Y₃ Y₄ Y₅ : 𝒟₁} {Z₀ Z₁ Z₂ Z₃ : 𝒟₂}
    {ρi : X₀ ⟶ X₁} {u₁ : X₁ ⟶ G₁.obj Y₀} {u₀ : X₀ ⟶ G₁.obj Y₁} {m₁ : Y₁ ⟶ Y₀}
    {lcR : Y₀ ⟶ G₂.obj Z₀} {ε : Z₀ ⟶ Z₁} {γgJ : G₂.obj Z₁ ⟶ Y₂} {ρ'g : G₁.obj Y₂ ⟶ X₂}
    {γK : X₀ ⟶ X₃} {uQ : X₃ ⟶ G₁.obj Y₃} {Ljγ : Y₁ ⟶ Y₃} {oQj' : Y₃ ⟶ Y₄}
    {QunitCh : X₃ ⟶ X₄} {ρ'jinv : X₄ ⟶ G₁.obj Y₄} {lcQ : Y₁ ⟶ G₂.obj Z₂} {m₂ : Z₂ ⟶ Z₀}
    {oQj : Z₂ ⟶ Z₃} {Qε : Z₃ ⟶ Z₁} {γgjK : G₂.obj Z₃ ⟶ Y₅} {Qc : Y₄ ⟶ Y₅} {Qgε : Y₅ ⟶ Y₂}
    {Qh : Y₄ ⟶ Y₂} {ρ'jhom : G₁.obj Y₄ ⟶ X₄} {Qr'h : X₄ ⟶ X₂}
    (h₁ : ρi ≫ u₁ = u₀ ≫ G₁.map m₁) (h₂ : u₀ ≫ G₁.map Ljγ = γK ≫ uQ)
    (h₃ : uQ ≫ G₁.map oQj' = QunitCh ≫ ρ'jinv) (h₄ : m₁ ≫ lcR = lcQ ≫ G₂.map m₂)
    (h₅ : lcQ ≫ G₂.map oQj ≫ γgjK = Ljγ ≫ oQj' ≫ Qc) (h₆ : m₂ ≫ ε = oQj ≫ Qε)
    (h₇ : G₂.map Qε ≫ γgJ = γgjK ≫ Qgε) (h₈ : G₁.map Qh ≫ ρ'g = ρ'jhom ≫ Qr'h)
    (hh : Qc ≫ Qgε = Qh) (hρ : ρ'jinv ≫ ρ'jhom = 𝟙 _) :
    ρi ≫ (u₁ ≫ G₁.map lcR ≫ G₁.map (G₂.map ε)) ≫ G₁.map γgJ ≫ ρ'g =
      γK ≫ QunitCh ≫ Qr'h := by
  have e₁ : m₁ ≫ lcR ≫ G₂.map ε ≫ γgJ = Ljγ ≫ oQj' ≫ Qh := by
    rw [reassoc_of% h₄, ← G₂.map_comp_assoc, h₆, G₂.map_comp_assoc, h₇, reassoc_of% h₅, ← hh]
  calc ρi ≫ (u₁ ≫ G₁.map lcR ≫ G₁.map (G₂.map ε)) ≫ G₁.map γgJ ≫ ρ'g
      = u₀ ≫ G₁.map (m₁ ≫ lcR ≫ G₂.map ε ≫ γgJ) ≫ ρ'g := by
        simp only [Category.assoc, Functor.map_comp]
        rw [reassoc_of% h₁]
    _ = γK ≫ QunitCh ≫ Qr'h := by
        rw [e₁, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
          reassoc_of% h₂, reassoc_of% h₃, h₈, reassoc_of% hρ]

variable {𝒜 𝒢 𝒜' 𝒢' : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒜'] [Category* 𝒢']
  [Abelian 𝒜] [Abelian 𝒢] [Abelian 𝒜'] [Abelian 𝒢'] [HasDerivedCategory 𝒜]
  [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒜'] [HasDerivedCategory 𝒢']
  [HasKInjectiveResolutions 𝒢] [HasKInjectiveResolutions 𝒢']
  {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [j.Additive] [r.Additive] (adj : j ⊣ r)
  {j' : 𝒜' ⥤ 𝒢'} {r' : 𝒢' ⥤ 𝒜'} [j'.Additive] [r'.Additive] (adj' : j' ⊣ r')
  {t : 𝒜 ⥤ 𝒜'} {g : 𝒢 ⥤ 𝒢'} [t.Additive] [g.Additive]
  [r.PreservesKInjectiveComplexes] [t.PreservesKInjectiveComplexes]
  [j'.PreservesKInjectiveComplexes] [g.PreservesKInjectiveComplexes]
  (c : t ⋙ j' ⟶ j ⋙ g)
  {Lj : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒢}
  (αj : DerivedCategory.Qh ⋙ Lj ≅
    j.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lj' : DerivedCategory 𝒜' ⥤ DerivedCategory 𝒢'}
  (αj' : DerivedCategory.Qh ⋙ Lj' ≅
    j'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (dadj : Lj ⊣ r.rightDerivedFunctor) (dadj' : Lj' ⊣ r'.rightDerivedFunctor)
  {Lt : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜'}
  (γt : DerivedCategory.Q ⋙ Lt ≅
    t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Lg : DerivedCategory 𝒢 ⥤ DerivedCategory 𝒢'}
  (γg : DerivedCategory.Q ⋙ Lg ≅
    g.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  (Lc : Lt ⋙ Lj' ⟶ Lj ⋙ Lg)

omit [HasDerivedCategory 𝒜] [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒜']
  [HasDerivedCategory 𝒢'] [HasKInjectiveResolutions 𝒢] [HasKInjectiveResolutions 𝒢']
  [r.PreservesKInjectiveComplexes] [t.PreservesKInjectiveComplexes]
  [j'.PreservesKInjectiveComplexes] [g.PreservesKInjectiveComplexes] in
/-- The mate of `c` on complexes, degreewise. -/
theorem mapHomologicalComplex_mateEquiv_app (J : CochainComplex 𝒢 ℤ) :
    (NatTrans.mapHomologicalComplex (mateEquiv adj adj' c) (ComplexShape.up ℤ)).app J =
      (adj'.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        (r'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((NatTrans.mapHomologicalComplex c (ComplexShape.up ℤ)).app
            ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        (r'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((g.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)) :=
  HomologicalComplex.hom_ext _ _ fun n => mateEquiv_app_eq adj adj' c (J.X n)

omit [HasKInjectiveResolutions 𝒢] [HasKInjectiveResolutions 𝒢'] [r.PreservesKInjectiveComplexes]
  [t.PreservesKInjectiveComplexes] [j'.PreservesKInjectiveComplexes]
  [g.PreservesKInjectiveComplexes] in
/-- A natural transformation `Lc : Lt ⋙ Lj' ⟶ Lj ⋙ Lg` is computed on complexes by `c`. -/
def JRealization : Prop :=
  ∀ K : CochainComplex 𝒜 ℤ, Lc.app (DerivedCategory.Q.obj K) ≫
      Lg.map (objQIso j Lj αj K).hom ≫
        γg.hom.app ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
    Lj'.map (γt.hom.app K) ≫
      (objQIso j' Lj' αj' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c (ComplexShape.up ℤ)).app K)

/-- **The derived mate on K-injective complexes**: if `Lc : Lt ⋙ Lj' ⟶ Lj ⋙ Lg` is computed on
complexes by `c`, then on a K-injective complex `J` the mate of `Lc` under the derived adjunctions
is computed by the mate of `c`. -/
theorem mateEquiv_app_Q
    (hη' : UnitCompat adj' αj' dadj')
    (hε : CounitCompat adj αj dadj)
    (hLc : JRealization c αj αj' γt γg Lc)
    (J : CochainComplex 𝒢 ℤ) [J.IsKInjective] :
    Lt.map (r.rightDerivedFunctorObjQIso J).inv ≫
        (mateEquiv dadj dadj' Lc).app (DerivedCategory.Q.obj J) ≫
        r'.rightDerivedFunctor.map (γg.hom.app J) ≫
        (r'.rightDerivedFunctorObjQIso ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)).hom =
      γt.hom.app ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
        DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (mateEquiv adj adj' c) (ComplexShape.up ℤ)).app J) := by
  have : CochainComplex.IsKInjective ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((𝟭 (CochainComplex 𝒢 ℤ)).obj J)) :=
    (inferInstance : CochainComplex.IsKInjective ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))
  have : CochainComplex.IsKInjective (((t ⋙ j').mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) :=
    (inferInstance : CochainComplex.IsKInjective ((j'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))))
  have h₁ := dadj'.unit.naturality (Lt.map (r.rightDerivedFunctorObjQIso J).inv)
  have h₂ := dadj'.unit.naturality
    (γt.hom.app ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))
  have h₃ := unit_app_Q adj' αj' dadj' hη' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))
  have h₄ := Lc.naturality (r.rightDerivedFunctorObjQIso J).inv
  have h₆ := counit_app_Q adj αj dadj hε J
  have h₇ := γg.hom.naturality ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)
  have h₈ := rightDerivedFunctorObjQIso_hom_naturality r'
    ((NatTrans.mapHomologicalComplex c (ComplexShape.up ℤ)).app
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
      (g.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J))
  rw [mateEquiv_app_eq, mapHomologicalComplex_mateEquiv_app, DerivedCategory.Q.map_comp,
    DerivedCategory.Q.map_comp]
  exact mate_assemble r'.rightDerivedFunctor Lg h₁ h₂.symm h₃ h₄ (hLc _) h₆ h₇
    (h₈.trans (congrArg (_ ≫ ·) ((congrArg DerivedCategory.Q.map
      ((r'.mapHomologicalComplex (ComplexShape.up ℤ)).map_comp _ _)).trans
        (DerivedCategory.Q.map_comp _ _))))
    (DerivedCategory.Q.map_comp _ _).symm (Iso.inv_hom_id _)

end Mate

private lemma core_assemble {𝒟₀ 𝒟₁ : Type*} [Category* 𝒟₀] [Category* 𝒟₁] (G₁ : 𝒟₁ ⥤ 𝒟₀)
    {A₀ A₁ A₂ A₃ A₄ A₅ : 𝒟₀} {B₀ B₁ B₂ B₃ B₄ B₅ : 𝒟₁}
    {x₁ : A₀ ⟶ A₁} {x₂ : A₁ ⟶ A₂} {x₂' : A₂ ⟶ A₁} {γ : A₂ ⟶ A₃} {qm : A₃ ⟶ A₄} {qr : A₄ ⟶ A₅}
    {qf : A₃ ⟶ A₅} {mL : A₀ ⟶ G₁.obj B₀} {mL' : A₁ ⟶ G₁.obj B₁} {ρ'g : G₁.obj B₂ ⟶ A₄}
    {ρ'j : G₁.obj B₄ ⟶ A₅} {lgo : B₀ ⟶ B₁} {γg : B₁ ⟶ B₂} {qci : B₂ ⟶ B₄} {lci : B₀ ⟶ B₃}
    {ljg : B₃ ⟶ B₅} {oqj' : B₅ ⟶ B₄}
    (hmate : x₂' ≫ mL' ≫ G₁.map γg ≫ ρ'g = γ ≫ qm) (hinv : x₂ ≫ x₂' = 𝟙 _)
    (hnat : x₁ ≫ mL' = mL ≫ G₁.map lgo) (hci : lci ≫ ljg ≫ oqj' = lgo ≫ γg ≫ qci)
    (hρ' : G₁.map qci ≫ ρ'j = ρ'g ≫ qr) (hqf : qm ≫ qr = qf) :
    (x₁ ≫ x₂) ≫ γ ≫ qf = (mL ≫ G₁.map lci) ≫ G₁.map ljg ≫ G₁.map oqj' ≫ ρ'j := by
  have e : G₁.map lci ≫ G₁.map ljg ≫ G₁.map oqj' ≫ ρ'j = G₁.map lgo ≫ G₁.map γg ≫ ρ'g ≫ qr := by
    rw [← G₁.map_comp_assoc, ← G₁.map_comp_assoc, Category.assoc, hci, G₁.map_comp_assoc,
      G₁.map_comp_assoc, hρ']
  rw [Category.assoc, Category.assoc, e, ← reassoc_of% hnat, ← hqf, ← reassoc_of% hmate,
    reassoc_of% hinv]

private lemma snd_assemble {𝒞 𝒟 𝒜 : Type*} [Category* 𝒞] [Category* 𝒟] [Category* 𝒜]
    (G : 𝒞 ⥤ 𝒟) (H : 𝒜 ⥤ 𝒟) {U₀ U₁ U₂ : 𝒞} {V₀ V₁ V₂ V₃ V₄ V₅ : 𝒜} {T₀ T₁ T₂ : 𝒟}
    {La₁ : G.obj U₀ ⟶ H.obj V₀} {La₂ : G.obj U₁ ⟶ H.obj V₁} {lpp : U₀ ⟶ U₁} {oqi : U₁ ⟶ U₂}
    {ptp : V₀ ⟶ V₁} {γr : V₁ ⟶ V₂} {qf : V₂ ⟶ V₃} {oqi' : H.obj V₂ ⟶ T₀} {oqi'' : H.obj V₃ ⟶ T₁}
    {γs' : G.obj U₂ ⟶ T₂} {qa : T₂ ⟶ T₀} {qif : T₀ ⟶ T₁} {qb : T₂ ⟶ T₁}
    {mc : V₀ ⟶ V₄} {mg : V₄ ⟶ V₅} {ppt' : V₅ ⟶ V₃}
    (ha : La₁ ≫ H.map ptp = G.map lpp ≫ La₂) (hb : La₂ ≫ H.map γr ≫ oqi' = G.map oqi ≫ γs' ≫ qa)
    (hc : H.map qf ≫ oqi'' = oqi' ≫ qif) (hd : ptp ≫ γr ≫ qf = mc ≫ mg ≫ ppt')
    (hq : qa ≫ qif = qb) :
    (La₁ ≫ H.map mc) ≫ H.map mg ≫ H.map ppt' ≫ oqi'' = G.map (lpp ≫ oqi) ≫ γs' ≫ qb := by
  have e : H.map mc ≫ H.map mg ≫ H.map ppt' ≫ oqi'' =
      H.map ptp ≫ H.map γr ≫ oqi' ≫ qif := by
    rw [← H.map_comp_assoc, ← H.map_comp_assoc, Category.assoc, ← hd, H.map_comp_assoc,
      H.map_comp_assoc, hc]
  rw [Category.assoc, e, reassoc_of% ha, reassoc_of% hb, G.map_comp_assoc, hq]

private lemma inv_realization {𝒞 : Type*} [Category* 𝒞] {X Y Z Z' Z'' : 𝒞} (e : X ≅ Y)
    {u : Y ⟶ Z} {v₁ : X ⟶ Z''} {v₂ : Z'' ⟶ Z'} {w : Z' ⟶ Z} {w' : Z ⟶ Z'} (hw : w ≫ w' = 𝟙 _)
    (h : e.hom ≫ u = v₁ ≫ v₂ ≫ w) : e.inv ≫ v₁ ≫ v₂ = u ≫ w' := by
  have h' := reassoc_of% h
  calc e.inv ≫ v₁ ≫ v₂ = e.inv ≫ v₁ ≫ v₂ ≫ w ≫ w' := by rw [hw, Category.comp_id]
    _ = u ≫ w' := by rw [← h', e.inv_hom_id_assoc]

section Derived

variable {𝒜 𝒢 𝒮 𝒜' 𝒢' 𝒮' : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮] [Category* 𝒜']
  [Category* 𝒢'] [Category* 𝒮'] [Abelian 𝒜] [Abelian 𝒢] [Abelian 𝒮] [Abelian 𝒜'] [Abelian 𝒢']
  [Abelian 𝒮'] [HasDerivedCategory 𝒜] [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒮]
  [HasDerivedCategory 𝒜'] [HasDerivedCategory 𝒢'] [HasDerivedCategory 𝒮']
  [HasKInjectiveResolutions 𝒜] [HasKInjectiveResolutions 𝒢] [HasKInjectiveResolutions 𝒜']
  [HasKInjectiveResolutions 𝒢']
  {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {i' : 𝒜' ⥤ 𝒮'} {j' : 𝒜' ⥤ 𝒢'} {r' : 𝒢' ⥤ 𝒜'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  {t : 𝒜 ⥤ 𝒜'} {s : 𝒮 ⥤ 𝒮'} {g : 𝒢 ⥤ 𝒢'} [t.Additive] [s.Additive] [g.Additive]
  [t.PreservesKInjectiveComplexes]
  (a : i ⋙ s ⟶ t ⋙ i') (c : t ⋙ j' ≅ j ⋙ g)
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Li' : DerivedCategory 𝒜' ⥤ DerivedCategory 𝒮'}
  (αi' : DerivedCategory.Qh ⋙ Li' ≅
    i'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lt : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒜'}
  (γt : DerivedCategory.Q ⋙ Lt ≅
    t.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  {Ls : DerivedCategory 𝒮 ⥤ DerivedCategory 𝒮'} [Ls.CommShift ℤ]
  (γs : DerivedCategory.Q ⋙ Ls ≅
    s.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  [NatTrans.CommShift γs.hom ℤ]


omit [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒢'] [HasKInjectiveResolutions 𝒢]
  [HasKInjectiveResolutions 𝒢'] [g.Additive] [HasKInjectiveResolutions 𝒜]
  [HasKInjectiveResolutions 𝒜'] [t.PreservesKInjectiveComplexes] [Ls.CommShift ℤ]
  [NatTrans.CommShift γs.hom ℤ] in
/-- A natural transformation `La : Li ⋙ Ls ⟶ Lt ⋙ Li'` is computed on complexes by `a`, through
the identifications `γt`, `γs` and `objQIso`. -/
def FstRealization (La : Li ⋙ Ls ⟶ Lt ⋙ Li') : Prop :=
  ∀ K : CochainComplex 𝒜 ℤ, La.app (DerivedCategory.Q.obj K) ≫ Li'.map (γt.hom.app K) ≫
      (objQIso i' Li' αi' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).hom =
    Ls.map (objQIso i Li αi K).hom ≫
      γs.hom.app ((i.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app K)

omit [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒢'] [HasKInjectiveResolutions 𝒢]
  [HasKInjectiveResolutions 𝒢'] [g.Additive] in
/-- **The first component of the exchange of the cone triangles of units**: under the
identifications of the first vertices with `Li` and `Li'`, it is a natural transformation
`La : Li ⋙ Ls ⟶ Lt ⋙ Li'` computed on complexes by `a`. -/
theorem unitConeExchange_hom₁ (La : Li ⋙ Ls ⟶ Lt ⋙ Li')
    (hLa : FstRealization a αi αi' γt γs La)
    (X : DerivedCategory 𝒜) :
    Ls.map ((unitConeπ₁Iso adj αi).inv.app X) ≫
        ((derivedConeTriangleExchange (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
          (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs).app X).hom₁ ≫
        (unitConeπ₁Iso adj' αi').hom.app (Lt.obj X) = La.app X := by
  let E := derivedConeTriangleExchange (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
    (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs
  have key : ∀ (I : CochainComplex 𝒜 ℤ) [I.IsKInjective],
      Ls.map ((unitConeπ₁Iso adj αi).inv.app (DerivedCategory.Q.obj I)) ≫
        (E.app (DerivedCategory.Q.obj I)).hom₁ ≫
        (unitConeπ₁Iso adj' αi').hom.app (Lt.obj (DerivedCategory.Q.obj I)) =
      La.app (DerivedCategory.Q.obj I) := by
    intro I _
    refine (cancel_mono (Li'.map (γt.hom.app I) ≫ (objQIso i' Li' αi'
      ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom)).1 ?_
    have h₁ := unitConeπ₁Iso_hom_app adj αi I
    have hei : (unitConeπ₁Iso adj αi).inv.app (DerivedCategory.Q.obj I) ≫
        ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
          (CochainComplex.KInjectives.mk I)).hom₁ = (objQIso i Li αi I).hom := by
      refine (cancel_mono (objQIso i Li αi I).inv).1 ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans
        ((Iso.inv_hom_id_app _ _).trans (Iso.hom_inv_id _).symm))
    have h₁' := unitConeπ₁Iso_hom_app adj' αi' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    have hfac : (unitConeπ₁Iso adj' αi').hom.app (DerivedCategory.Q.obj
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
        (objQIso i' Li' αi' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom =
        ((derivedConeTriangleFac (whiskeredUnit i' adj')).hom.app (CochainComplex.KInjectives.mk
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))).hom₁ := by
      rw [h₁']
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))
    have hn := (unitConeπ₁Iso adj' αi').hom.naturality (γt.hom.app I)
    have hc := congrArg TriangleMorphism.hom₁ (derivedConeTriangleExchange_app_comp
      (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a (unitExchangeSnd adj adj' a c)
      (unitExchange_comm adj adj' a c) γt γs I)
    have hk := kInjectiveConeTriangleExchange_app_hom₁ (whiskeredUnit i adj)
      (whiskeredUnit i' adj') t s a (unitExchangeSnd adj adj' a c)
      (unitExchange_comm adj adj' a c) γs (CochainComplex.KInjectives.mk I)
    exact hom₁_assemble Ls hei (hc.trans (congrArg (_ ≫ ·) hk)) hn hfac (hLa I)
  have hφ := natTrans_ext_kInjective
    (φ := Functor.whiskerRight (unitConeπ₁Iso adj αi).inv Ls ≫
      Functor.whiskerRight E Triangle.π₁ ≫ Functor.whiskerLeft Lt (unitConeπ₁Iso adj' αi').hom)
    (ψ := La) (fun I _ => key I)
  exact congr_app hφ X

variable [j.PreservesKInjectiveComplexes] [j'.PreservesKInjectiveComplexes]
  [r.PreservesKInjectiveComplexes] [g.PreservesKInjectiveComplexes]
  {Lj : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒢}
  (αj : DerivedCategory.Qh ⋙ Lj ≅
    j.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lj' : DerivedCategory 𝒜' ⥤ DerivedCategory 𝒢'}
  (αj' : DerivedCategory.Qh ⋙ Lj' ≅
    j'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (dadj : Lj ⊣ r.rightDerivedFunctor) (dadj' : Lj' ⊣ r'.rightDerivedFunctor)
  {Lg : DerivedCategory 𝒢 ⥤ DerivedCategory 𝒢'}
  (γg : DerivedCategory.Q ⋙ Lg ≅
    g.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)

/-- The derived exchange of the targets `Li ∘ R(r) ∘ Lj` of the derived units, built from
`La : Li ⋙ Ls ⟶ Lt ⋙ Li'` and `Lc : Lt ⋙ Lj' ≅ Lj ⋙ Lg` as `unitExchangeSnd` is built from `a`
and `c`. -/
def derivedUnitExchangeSnd (La : Li ⋙ Ls ⟶ Lt ⋙ Li') (Lc : Lt ⋙ Lj' ≅ Lj ⋙ Lg) :
    (Lj ⋙ r.rightDerivedFunctor ⋙ Li) ⋙ Ls ⟶ Lt ⋙ (Lj' ⋙ r'.rightDerivedFunctor ⋙ Li') :=
  Functor.whiskerLeft (Lj ⋙ r.rightDerivedFunctor) La ≫
    Functor.whiskerRight (Functor.whiskerLeft Lj (mateEquiv dadj dadj' Lc.hom) ≫
      Functor.whiskerRight Lc.inv r'.rightDerivedFunctor) Li'

omit [HasKInjectiveResolutions 𝒜] [HasKInjectiveResolutions 𝒜'] [Ls.CommShift ℤ]
  [NatTrans.CommShift γs.hom ℤ] in
/-- `derivedUnitExchangeSnd` on the image of a K-injective complex is computed by
`unitExchangeSnd`. -/
theorem derivedUnitExchangeSnd_app_Q (La : Li ⋙ Ls ⟶ Lt ⋙ Li') (Lc : Lt ⋙ Lj' ≅ Lj ⋙ Lg)
    (hLa : FstRealization a αi αi' γt γs La)
    (hLc : JRealization c.hom αj αj' γt γg Lc.hom)
    (hη' : UnitCompat adj' αj' dadj')
    (hε : CounitCompat adj αj dadj)
    (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    (derivedUnitExchangeSnd dadj dadj' La Lc).app (DerivedCategory.Q.obj I) ≫
        (Lj' ⋙ r'.rightDerivedFunctor ⋙ Li').map (γt.hom.app I) ≫
        (nearbyKInjectiveIso αi' αj' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom =
      Ls.map (nearbyKInjectiveIso αi αj I).hom ≫
        γs.hom.app ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (unitExchangeSnd adj adj' a c)
          (ComplexShape.up ℤ)).app I) := by
  have : CochainComplex.IsKInjective (((j ⋙ g).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    (inferInstance : CochainComplex.IsKInjective ((g.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
  have : CochainComplex.IsKInjective (((t ⋙ j').mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    (inferInstance : CochainComplex.IsKInjective ((j'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
  have hw : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c.hom (ComplexShape.up ℤ)).app I) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app I) =
      𝟙 _ :=
    (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      (HomologicalComplex.hom_ext _ _ fun n => c.hom_inv_id_app (I.X n))).trans
        (DerivedCategory.Q.map_id _))
  have hci := inv_realization (Lc.app (DerivedCategory.Q.obj I)) hw (hLc I)
  have hmate := mateEquiv_app_Q adj adj' c.hom αj αj' dadj dadj' γt γg Lc.hom hη' hε hLc
    ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
  have hinv : Lt.map (r.rightDerivedFunctorObjQIso
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom ≫
      Lt.map (r.rightDerivedFunctorObjQIso
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).inv = 𝟙 _ :=
    (Lt.map_comp _ _).symm.trans ((congrArg Lt.map (Iso.hom_inv_id _)).trans (Lt.map_id _))
  have hnat := (mateEquiv dadj dadj' Lc.hom).naturality (objQIso j Lj αj I).hom
  have hρ' := rightDerivedFunctorObjQIso_hom_naturality r'
    ((NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app I)
  have hcore := core_assemble r'.rightDerivedFunctor hmate hinv hnat
    (hci.trans (Category.assoc _ _ _)) hρ'
    (DerivedCategory.Q.map_comp _ _).symm
  have hd := (congrArg (· ≫ _) (Lt.map_comp _ _)).trans hcore
  have hq : DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex a (ComplexShape.up ℤ)).app
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) ≫
      DerivedCategory.Q.map ((i'.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (mateEquiv adj adj' c.hom) (ComplexShape.up ℤ)).app
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
          (r'.mapHomologicalComplex (ComplexShape.up ℤ)).map
            ((NatTrans.mapHomologicalComplex c.inv (ComplexShape.up ℤ)).app I))) =
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (unitExchangeSnd adj adj' a c)
          (ComplexShape.up ℤ)).app I) :=
    (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map
      (HomologicalComplex.hom_ext _ _ fun _ => rfl))
  exact snd_assemble Ls Li' (La.naturality _).symm (hLa _)
    (objQIso_hom_naturality i' Li' αi' _) hd hq

/-- **The second component of the exchange of the cone triangles of units**: under the
identifications of the second vertices with `Li ∘ R(r) ∘ Lj` and `Li' ∘ R(r') ∘ Lj'`, it is the
derived exchange `derivedUnitExchangeSnd` of `La` and `Lc`, when these are computed on complexes
by `a` and `c`. -/
theorem unitConeExchange_hom₂ (La : Li ⋙ Ls ⟶ Lt ⋙ Li') (Lc : Lt ⋙ Lj' ≅ Lj ⋙ Lg)
    (hLa : FstRealization a αi αi' γt γs La)
    (hLc : JRealization c.hom αj αj' γt γg Lc.hom)
    (hη' : UnitCompat adj' αj' dadj')
    (hε : CounitCompat adj αj dadj)
    (X : DerivedCategory 𝒜) :
    Ls.map ((unitConeπ₂Iso adj αi αj).inv.app X) ≫
        ((derivedConeTriangleExchange (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
          (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs).app X).hom₂ ≫
        (unitConeπ₂Iso adj' αi' αj').hom.app (Lt.obj X) =
      (derivedUnitExchangeSnd dadj dadj' La Lc).app X := by
  let E := derivedConeTriangleExchange (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a
    (unitExchangeSnd adj adj' a c) (unitExchange_comm adj adj' a c) γt γs
  have key : ∀ (I : CochainComplex 𝒜 ℤ) [I.IsKInjective],
      Ls.map ((unitConeπ₂Iso adj αi αj).inv.app (DerivedCategory.Q.obj I)) ≫
        (E.app (DerivedCategory.Q.obj I)).hom₂ ≫
        (unitConeπ₂Iso adj' αi' αj').hom.app (Lt.obj (DerivedCategory.Q.obj I)) =
      (derivedUnitExchangeSnd dadj dadj' La Lc).app
        (DerivedCategory.Q.obj I) := by
    intro I _
    refine (cancel_mono ((Lj' ⋙ r'.rightDerivedFunctor ⋙ Li').map (γt.hom.app I) ≫
      (nearbyKInjectiveIso αi' αj' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom)).1 ?_
    have h₂ := unitConeπ₂Iso_hom_app adj αi αj I
    have hei : (unitConeπ₂Iso adj αi αj).inv.app (DerivedCategory.Q.obj I) ≫
        ((derivedConeTriangleFac (whiskeredUnit i adj)).hom.app
          (CochainComplex.KInjectives.mk I)).hom₂ = (nearbyKInjectiveIso αi αj I).hom := by
      refine (cancel_mono (nearbyKInjectiveIso αi αj I).inv).1 ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂.symm).trans
        ((Iso.inv_hom_id_app _ _).trans (Iso.hom_inv_id _).symm))
    have h₂' := unitConeπ₂Iso_hom_app adj' αi' αj'
      ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
    have hfac : (unitConeπ₂Iso adj' αi' αj').hom.app (DerivedCategory.Q.obj
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
        (nearbyKInjectiveIso αi' αj' ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).hom =
        ((derivedConeTriangleFac (whiskeredUnit i' adj')).hom.app (CochainComplex.KInjectives.mk
          ((t.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))).hom₂ := by
      rw [h₂']
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans
        (Category.comp_id _))
    have hn := (unitConeπ₂Iso adj' αi' αj').hom.naturality (γt.hom.app I)
    have hc := congrArg TriangleMorphism.hom₂ (derivedConeTriangleExchange_app_comp
      (whiskeredUnit i adj) (whiskeredUnit i' adj') t s a (unitExchangeSnd adj adj' a c)
      (unitExchange_comm adj adj' a c) γt γs I)
    have hk := kInjectiveConeTriangleExchange_app_hom₂ (whiskeredUnit i adj)
      (whiskeredUnit i' adj') t s a (unitExchangeSnd adj adj' a c)
      (unitExchange_comm adj adj' a c) γs (CochainComplex.KInjectives.mk I)
    exact hom₁_assemble Ls hei (hc.trans (congrArg (_ ≫ ·) hk)) hn hfac
      (derivedUnitExchangeSnd_app_Q adj adj' a c αi αi' γt γs αj αj' dadj dadj' γg La Lc hLa hLc
        hη' hε I)
  have hφ := natTrans_ext_kInjective
    (φ := Functor.whiskerRight (unitConeπ₂Iso adj αi αj).inv Ls ≫
      Functor.whiskerRight E Triangle.π₂ ≫
        Functor.whiskerLeft Lt (unitConeπ₂Iso adj' αi' αj').hom)
    (ψ := derivedUnitExchangeSnd dadj dadj' La Lc) (fun I _ => key I)
  exact congr_app hφ X

end Derived

end Langlands.DerivedCone
