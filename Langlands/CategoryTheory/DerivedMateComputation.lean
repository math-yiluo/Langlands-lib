import Langlands.CategoryTheory.DerivedUnitConeRestriction

/-!
# Computing derived mates on cochain complexes

The computation of a left-adjoint square gives a computation equation for
its right mate. The right-derived comparison maps are the computation
units at the two complexes.
-/

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Functor CategoryTheory.Limits

namespace Langlands.DerivedCone

open DerivedCategory

section Counit

variable {A J : Type*} [Category* A] [Category* J] [Abelian A] [Abelian J]
  [HasDerivedCategory A] [HasDerivedCategory J] [HasKInjectiveResolutions J]
  {j : A ⥤ J} {r : J ⥤ A} [j.Additive] [r.Additive] (adj : j ⊣ r)
  {Lj : DerivedCategory A ⥤ DerivedCategory J} (dadj : Lj ⊣ r.rightDerivedFunctor)
  (α : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)

/-- The transpose of the right-derived computation unit computes the counit on
every cochain complex. -/
theorem counit_comp_rightDerivedFunctorUnitQ (hε : CounitCompat adj α dadj)
    (I : CochainComplex J ℤ) :
    Lj.map (r.rightDerivedFunctorUnitQ I) ≫ dadj.counit.app (Q.obj I) =
      (objQIso j Lj α ((r.mapHomologicalComplex (.up ℤ)).obj I)).hom ≫
        Q.map ((adj.mapHomologicalComplex (.up ℤ)).counit.app I) := by
  have hn := dadj.counit.naturality ((quotientCompQhIso J).hom.app I)
  have hI := hε ((HomotopyCategory.quotient J (.up ℤ)).obj I)
  have hQ := quotientCompQhIso_hom_naturality
    ((adj.mapHomologicalComplex (.up ℤ)).counit.app I)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hn hQ
  erw [Adjunction.mapHomotopyCategory_counit_app_quotient] at hI
  rw [Functor.rightDerivedFunctorUnitQ, objQIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [hn, reassoc_of% hI, hQ]
  all_goals rfl

end Counit

section Mate

private theorem mate_app_computation {A B A' B' : Type*}
    [Category* A] [Category* B] [Category* A'] [Category* B']
    {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
    {G : A ⥤ A'} {H : B ⥤ B'} (a : L ⊣ R) (a' : L' ⊣ R') (θ : G ⋙ L' ⟶ L ⋙ H)
    {X : A} {Y : A'} {I : B} {J : B'} (u : X ⟶ R.obj I) (v : Y ⟶ R'.obj J)
    (s : G.obj X ⟶ Y) (t : H.obj I ⟶ J)
    (h : θ.app X ≫ H.map (L.map u ≫ a.counit.app I) ≫ t =
      L'.map s ≫ L'.map v ≫ a'.counit.app J) :
    G.map u ≫ (mateEquiv a a' θ).app I ≫ R'.map t = s ≫ v := by
  apply (a'.homEquiv _ _).symm.injective
  have ht := a'.counit.naturality t
  have hu := θ.naturality u
  have hm := mateEquiv_counit a a' θ I
  simp only [Functor.comp_map, Functor.id_map] at ht hu
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  rw [ht, reassoc_of% hm, reassoc_of% hu, ← H.map_comp_assoc, h]

variable {A J A' J' : Type*} [Category* A] [Category* J] [Category* A'] [Category* J']
  [Abelian A] [Abelian J] [Abelian A'] [Abelian J']
  [HasDerivedCategory A] [HasDerivedCategory J] [HasDerivedCategory A'] [HasDerivedCategory J']
  [HasKInjectiveResolutions J] [HasKInjectiveResolutions J']
  {j : A ⥤ J} {r : J ⥤ A} [j.Additive] [r.Additive] (a : j ⊣ r)
  {j' : A' ⥤ J'} {r' : J' ⥤ A'} [j'.Additive] [r'.Additive] (a' : j' ⊣ r')
  {t : A ⥤ A'} {g : J ⥤ J'} [t.Additive] [g.Additive]
  {Lj : DerivedCategory A ⥤ DerivedCategory J} (da : Lj ⊣ r.rightDerivedFunctor)
  {Lj' : DerivedCategory A' ⥤ DerivedCategory J'} (da' : Lj' ⊣ r'.rightDerivedFunctor)
  (α : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (α' : Qh ⋙ Lj' ≅ j'.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  {Lt : DerivedCategory A ⥤ DerivedCategory A'} {Lg : DerivedCategory J ⥤ DerivedCategory J'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (γg : Q ⋙ Lg ≅ g.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (c : t ⋙ j' ⟶ j ⋙ g) (Lc : Lt ⋙ Lj' ⟶ Lj ⋙ Lg)

/-- If `Lc` is computed by `c` on complexes, the computational right-derived units
intertwine their mates. -/
theorem computesExchange_mate (hc : JRealization c α α' γt γg Lc)
    (hε : CounitCompat a α da) (hε' : CounitCompat a' α' da') :
    ComputesExchange (mateEquiv a a' c) (mateEquiv da da' Lc) γg γt
      (rightDerivedUnitOnComplexes r) (rightDerivedUnitOnComplexes r') := by
  intro I
  dsimp only [rightDerivedUnitOnComplexes]
  let R := r.mapHomologicalComplex (.up ℤ)
  let R' := r'.mapHomologicalComplex (.up ℤ)
  let J' := j'.mapHomologicalComplex (.up ℤ)
  let G := g.mapHomologicalComplex (.up ℤ)
  let T := t.mapHomologicalComplex (.up ℤ)
  let β : T.obj (R.obj I) ⟶ R'.obj (G.obj I) :=
    (NatTrans.mapHomologicalComplex (mateEquiv a a' c) (.up ℤ)).app I
  let ε := (a.mapHomologicalComplex (.up ℤ)).counit.app I
  let ε' := (a'.mapHomologicalComplex (.up ℤ)).counit.app (G.obj I)
  have hβ : J'.map β ≫ ε' =
      (NatTrans.mapHomologicalComplex c (.up ℤ)).app (R.obj I) ≫ G.map ε := by
    apply HomologicalComplex.hom_ext
    intro n
    exact mateEquiv_counit a a' c (I.X n)
  have hγ : Lg.map (Q.map ε) ≫ γg.hom.app I =
      γg.hom.app ((j.mapHomologicalComplex (.up ℤ)).obj (R.obj I)) ≫ Q.map (G.map ε) :=
    γg.hom.naturality ε
  have hα : Lj'.map (Q.map β) ≫
      (objQIso j' Lj' α' ((r'.mapHomologicalComplex (.up ℤ)).obj (G.obj I))).hom =
      (objQIso j' Lj' α' ((t.mapHomologicalComplex (.up ℤ)).obj (R.obj I))).hom ≫
        Q.map ((j'.mapHomologicalComplex (.up ℤ)).map β) :=
    objQIso_hom_naturality j' Lj' α' β
  have h := hc (R.obj I)
  have key : Lt.map (r.rightDerivedFunctorUnitQ I) ≫ (mateEquiv da da' Lc).app (Q.obj I) ≫
      r'.rightDerivedFunctor.map (γg.hom.app I) =
      (γt.hom.app (R.obj I) ≫ Q.map β) ≫ r'.rightDerivedFunctorUnitQ (G.obj I) := by
    apply mate_app_computation da da' Lc
    rw [counit_comp_rightDerivedFunctorUnitQ a da α hε]
    erw [counit_comp_rightDerivedFunctorUnitQ a' da' α' hε']
    simp only [Functor.map_comp, Category.assoc]
    rw [hγ, reassoc_of% h, reassoc_of% hα, ← Q.map_comp, ← Q.map_comp, hβ]
  rw [Category.assoc] at key
  exact key

end Mate

section WhiskeredUnit

variable {A J S A' J' S' : Type*}
  [Category* A] [Category* J] [Category* S] [Category* A'] [Category* J'] [Category* S']
  [Abelian A] [Abelian J] [Abelian S] [Abelian A'] [Abelian J'] [Abelian S']
  [HasDerivedCategory A] [HasDerivedCategory J] [HasDerivedCategory S]
  [HasDerivedCategory A'] [HasDerivedCategory J'] [HasDerivedCategory S']
  [HasKInjectiveResolutions J] [HasKInjectiveResolutions J']
  {i : A ⥤ S} {j : A ⥤ J} {r : J ⥤ A} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {i' : A' ⥤ S'} {j' : A' ⥤ J'} {r' : J' ⥤ A'}
  [i'.Additive] [j'.Additive] [r'.Additive] (adj' : j' ⊣ r')
  {t : A ⥤ A'} {g : J ⥤ J'} {s : S ⥤ S'} [t.Additive] [g.Additive] [s.Additive]
  {Li : DerivedCategory A ⥤ DerivedCategory S}
  {Li' : DerivedCategory A' ⥤ DerivedCategory S'}
  {Lj : DerivedCategory A ⥤ DerivedCategory J}
  {Lj' : DerivedCategory A' ⥤ DerivedCategory J'}
  {Lt : DerivedCategory A ⥤ DerivedCategory A'}
  {Lg : DerivedCategory J ⥤ DerivedCategory J'}
  {Ls : DerivedCategory S ⥤ DerivedCategory S'}
  (dadj : Lj ⊣ r.rightDerivedFunctor) (dadj' : Lj' ⊣ r'.rightDerivedFunctor)
  (αi : Qh ⋙ Li ≅ i.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αi' : Qh ⋙ Li' ≅ i'.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αj : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αj' : Qh ⋙ Lj' ≅ j'.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (γg : Q ⋙ Lg ≅ g.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q)
  (a : i ⋙ s ⟶ t ⋙ i') (La : Li ⋙ Ls ⟶ Lt ⋙ Li')
  (c : t ⋙ j' ≅ j ⋙ g) (Lc : Lt ⋙ Lj' ≅ Lj ⋙ Lg)

/-- The exchange of the targets of specialization is computed by pasting
the generic pullback comparison, its right mate and the special pullback comparison. -/
theorem computesExchange_derivedUnitExchangeSnd
    (ha : FstRealization a αi αi' γt γs La)
    (hc : JRealization c.hom αj αj' γt γg Lc.hom)
    (hcInv : FstRealization c.inv αj αj' γt γg Lc.inv)
    (hε : CounitCompat adj αj dadj) (hε' : CounitCompat adj' αj' dadj') :
    ComputesExchange (unitExchangeSnd adj adj' a c) (derivedUnitExchangeSnd dadj dadj' La Lc) γt γs
      (nearbyUnitOnComplexes αi αj) (nearbyUnitOnComplexes αi' αj') := by
  have h₁ := computesExchange_of_fstRealization c.inv Lc.inv γt γg αj αj' hcInv
  have h₂ := computesExchange_mate adj adj' dadj dadj' αj αj' γt γg c.hom Lc.hom hc hε hε'
  have h₃ := computesExchange_of_fstRealization a La γt γs αi αi' ha
  rw [nearbyUnitOnComplexes_eq_paste αi αj, nearbyUnitOnComplexes_eq_paste αi' αj']
  exact computesExchange_paste (computesExchange_paste h₁ h₂) h₃

end WhiskeredUnit

end Langlands.DerivedCone
