import Langlands.CategoryTheory.DerivedUnitConeExchange
import Langlands.CategoryTheory.DerivedConeExchangeWithUnit
import Langlands.CategoryTheory.DerivedUnitConeComputation

/-!
# Vertex maps for exchanges of whiskered unit cones
-/

noncomputable section

universe w w'

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Pretriangulated

namespace Langlands.DerivedCone

open DerivedCategory CochainComplex CategoryTheory.Functor

section ComputationSquare

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [Abelian A] [Abelian B] [Abelian A'] [Abelian B']
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory A'] [HasDerivedCategory B']
  {F : A ⥤ B} {F' : A' ⥤ B'} {t : A ⥤ A'} {s : B ⥤ B'}
  [F.Additive] [F'.Additive] [t.Additive] [s.Additive]
  {LF : DerivedCategory A ⥤ DerivedCategory B} {LF' : DerivedCategory A' ⥤ DerivedCategory B'}
  {Lt : DerivedCategory A ⥤ DerivedCategory A'} {Ls : DerivedCategory B ⥤ DerivedCategory B'}

/-- A square on derived categories is compatible with a square on cochain complexes through
levelwise comparison isomorphisms on the vertical sides and computation maps on the horizontal
sides. -/
def ComputesExchange (e : F ⋙ s ⟶ t ⋙ F') (Le : LF ⋙ Ls ⟶ Lt ⋙ LF')
    (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (u : F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LF)
    (u' : F'.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LF') : Prop :=
  ∀ K, Ls.map (u.app K) ≫ Le.app (Q.obj K) ≫ LF'.map (γt.hom.app K) =
    γs.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
      Q.map ((NatTrans.mapHomologicalComplex e (.up ℤ)).app K) ≫
      u'.app ((t.mapHomologicalComplex (.up ℤ)).obj K)

private theorem reverse_unit_comparison {D : Type*} [Category* D]
    {A₀ B₀ C₀ E₀ : D} (p : A₀ ≅ B₀) (q : C₀ ≅ E₀)
    {a : B₀ ⟶ E₀} {b : A₀ ⟶ C₀} (h : b ≫ q.hom = p.hom ≫ a) :
    p.inv ≫ b = a ≫ q.inv := by
  rw [← cancel_mono q.hom, Category.assoc, h, Iso.inv_hom_id_assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- A realization of a square whose horizontal functors are computed levelwise gives the
corresponding computation equation for the inverse levelwise isomorphisms. -/
theorem computesExchange_of_fstRealization
    (e : F ⋙ s ⟶ t ⋙ F') (Le : LF ⋙ Ls ⟶ Lt ⋙ LF')
    (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q)
    (α : Qh ⋙ LF ≅ F.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (α' : Qh ⋙ LF' ≅ F'.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (h : FstRealization e α α' γt γs Le) :
    ComputesExchange e Le γt γs (objQNatIso F LF α).inv (objQNatIso F' LF' α').inv := by
  intro K
  exact (reverse_unit_comparison (Ls.mapIso (objQIso F LF α K))
      (objQIso F' LF' α' ((t.mapHomologicalComplex (.up ℤ)).obj K))
      ((Category.assoc _ _ _).trans (h K))).trans (Category.assoc _ _ _)

end ComputationSquare

section Pasting

variable {A B C A' B' C' : Type*} [Category* A] [Category* B] [Category* C]
  [Category* A'] [Category* B'] [Category* C'] [Abelian A] [Abelian B] [Abelian C]
  [Abelian A'] [Abelian B'] [Abelian C'] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory C] [HasDerivedCategory A'] [HasDerivedCategory B'] [HasDerivedCategory C']
  {F : A ⥤ B} {G : B ⥤ C} {F' : A' ⥤ B'} {G' : B' ⥤ C'} {t : A ⥤ A'} {m : B ⥤ B'}
  {s : C ⥤ C'} [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
  [t.Additive] [m.Additive] [s.Additive]
  {LF : DerivedCategory A ⥤ DerivedCategory B} {LG : DerivedCategory B ⥤ DerivedCategory C}
  {LF' : DerivedCategory A' ⥤ DerivedCategory B'} {LG' : DerivedCategory B' ⥤ DerivedCategory C'}
  {Lt : DerivedCategory A ⥤ DerivedCategory A'} {Lm : DerivedCategory B ⥤ DerivedCategory B'}
  {Ls : DerivedCategory C ⥤ DerivedCategory C'}
  {γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q}
  {γm : Q ⋙ Lm ≅ m.mapHomologicalComplex (.up ℤ) ⋙ Q}
  {γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q}
  {uF : F.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LF}
  {uG : G.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LG}
  {uF' : F'.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LF'}
  {uG' : G'.mapHomologicalComplex (.up ℤ) ⋙ Q ⟶ Q ⋙ LG'}
  {a : F ⋙ m ⟶ t ⋙ F'} {b : G ⋙ s ⟶ m ⋙ G'}
  {La : LF ⋙ Lm ⟶ Lt ⋙ LF'} {Lb : LG ⋙ Ls ⟶ Lm ⋙ LG'}

/-- Computation of squares on complexes is compatible with pasting along the horizontal
functors. -/
theorem computesExchange_paste
    (ha : ComputesExchange a La γt γm uF uF') (hb : ComputesExchange b Lb γm γs uG uG') :
    ComputesExchange (F := F ⋙ G) (F' := F' ⋙ G') (LF := LF ⋙ LG) (LF' := LF' ⋙ LG')
      (whiskerLeft F b ≫ whiskerRight a G')
      (whiskerLeft LF Lb ≫ whiskerRight La LG') γt γs
      (whiskerLeft (F.mapHomologicalComplex (.up ℤ)) uG ≫ whiskerRight uF LG)
      (whiskerLeft (F'.mapHomologicalComplex (.up ℤ)) uG' ≫ whiskerRight uF' LG') := by
  intro K
  have hn := Lb.naturality (uF.app K)
  have hn' : Q.map ((G'.mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)) ≫
      uG'.app ((F'.mapHomologicalComplex (.up ℤ)).obj ((t.mapHomologicalComplex (.up ℤ)).obj K)) =
    uG'.app ((m.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
      LG'.map (Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)) :=
    uG'.naturality ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K)
  have he : (NatTrans.mapHomologicalComplex (whiskerLeft F b ≫ whiskerRight a G')
      (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex b (.up ℤ)).app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        (G'.mapHomologicalComplex (.up ℤ)).map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app K) :=
    HomologicalComplex.hom_ext _ _ fun n => rfl
  simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, CategoryTheory.Functor.comp_map, Ls.map_comp,
    Category.assoc, he, Q.map_comp]
  simp only [CategoryTheory.Functor.comp_map] at hn
  rw [reassoc_of% hn, ← LG'.map_comp_assoc, ← LG'.map_comp, Category.assoc, ha K]
  simp only [LG'.map_comp]
  rw [reassoc_of% (hb _), ← reassoc_of% hn']
  rfl

end Pasting

section NearbyComputation

variable {A J S : Type*} [Category* A] [Category* J] [Category* S]
  [Abelian A] [Abelian J] [Abelian S]
  [HasDerivedCategory A] [HasDerivedCategory J] [HasDerivedCategory S] [HasKInjectiveResolutions J]
  {i : A ⥤ S} {j : A ⥤ J} {r : J ⥤ A} [i.Additive] [j.Additive] [r.Additive]
  {Li : DerivedCategory A ⥤ DerivedCategory S} {Lj : DerivedCategory A ⥤ DerivedCategory J}
  (αi : Qh ⋙ Li ≅ i.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αj : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)

/-- The computation map of the push-pull composite is the pasting of the three computation
maps with `j ⋙ r` grouped first. -/
theorem nearbyUnitOnComplexes_eq_paste :
    nearbyUnitOnComplexes (r := r) αi αj =
      whiskerLeft ((j ⋙ r).mapHomologicalComplex (.up ℤ)) (objQNatIso i Li αi).inv ≫
        whiskerRight (whiskerLeft (j.mapHomologicalComplex (.up ℤ)) (rightDerivedUnitOnComplexes r) ≫
          whiskerRight (objQNatIso j Lj αj).inv r.rightDerivedFunctor) Li := by
  ext K
  simp only [nearbyUnitOnComplexes_app, NatTrans.comp_app, whiskerLeft_app, whiskerRight_app,
    Li.map_comp]
  rfl

end NearbyComputation

section VertexMaps

private theorem compare_vertex {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D)
    {U₀ U V : C} {P Q' R S T : D} (u : U₀ ≅ U) (e : U ≅ V)
    (x : L.obj U ⟶ P) (y : P ⟶ Q') (c : P ≅ S) (d : Q' ≅ R) (z : S ≅ R)
    (h : L.obj V ⟶ S) (m : L.obj U₀ ⟶ T) (n : T ⟶ Q')
    (hx : L.map u.hom ≫ x ≫ y = m ≫ n) (hy : y ≫ d.hom = c.hom ≫ z.hom)
    (hh : L.map (u.hom ≫ e.hom) ≫ h ≫ z.hom = m ≫ n ≫ d.hom) :
    L.map e.inv ≫ x ≫ c.hom = h := by
  refine (cancel_epi (L.mapIso (u ≪≫ e)).hom).1 ((cancel_mono z.hom).1 ?_)
  simp only [mapIso_hom, Iso.trans_hom, L.map_comp, Category.assoc]
  rw [← L.map_comp_assoc e.hom e.inv, e.hom_inv_id, L.map_id, Category.id_comp,
    ← hy, reassoc_of% hx]
  simpa only [L.map_comp, Category.assoc] using hh.symm

variable {A J S A' J' S' : Type*} [Category* A] [Category* J] [Category* S]
  [Category* A'] [Category* J'] [Category* S'] [Abelian A] [Abelian J] [Abelian S]
  [Abelian A'] [Abelian J'] [Abelian S']
  [HasDerivedCategory A] [HasDerivedCategory J] [HasDerivedCategory S]
  [HasDerivedCategory A'] [HasDerivedCategory J'] [HasDerivedCategory S']
  [HasKInjectiveResolutions J] [HasKInjectiveResolutions J']
  [IsGrothendieckAbelian.{w} A] [IsGrothendieckAbelian.{w'} A']
  {i : A ⥤ S} {j : A ⥤ J} {r : J ⥤ A} [i.Additive] [j.Additive] [r.Additive] (adj : j ⊣ r)
  {i' : A' ⥤ S'} {j' : A' ⥤ J'} {r' : J' ⥤ A'} [i'.Additive] [j'.Additive] [r'.Additive]
  (adj' : j' ⊣ r')
  {t : A ⥤ A'} {s : S ⥤ S'} [t.Additive] [s.Additive]
  (a : i ⋙ s ⟶ t ⋙ i') (b : ((j ⋙ r) ⋙ i) ⋙ s ⟶ t ⋙ ((j' ⋙ r') ⋙ i'))
  (comm : whiskerRight (whiskeredUnit i adj) s ≫ b = a ≫ whiskerLeft t (whiskeredUnit i' adj'))
  {Lt : DerivedCategory A ⥤ DerivedCategory A'}
  (γt : Q ⋙ Lt ≅ t.mapHomologicalComplex (.up ℤ) ⋙ Q)
  {Ls : DerivedCategory S ⥤ DerivedCategory S'} [Ls.CommShift ℤ]
  (γs : Q ⋙ Ls ≅ s.mapHomologicalComplex (.up ℤ) ⋙ Q) [NatTrans.CommShift γs.hom ℤ]
  {Li : DerivedCategory A ⥤ DerivedCategory S} {Li' : DerivedCategory A' ⥤ DerivedCategory S'}
  (αi : Qh ⋙ Li ≅ i.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αi' : Qh ⋙ Li' ≅ i'.mapHomotopyCategory (.up ℤ) ⋙ Qh)

omit [HasDerivedCategory J] [HasDerivedCategory J'] [HasKInjectiveResolutions J]
  [HasKInjectiveResolutions J'] in
/-- The first vertex of the derived exchange of whiskered unit cones, in levelwise coordinates. -/
theorem unitConeExchangeWithUnit_hom₁ (La : Li ⋙ Ls ⟶ Lt ⋙ Li')
    (hLa : FstRealization a αi αi' γt γs La) (K : DerivedCategory A) :
    Ls.map ((unitConeπ₁Iso adj αi).inv.app K) ≫
        ((derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj')
          t s a b comm γt γs).app K).hom₁ ≫ (unitConeπ₁Iso adj' αi').hom.app (Lt.obj K) =
      La.app K := by
  let E := derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj')
    t s a b comm γt γs
  let α : Li ⋙ Ls ⟶ Lt ⋙ Li' := whiskerRight (unitConeπ₁Iso adj αi).inv Ls ≫
    whiskerRight E Triangle.π₁ ≫ whiskerLeft Lt (unitConeπ₁Iso adj' αi').hom
  have h := computesExchange_of_fstRealization a La γt γs αi αi' hLa
  have hα : α = La := natTrans_ext_kInjective fun I _ => by
    have U : IsIso ((derivedConeTriangleUnit (whiskeredUnit i adj)).app I) :=
      (congrArg IsIso (derivedConeTriangleUnit_app_of_isKInjective (whiskeredUnit i adj) I)).mpr
        (Iso.isIso_hom ((derivedConeTriangleFac (whiskeredUnit i adj)).symm.app (KInjectives.mk I)))
    have he := derivedConeTriangleExchangeWithUnit_comp_unit_app (whiskeredUnit i adj)
      (whiskeredUnit i' adj') t s a b comm γt γs I
    have hp := congrArg TriangleMorphism.hom₁ he
    simp only [comp_hom₁] at hp
    rw [localizedConeTriangleExchange_hom₁] at hp
    have hI := h I
    change Ls.map (objQIso i Li αi I).inv ≫ La.app (Q.obj I) ≫ Li'.map (γt.hom.app I) =
      γs.hom.app ((i.mapHomologicalComplex (.up ℤ)).obj I) ≫
        Q.map ((NatTrans.mapHomologicalComplex a (.up ℤ)).app I) ≫
        (objQIso i' Li' αi' ((t.mapHomologicalComplex (.up ℤ)).obj I)).inv at hI
    rw [← unitConeUnit_hom₁ adj αi, ← unitConeUnit_hom₁ adj' αi'] at hI
    exact compare_vertex Ls (Triangle.π₁.mapIso (asIso ((derivedConeTriangleUnit _).app I)))
      ((unitConeπ₁Iso adj αi).app (Q.obj I)) _ _
      ((unitConeπ₁Iso adj' αi').app (Lt.obj (Q.obj I)))
      ((unitConeπ₁Iso adj' αi').app (Q.obj ((t.mapHomologicalComplex (.up ℤ)).obj I)))
      (Li'.mapIso (γt.app I)) _ _ _ hp ((unitConeπ₁Iso adj' αi').hom.naturality (γt.hom.app I))
      (hI.trans (Category.assoc _ _ _).symm)
  exact congr_app hα K

variable [j.PreservesKInjectiveComplexes] [j'.PreservesKInjectiveComplexes]
  {Lj : DerivedCategory A ⥤ DerivedCategory J} {Lj' : DerivedCategory A' ⥤ DerivedCategory J'}
  (αj : Qh ⋙ Lj ≅ j.mapHomotopyCategory (.up ℤ) ⋙ Qh)
  (αj' : Qh ⋙ Lj' ≅ j'.mapHomotopyCategory (.up ℤ) ⋙ Qh)

/-- The second vertex of the derived exchange of whiskered unit cones, in the coordinates
of the composite with the right derived functor. -/
theorem unitConeExchangeWithUnit_hom₂
    (Lb : (Lj ⋙ r.rightDerivedFunctor ⋙ Li) ⋙ Ls ⟶ Lt ⋙ Lj' ⋙ r'.rightDerivedFunctor ⋙ Li')
    (hLb : ComputesExchange b Lb γt γs
      (nearbyUnitOnComplexes αi αj) (nearbyUnitOnComplexes αi' αj')) (K : DerivedCategory A) :
    Ls.map ((unitConeπ₂Iso adj αi αj).inv.app K) ≫
        ((derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj')
          t s a b comm γt γs).app K).hom₂ ≫ (unitConeπ₂Iso adj' αi' αj').hom.app (Lt.obj K) =
      Lb.app K := by
  let E := derivedConeTriangleExchangeWithUnit (whiskeredUnit i adj) (whiskeredUnit i' adj')
    t s a b comm γt γs
  let α : (Lj ⋙ r.rightDerivedFunctor ⋙ Li) ⋙ Ls ⟶ Lt ⋙ Lj' ⋙ r'.rightDerivedFunctor ⋙ Li' :=
    whiskerRight (unitConeπ₂Iso adj αi αj).inv Ls ≫
      whiskerRight E Triangle.π₂ ≫ whiskerLeft Lt (unitConeπ₂Iso adj' αi' αj').hom
  have hα : α = Lb := natTrans_ext_kInjective fun I _ => by
    have U : IsIso ((derivedConeTriangleUnit (whiskeredUnit i adj)).app I) :=
      (congrArg IsIso (derivedConeTriangleUnit_app_of_isKInjective (whiskeredUnit i adj) I)).mpr
        (Iso.isIso_hom ((derivedConeTriangleFac (whiskeredUnit i adj)).symm.app (KInjectives.mk I)))
    have he := derivedConeTriangleExchangeWithUnit_comp_unit_app (whiskeredUnit i adj)
      (whiskeredUnit i' adj') t s a b comm γt γs I
    have hp := congrArg TriangleMorphism.hom₂ he
    simp only [comp_hom₂] at hp
    rw [localizedConeTriangleExchange_hom₂] at hp
    have hI := hLb I
    rw [← unitConeUnit_hom₂ adj αi αj, ← unitConeUnit_hom₂ adj' αi' αj'] at hI
    exact compare_vertex Ls (Triangle.π₂.mapIso (asIso ((derivedConeTriangleUnit _).app I)))
      ((unitConeπ₂Iso adj αi αj).app (Q.obj I)) _ _
      ((unitConeπ₂Iso adj' αi' αj').app (Lt.obj (Q.obj I)))
      ((unitConeπ₂Iso adj' αi' αj').app (Q.obj ((t.mapHomologicalComplex (.up ℤ)).obj I)))
      ((Lj' ⋙ r'.rightDerivedFunctor ⋙ Li').mapIso (γt.app I)) _ _ _ hp
      ((unitConeπ₂Iso adj' αi' αj').hom.naturality (γt.hom.app I))
      (hI.trans (Category.assoc _ _ _).symm)
  exact congr_app hα K

end VertexMaps

end Langlands.DerivedCone
