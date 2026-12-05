import Langlands.CategoryTheory.DerivedConeTriangleShift
import Langlands.CategoryTheory.DerivedUnitCone

/-!
# Shifts of the derived cone triangle of a unit

For additive functors `i : 𝒜 ⥤ 𝒮`, `j : 𝒜 ⥤ 𝒢`, `r : 𝒢 ⥤ 𝒜` with `adj : j ⊣ r`, the derived cone
triangle of the whiskered unit `whiskeredUnit i adj : i ⟶ (j ⋙ r) ⋙ i` has its first two vertices
identified with `Li` (`unitConeπ₁Iso`) and with `Lj ⋙ R(r) ⋙ Li` (`unitConeπ₂Iso`), in the module
`Langlands.CategoryTheory.DerivedUnitCone`. This file computes the first two components of the
shift isomorphism `derivedConeTriangleShiftIso` of these triangles under the identifications:

* `unitConeπ₁Iso_shift`: the first component is the shift compatibility of `Li`;
* `unitConeπ₂Iso_shift`: for `n.negOnePow = 1`, the second component is the shift compatibility of
  `Lj ⋙ R(r) ⋙ Li`, where `R(r)` carries the shift compatibility for which a derived adjunction
  `adj' : Lj ⊣ R(r)` commutes with the shifts.

Both are instances of `derivedConeTriangleShiftIso_hom₁` and `derivedConeTriangleShiftIso_hom₂`.
The needed shift compatibility of the isomorphisms `R(r) (Q J) ≅ Q (r J)` for K-injective `J`
(`rightDerivedFunctorObjQIso_inv_shift`) comes from writing their inverses as adjuncts of the
counit of `adj` on complexes (`rightDerivedFunctorObjQIso_inv_eq`), using the compatibility `hε` of
the counit of `adj'` with that of `adj` on the homotopy category, and from the shift compatibility
of the unit of `adj'`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Pretriangulated

namespace Langlands.DerivedCone

section ObjQShift

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (P : C ⥤ D) [P.Additive] (LP : DerivedCategory C ⥤ DerivedCategory D) [LP.CommShift ℤ]
  (α : DerivedCategory.Qh ⋙ LP ≅
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  [NatTrans.CommShift (objQNatIso P LP α).hom ℤ] (n : ℤ)

/-- The isomorphisms `objQIso : LP (Q K) ≅ Q (P K)` commute with the shifts. -/
theorem objQIso_hom_shift (K : CochainComplex C ℤ) :
    LP.map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        (LP.commShiftIso n).hom.app (DerivedCategory.Q.obj K) ≫ (objQIso P LP α K).hom⟦n⟧' =
      (objQIso P LP α (K⟦n⟧)).hom ≫
        DerivedCategory.Q.map
          (((P.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) := by
  have h := NatTrans.shift_app_comm (objQNatIso P LP α).hom n K
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  exact h

/-- The inverses of the isomorphisms `objQIso` commute with the shifts. -/
theorem objQIso_inv_shift (K : CochainComplex C ℤ) :
    DerivedCategory.Q.map
        (((P.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app K) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app
          ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        (objQIso P LP α K).inv⟦n⟧' =
      (objQIso P LP α (K⟦n⟧)).inv ≫ LP.map ((DerivedCategory.Q.commShiftIso n).hom.app K) ≫
        (LP.commShiftIso n).hom.app (DerivedCategory.Q.obj K) :=
  (Category.assoc _ _ _).symm.trans (iso_comm_symm (objQIso P LP α (K⟦n⟧))
    ((CategoryTheory.shiftFunctor (DerivedCategory D) n).mapIso (objQIso P LP α K))
    ((Category.assoc _ _ _).trans (objQIso_hom_shift P LP α n K)))

omit [LP.CommShift ℤ] [NatTrans.CommShift (objQNatIso P LP α).hom ℤ] in
/-- The inverses of the isomorphisms `objQIso` are natural in the complex. -/
theorem objQIso_inv_naturality {K L : CochainComplex C ℤ} (f : K ⟶ L) :
    DerivedCategory.Q.map ((P.mapHomologicalComplex (ComplexShape.up ℤ)).map f) ≫
        (objQIso P LP α L).inv =
      (objQIso P LP α K).inv ≫ LP.map (DerivedCategory.Q.map f) :=
  iso_comm_symm (objQIso P LP α K) (objQIso P LP α L) (objQIso_hom_naturality P LP α f)

end ObjQShift

section ComplexShift

variable {𝒜 𝒢 𝒮 : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮] [Abelian 𝒜] [Abelian 𝒢]
  [Abelian 𝒮] {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r) (n : ℤ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The counit of the adjunction on complexes commutes with the shifts. -/
theorem mapHomologicalComplex_counit_shift (J : CochainComplex 𝒢 ℤ) :
    (j.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app J) ≫
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
      ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)⟦n⟧' =
    (adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app (J⟦n⟧) := by
  ext p
  simp [Adjunction.mapHomologicalComplex, Functor.mapHomologicalComplex_commShiftIso_hom_app_f]

variable (i j r) in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The shift compatibility of `(j ⋙ r) ⋙ i` on complexes is the composite of those of `j`, `r`
and `i`. -/
theorem mapHomologicalComplex_comp₃_commShiftIso (I : CochainComplex 𝒜 ℤ) :
    ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I =
      (i.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
        ((i.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) := by
  ext p
  simp [Functor.mapHomologicalComplex_commShiftIso_hom_app_f]

end ComplexShift

section Chase

/-- The diagram chase behind `rightDerivedFunctorObjQIso_inv_shift`: the shift of the unit of an
adjunction commuting with shifts. -/
theorem unit_shift_chase {𝒯 𝒰 : Type*} [Category* 𝒯] [Category* 𝒰] {F : 𝒯 ⥤ 𝒰} {G : 𝒰 ⥤ 𝒯}
    (adj : F ⊣ G) (S : 𝒯 ⥤ 𝒯) (S' : 𝒰 ⥤ 𝒰) {X X₁ X' : 𝒯} {Y Y' : 𝒰}
    {c₁ : X' ⟶ X₁} {c₂ : X₁ ⟶ S.obj X} {g : F.obj X ⟶ Y} {g' : F.obj X' ⟶ Y'}
    {d : Y' ⟶ S'.obj Y} {fcs : F.obj (S.obj X) ⟶ S'.obj (F.obj X)}
    {gcs : G.obj (S'.obj (F.obj X)) ⟶ S.obj (G.obj (F.obj X))}
    {gcs' : G.obj (S'.obj Y) ⟶ S.obj (G.obj Y)}
    (hu : S.map (adj.unit.app X) = adj.unit.app (S.obj X) ≫ G.map fcs ≫ gcs)
    (hg : gcs ≫ S.map (G.map g) = G.map (S'.map g) ≫ gcs')
    (hk : F.map c₁ ≫ F.map c₂ ≫ fcs ≫ S'.map g = g' ≫ d) :
    c₁ ≫ c₂ ≫ S.map (adj.unit.app X ≫ G.map g) =
      (adj.unit.app X' ≫ G.map g') ≫ G.map d ≫ gcs' := by
  have hk' : G.map (F.map c₁) ≫ G.map (F.map c₂) ≫ G.map fcs ≫ G.map (S'.map g) =
      G.map g' ≫ G.map d :=
    (map_comp₄ G _ _ _ _).symm.trans ((congrArg G.map hk).trans (G.map_comp _ _))
  rw [S.map_comp, hu, Category.assoc, Category.assoc, hg, ← adj.unit_naturality_assoc,
    ← adj.unit_naturality_assoc, reassoc_of% hk', Category.assoc]

/-- The diagram chase behind the shift compatibility of the adjunct of the counit. -/
theorem counit_shift_chase {𝒯 : Type*} [Category* 𝒯] (S : 𝒯 ⥤ 𝒯)
    {P₀ P₁ P₂ P₃ E₀ E₁ E₂ E₃ Y Y' : 𝒯}
    {x : P₀ ⟶ P₁} {A : P₁ ⟶ P₂} {B : P₂ ⟶ S.obj P₃} {O : P₃ ⟶ E₀} {q : E₀ ⟶ Y}
    {O₁ : P₁ ⟶ E₁} {D : E₁ ⟶ E₂} {E : E₂ ⟶ S.obj E₀} {O' : P₀ ⟶ E₃} {y : E₃ ⟶ E₁}
    {z : E₂ ⟶ Y'} {d : Y' ⟶ S.obj Y} {q' : E₃ ⟶ Y'}
    (h₁ : A ≫ B ≫ S.map O = O₁ ≫ D ≫ E) (h₂ : x ≫ O₁ = O' ≫ y)
    (h₃ : E ≫ S.map q = z ≫ d) (h₄ : y ≫ D ≫ z = q') :
    x ≫ A ≫ B ≫ S.map (O ≫ q) = (O' ≫ q') ≫ d := by
  rw [S.map_comp, reassoc_of% h₁, h₃, reassoc_of% h₂, reassoc_of% h₄, Category.assoc]

/-- The diagram chase behind `pushPullKInjectiveIso_inv_shift`. -/
theorem pushPull_shift_chase {𝒯 : Type*} [Category* 𝒯] (S : 𝒯 ⥤ 𝒯)
    {P₀ P₁ P₂ M N R₁ R₂ R₃ R₅ M' N' T₁ : 𝒯}
    {a : P₀ ⟶ P₁} {b : P₁ ⟶ P₂} {c : P₂ ⟶ S.obj M} {ρ : M ⟶ N} {m : N ⟶ R₅}
    {ρ₁ : P₁ ⟶ R₁} {t : R₁ ⟶ R₂} {u : R₂ ⟶ S.obj N} {ρ' : P₀ ⟶ M'} {s : M' ⟶ R₁}
    {v : R₂ ⟶ R₃} {p₃ : R₃ ⟶ S.obj R₅} {m' : M' ⟶ N'} {p₁ : N' ⟶ T₁} {p₂ : T₁ ⟶ R₃}
    (h₁ : b ≫ c ≫ S.map ρ = ρ₁ ≫ t ≫ u) (h₂ : a ≫ ρ₁ = ρ' ≫ s)
    (h₃ : u ≫ S.map m = v ≫ p₃) (h₄ : s ≫ t ≫ v = m' ≫ p₁ ≫ p₂) :
    a ≫ b ≫ c ≫ S.map (ρ ≫ m) = (ρ' ≫ m') ≫ p₁ ≫ p₂ ≫ p₃ := by
  rw [S.map_comp, reassoc_of% h₁, h₃, reassoc_of% h₂, reassoc_of% h₄]
  simp only [Category.assoc]

/-- The diagram chase behind `nearbyKInjectiveIso_inv_shift`. -/
theorem nearby_shift_chase {𝒯 𝒰 : Type*} [Category* 𝒯] [Category* 𝒰] (L : 𝒯 ⥤ 𝒰)
    (S : 𝒰 ⥤ 𝒰) (S' : 𝒯 ⥤ 𝒯)
    {E' E₁ E₂ E E₅ : 𝒰} {M N M₁ M' N' T₀ T₁ T₂ : 𝒯}
    {g : E' ⟶ E₂} {u : E' ⟶ E₁} {v : E₁ ⟶ E₂} {w : E₂ ⟶ S.obj E} {o : E ⟶ L.obj M}
    {π : M ⟶ N} {o₁ : E₁ ⟶ L.obj M₁} {k : M₁ ⟶ S'.obj M}
    {lcs : L.obj (S'.obj M) ⟶ S.obj (L.obj M)} {o' : E' ⟶ L.obj M'} {f₁ : M' ⟶ T₀}
    {f₂ : T₀ ⟶ M₁} {lcs' : L.obj (S'.obj N) ⟶ S.obj (L.obj N)} {π' : M' ⟶ N'}
    {p₁ : N' ⟶ T₁} {p₂ : T₁ ⟶ T₂} {p₃ : T₂ ⟶ S'.obj N} {e₁ : E' ⟶ E₅} {e₂ : E₅ ⟶ S.obj (L.obj N)}
    (hg : g = u ≫ v)
    (he : e₁ ≫ e₂ = (o' ≫ L.map π') ≫ L.map p₁ ≫ L.map p₂ ≫ L.map p₃ ≫ lcs')
    (h₁ : v ≫ w ≫ S.map o = o₁ ≫ L.map k ≫ lcs)
    (h₂ : u ≫ o₁ = o' ≫ L.map f₁ ≫ L.map f₂)
    (h₃ : lcs ≫ S.map (L.map π) = L.map (S'.map π) ≫ lcs')
    (h₄ : L.map f₁ ≫ L.map f₂ ≫ L.map k ≫ L.map (S'.map π) =
      L.map π' ≫ L.map p₁ ≫ L.map p₂ ≫ L.map p₃) :
    g ≫ w ≫ S.map (o ≫ L.map π) = e₁ ≫ e₂ := by
  rw [he, hg, S.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, h₃, reassoc_of% h₂, reassoc_of% h₄]

end Chase

section UnitShift

variable {𝒜 𝒢 𝒮 : Type*} [Category* 𝒜] [Category* 𝒢] [Category* 𝒮] [Abelian 𝒜] [Abelian 𝒢]
  [Abelian 𝒮] {i : 𝒜 ⥤ 𝒮} {j : 𝒜 ⥤ 𝒢} {r : 𝒢 ⥤ 𝒜} [i.Additive] [j.Additive] [r.Additive]
  (adj : j ⊣ r)
  [HasDerivedCategory 𝒜] [HasDerivedCategory 𝒢] [HasDerivedCategory 𝒮]
  [HasKInjectiveResolutions 𝒢]
  {Li : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒮}
  (αi : DerivedCategory.Qh ⋙ Li ≅
    i.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  {Lj : DerivedCategory 𝒜 ⥤ DerivedCategory 𝒢}
  (αj : DerivedCategory.Qh ⋙ Lj ≅
    j.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
  (adj' : Lj ⊣ r.rightDerivedFunctor) (n : ℤ)
  (hε : ∀ Y : HomotopyCategory 𝒢 (ComplexShape.up ℤ),
    Lj.map (r.rightDerivedFunctorUnit.app Y) ≫ adj'.counit.app (DerivedCategory.Qh.obj Y) =
      αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) ≫
        DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app Y))

include hε in
/-- **The inverse of `rightDerivedFunctorObjQIso` through the derived adjunction.** If the counit
of `adj' : Lj ⊣ R(r)` is compatible with the counit of `adj` on the homotopy category (as the counit
of a derived adjunction is), then for a K-injective complex `J` the inverse of
`R(r) (Q J) ≅ Q (r J)` is the adjunct of `Lj (Q (r J)) ≅ Q (j (r J)) ⟶ Q J`, the image of the
counit of `adj` on complexes. -/
theorem rightDerivedFunctorObjQIso_inv_eq (J : CochainComplex 𝒢 ℤ) [J.IsKInjective] :
    (r.rightDerivedFunctorObjQIso J).inv =
      adj'.unit.app (DerivedCategory.Q.obj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        r.rightDerivedFunctor.map
          ((objQIso j Lj αj ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)).hom ≫
            DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)) := by
  have hβ : r.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient 𝒢 (ComplexShape.up ℤ)).obj J) =
      adj'.unit.app _ ≫ r.rightDerivedFunctor.map
        (αj.hom.app ((r.mapHomotopyCategory (ComplexShape.up ℤ)).obj
            ((HomotopyCategory.quotient 𝒢 (ComplexShape.up ℤ)).obj J)) ≫
          DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app
            ((HomotopyCategory.quotient 𝒢 (ComplexShape.up ℤ)).obj J))) := by
    rw [← hε, Functor.map_comp]
    exact (Category.comp_id _).symm.trans
      ((congrArg (_ ≫ ·) (adj'.right_triangle_components _).symm).trans
        (adj'.unit_naturality_assoc _ _).symm)
  have e₁ := (adj'.unit_naturality ((DerivedCategory.quotientCompQhIso 𝒜).inv.app
    ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J))).symm
  have e₂ : DerivedCategory.Qh.map ((adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app
        ((HomotopyCategory.quotient 𝒢 (ComplexShape.up ℤ)).obj J)) ≫
        (DerivedCategory.quotientCompQhIso 𝒢).hom.app J =
      (DerivedCategory.quotientCompQhIso 𝒢).hom.app
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
        DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J) := by
    rw [Adjunction.mapHomotopyCategory_counit_app_quotient]
    exact DerivedCategory.quotientCompQhIso_hom_naturality _
  have e₂' := congrArg r.rightDerivedFunctor.map e₂
  rw [Functor.map_comp, Functor.map_comp] at e₂'
  rw [rightDerivedFunctorObjQIso_inv, hβ, objQIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [e₂']
  exact (reassoc_of% e₁) _

variable [Lj.CommShift ℤ] [r.rightDerivedFunctor.CommShift ℤ] [adj'.CommShift ℤ]
  [NatTrans.CommShift (objQNatIso j Lj αj).hom ℤ]

include hε in
/-- **`R(r) (Q J) ≅ Q (r J)` commutes with the shifts**, for the shift compatibility of `R(r)` for
which the adjunction `adj' : Lj ⊣ R(r)` commutes with the shifts. -/
theorem rightDerivedFunctorObjQIso_inv_shift (J : CochainComplex 𝒢 ℤ) [J.IsKInjective] :
    DerivedCategory.Q.map (((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app J) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J) ≫
        (r.rightDerivedFunctorObjQIso J).inv⟦n⟧' =
      (r.rightDerivedFunctorObjQIso (J⟦n⟧)).inv ≫
        r.rightDerivedFunctor.map ((DerivedCategory.Q.commShiftIso n).hom.app J) ≫
        (r.rightDerivedFunctor.commShiftIso n).hom.app (DerivedCategory.Q.obj J) := by
  rw [rightDerivedFunctorObjQIso_inv_eq adj αj adj' hε J,
    rightDerivedFunctorObjQIso_inv_eq adj αj adj' hε (J⟦n⟧)]
  have h₄ : DerivedCategory.Q.map ((j.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app J)) ≫
      DerivedCategory.Q.map (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj J)) ≫
      DerivedCategory.Q.map (((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app J)⟦n⟧') =
      DerivedCategory.Q.map ((adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app (J⟦n⟧)) :=
    (map_comp₃ DerivedCategory.Q _ _ _).symm.trans
      (congrArg DerivedCategory.Q.map (mapHomologicalComplex_counit_shift adj n J))
  exact unit_shift_chase adj' _ _ (adj'.shift_unit_app n _)
    ((r.rightDerivedFunctor.commShiftIso n).hom.naturality _).symm
    (counit_shift_chase _ (objQIso_hom_shift j Lj αj n _) (objQIso_hom_naturality j Lj αj _)
      ((DerivedCategory.Q.commShiftIso n).hom.naturality _).symm h₄)

variable [j.PreservesKInjectiveComplexes]

include hε in
/-- The isomorphisms `pushPullKInjectiveIso : R(r) (Lj (Q I)) ≅ Q (r (j I))` commute with the
shifts. -/
theorem pushPullKInjectiveIso_inv_shift (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    DerivedCategory.Q.map ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I)) ≫
      DerivedCategory.Q.map (((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
      (pushPullKInjectiveIso αj I).inv⟦n⟧' =
    (pushPullKInjectiveIso αj (I⟦n⟧)).inv ≫
      r.rightDerivedFunctor.map (Lj.map ((DerivedCategory.Q.commShiftIso n).hom.app I)) ≫
      r.rightDerivedFunctor.map ((Lj.commShiftIso n).hom.app (DerivedCategory.Q.obj I)) ≫
      (r.rightDerivedFunctor.commShiftIso n).hom.app (Lj.obj (DerivedCategory.Q.obj I)) :=
  haveI : CochainComplex.IsKInjective ((CategoryTheory.shiftFunctor (CochainComplex 𝒜 ℤ) n ⋙
      j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
    inferInstanceAs (CochainComplex.IsKInjective
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj (I⟦n⟧)))
  haveI : CochainComplex.IsKInjective ((j.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      CategoryTheory.shiftFunctor (CochainComplex 𝒢 ℤ) n).obj I) :=
    inferInstanceAs (CochainComplex.IsKInjective
      (((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I)⟦n⟧))
  pushPull_shift_chase _
    (rightDerivedFunctorObjQIso_inv_shift adj αj adj' n hε
      ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))
    (rightDerivedFunctorObjQIso_inv_naturality r
      (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I))
    ((r.rightDerivedFunctor.commShiftIso n).hom.naturality _).symm
    ((map_comp₃ r.rightDerivedFunctor _ _ _).symm.trans
      ((congrArg r.rightDerivedFunctor.map (objQIso_inv_shift j Lj αj n I)).trans
        (map_comp₃ r.rightDerivedFunctor _ _ _)))

variable [Li.CommShift ℤ] [NatTrans.CommShift (objQNatIso i Li αi).hom ℤ]

/-- The shift compatibility of `Lj ⋙ R(r) ⋙ Li` is the composite of those of `Lj`, `R(r)` and
`Li`. -/
theorem nearby_commShiftIso_hom_app (K : DerivedCategory 𝒜) (K' : DerivedCategory 𝒜)
    (x : K' ⟶ K⟦n⟧) :
    (Lj ⋙ r.rightDerivedFunctor ⋙ Li).map x ≫
        ((Lj ⋙ r.rightDerivedFunctor ⋙ Li).commShiftIso n).hom.app K =
      Li.map (r.rightDerivedFunctor.map (Lj.map x)) ≫
        Li.map (r.rightDerivedFunctor.map ((Lj.commShiftIso n).hom.app K)) ≫
        Li.map ((r.rightDerivedFunctor.commShiftIso n).hom.app (Lj.obj K)) ≫
        (Li.commShiftIso n).hom.app (r.rightDerivedFunctor.obj (Lj.obj K)) := by
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app]
  rfl

include hε in
/-- The isomorphisms `nearbyKInjectiveIso : Li (R(r) (Lj (Q I))) ≅ Q (i (r (j I)))` commute with
the shifts. -/
theorem nearbyKInjectiveIso_inv_shift (I : CochainComplex 𝒜 ℤ) [I.IsKInjective] :
    DerivedCategory.Q.map
        (((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app
        ((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≫
      (nearbyKInjectiveIso αi αj I).inv⟦n⟧' =
    (nearbyKInjectiveIso αi αj (I⟦n⟧)).inv ≫
      (Lj ⋙ r.rightDerivedFunctor ⋙ Li).map ((DerivedCategory.Q.commShiftIso n).hom.app I) ≫
      ((Lj ⋙ r.rightDerivedFunctor ⋙ Li).commShiftIso n).hom.app (DerivedCategory.Q.obj I) := by
  have hg : DerivedCategory.Q.map
        (((((j ⋙ r) ⋙ i).mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) =
      DerivedCategory.Q.map ((i.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
            (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) ≫
        DerivedCategory.Q.map (((i.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
          ((r.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) :=
    (congrArg DerivedCategory.Q.map (mapHomologicalComplex_comp₃_commShiftIso i j r n I)).trans
      (DerivedCategory.Q.map_comp _ _)
  have h₂ := (objQIso_inv_naturality i Li αi
      ((r.mapHomologicalComplex (ComplexShape.up ℤ)).map
          (((j.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app I) ≫
        ((r.mapHomologicalComplex (ComplexShape.up ℤ)).commShiftIso n).hom.app
          ((j.mapHomologicalComplex (ComplexShape.up ℤ)).obj I))).trans
    (congrArg (_ ≫ ·) ((congrArg Li.map (DerivedCategory.Q.map_comp _ _)).trans
      (Li.map_comp _ _)))
  exact nearby_shift_chase Li _ _ hg
    (congrArg ((nearbyKInjectiveIso αi αj (I⟦n⟧)).inv ≫ ·)
      (nearby_commShiftIso_hom_app n _ _ ((DerivedCategory.Q.commShiftIso n).hom.app I)))
    (objQIso_inv_shift i Li αi n _) h₂ ((Li.commShiftIso n).hom.naturality _).symm
    ((map_comp₄ Li _ _ _ _).symm.trans
      ((congrArg Li.map (pushPullKInjectiveIso_inv_shift adj αj adj' n hε I)).trans
        (map_comp₄ Li _ _ _ _)))

variable [HasKInjectiveResolutions 𝒜]

omit [HasDerivedCategory 𝒢] [Lj.CommShift ℤ] [r.rightDerivedFunctor.CommShift ℤ] [adj'.CommShift ℤ]
  [NatTrans.CommShift (objQNatIso j Lj αj).hom ℤ] [HasKInjectiveResolutions 𝒢]
  [j.PreservesKInjectiveComplexes] in
/-- **The first vertex of the shifted derived cone triangle of the unit**: under the
identification `unitConeπ₁Iso` of the first vertex with `Li`, the first component of
`derivedConeTriangleShiftIso` is the shift compatibility of `Li`. -/
theorem unitConeπ₁Iso_shift (K : DerivedCategory 𝒜) :
    ((derivedConeTriangleShiftIso (whiskeredUnit i adj) n).hom.app K).hom₁ ≫
        ((unitConeπ₁Iso adj αi).hom.app K)⟦n⟧' =
      (unitConeπ₁Iso adj αi).hom.app (K⟦n⟧) ≫ (Li.commShiftIso n).hom.app K :=
  derivedConeTriangleShiftIso_hom₁ _ n (unitConeπ₁Iso adj αi)
    (fun I _ => (objQIso i Li αi I).inv) (fun I _ => unitConeπ₁Iso_hom_app adj αi I)
    (fun I _ => objQIso_inv_shift i Li αi n I) K

include hε in
/-- **The second vertex of the shifted derived cone triangle of the unit**, for an even shift:
under the identification `unitConeπ₂Iso` of the second vertex with `Lj ⋙ R(r) ⋙ Li`, the second
component of `derivedConeTriangleShiftIso` is the shift compatibility of `Lj ⋙ R(r) ⋙ Li`. -/
theorem unitConeπ₂Iso_shift (hn : n.negOnePow = 1) (K : DerivedCategory 𝒜) :
    ((derivedConeTriangleShiftIso (whiskeredUnit i adj) n).hom.app K).hom₂ ≫
        ((unitConeπ₂Iso adj αi αj).hom.app K)⟦n⟧' =
      (unitConeπ₂Iso adj αi αj).hom.app (K⟦n⟧) ≫
        ((Lj ⋙ r.rightDerivedFunctor ⋙ Li).commShiftIso n).hom.app K :=
  derivedConeTriangleShiftIso_hom₂ _ n hn (unitConeπ₂Iso adj αi αj)
    (fun I _ => (nearbyKInjectiveIso αi αj I).inv)
    (fun I _ => unitConeπ₂Iso_hom_app adj αi αj I)
    (fun I _ => nearbyKInjectiveIso_inv_shift adj αi αj adj' n hε I) K

end UnitShift

end Langlands.DerivedCone
