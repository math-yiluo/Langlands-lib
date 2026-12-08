import Langlands.Correspondence.Laumon.PointStalkHom
import Langlands.CategoryTheory.TransportCoherence
import WeilConjectures.Tactic.FirstOrderApply
import WeilConjectures.Tactic.TransportExact

/-!
# Stalk cohomology along a map of points and of special fibres

Let `s : Y₁ ⟶ Y` be a map between the special fibres of two strict charts, `C` a complex on `Y`,
`C₁` a complex on `Y₁` and `m : Ls^* C ⟶ C₁`. For points `x : Spec F ⟶ Y`,
`x₁ : Spec F₁ ⟶ Y₁` and `e : Spec F₁ ⟶ Spec F` with `x₁ ≫ s = e ≫ x`, the composite
`t : Le^* Lx^* C ≅ Lx₁^* Ls^* C ⟶ Lx₁^* C₁` induces by adjunction along the structure maps
`π`, `π₁` to `Spec ℤ` a map of stalk coefficient complexes `pointStalkPullback`. Under
`pointSectionsHomEquiv` its effect on cohomology is `v ↦ c ≫ Le^*(v) ≫ t`, with `c` the
comparison `Lπ₁^* ≅ Le^* Lπ^*` of `e ≫ π = π₁`. When `e` and `m`
are isomorphisms it is therefore bijective on cohomology, since the derived pullback along an
isomorphism of schemes is an equivalence. It intertwines the stalk actions `pointStalkAction`
of Galois elements over the two charts whose maps of special fibres, of points and of complexes
are compatible with `s`, `e` and `m`.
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

/-- `map_homEquiv_comp_comp_counit_comp` for a comparison `c : Fπ₁ ⟶ Fπ ⋙ Fτ` out of a second
functor `Fπ₁`: `Fπ₁(v♯) ≫ c ≫ Fτ(ε) ≫ t = c ≫ Fτ(v) ≫ t` for `v : Fπ W ⟶ Q` with adjoint
`v♯ : W ⟶ G Q`. -/
theorem map_homEquiv_comp_comp_counit_comp_of_comparison {C C₁ D : Type*} [Category C]
    [Category C₁] [Category D] {Fπ : D ⥤ C} {G : C ⥤ D} {Fπ₁ : D ⥤ C₁} (Fτ : C ⥤ C₁)
    (c : Fπ₁ ⟶ Fπ ⋙ Fτ) (adj : Fπ ⊣ G) {W : D} {Q : C} {Q' : C₁}
    (v : Fπ.obj W ⟶ Q) (t : Fτ.obj Q ⟶ Q') :
    Fπ₁.map (adj.homEquiv _ _ v) ≫ c.app (G.obj Q) ≫ Fτ.map (adj.counit.app Q) ≫ t =
      c.app W ≫ Fτ.map v ≫ t := by
  have h : Fπ.map (adj.homEquiv W Q v) ≫ adj.counit.app Q = v := by
    simp [Adjunction.homEquiv_unit]
  rw [c.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc, h]

/-- The compatibility of comparisons `Lπ₁ ≅ Lπ ⋙ T`, `Lπ ≅ Lπ ⋙ Lτ`, `Lπ₁ ≅ Lπ₁ ⋙ Lτ₁` with an
isomorphism `d = i₀⁻¹ ≫ i₁ : Lτ ⋙ T ≅ T ⋙ Lτ₁`, from the associativity identities `A₁`, `A₂`
of these comparisons with a comparison `cw : Lπ₁ ≅ Lπ ⋙ Lw`. -/
theorem comp_map_comp_eq_of_assoc {E C C₁ : Type*} [Category E] [Category C] [Category C₁]
    {Lπ : E ⥤ C} {Lπ₁ : E ⥤ C₁} (T : C ⥤ C₁) {Lτ : C ⥤ C} {Lτ₁ : C₁ ⥤ C₁} {Lw : C ⥤ C₁}
    (ce : Lπ₁ ≅ Lπ ⋙ T) (cτ : Lπ ≅ Lπ ⋙ Lτ) (cτ₁ : Lπ₁ ≅ Lπ₁ ⋙ Lτ₁) (cw : Lπ₁ ≅ Lπ ⋙ Lw)
    (i₀ : Lw ≅ Lτ ⋙ T) (i₁ : Lw ≅ T ⋙ Lτ₁) (d : Lτ ⋙ T ≅ T ⋙ Lτ₁) (U : E)
    (hd : d.hom.app (Lπ.obj U) = i₀.inv.app (Lπ.obj U) ≫ i₁.hom.app (Lπ.obj U))
    (A₁ : cw.hom.app U ≫ i₀.hom.app (Lπ.obj U) = ce.hom.app U ≫ T.map (cτ.hom.app U))
    (A₂ : cw.hom.app U ≫ i₁.hom.app (Lπ.obj U) = cτ₁.hom.app U ≫ Lτ₁.map (ce.hom.app U)) :
    ce.hom.app U ≫ T.map (cτ.hom.app U) ≫ d.hom.app (Lπ.obj U) =
      cτ₁.hom.app U ≫ Lτ₁.map (ce.hom.app U) := by
  rw [hd, ← reassoc_of% A₁, Iso.hom_inv_id_app_assoc, A₂]

/-- The diagonal square of two squares `x₁ ≫ s = e ≫ x` and `x ≫ s' = t ≫ x` sharing the edge
`x`, through common values `w = e ≫ t` and `v = s ≫ s'` of the composites. -/
theorem commSq_of_eq_of_eq {C : Type*} [Category C] {P₁ P Y₁ Y : C} {x₁ : P₁ ⟶ Y₁}
    {s : Y₁ ⟶ Y} {e : P₁ ⟶ P} {x : P ⟶ Y} {t : P ⟶ P} {s' : Y ⟶ Y} {w : P₁ ⟶ P} {v : Y₁ ⟶ Y}
    (hx : x₁ ≫ s = e ≫ x) (hxs : x ≫ s' = t ≫ x) (hw : e ≫ t = w) (hv : s ≫ s' = v) :
    CommSq x₁ w v x := by
  subst hw hv
  exact ⟨by rw [reassoc_of% hx, hxs, Category.assoc]⟩

section Cube

variable {S S₁ C C₁ : Type*} [Category S] [Category S₁] [Category C] [Category C₁]
  {Ls : S ⥤ S₁} {LsG : S ⥤ S} {LsG₁ : S₁ ⥤ S₁} {Lx : S ⥤ C} {Lx₁ : S₁ ⥤ C₁} (T : C ⥤ C₁)
  {Lτ : C ⥤ C} {Lτ₁ : C₁ ⥤ C₁} (pxσ : Lx ⋙ Lτ ≅ LsG ⋙ Lx) (px : Lx ⋙ T ≅ Ls ⋙ Lx₁)
  (ps : LsG ⋙ Ls ≅ Ls ⋙ LsG₁) (pe : Lτ ⋙ T ≅ T ⋙ Lτ₁) (pxσ₁ : Lx₁ ⋙ Lτ₁ ≅ LsG₁ ⋙ Lx₁)

/-- The pasting identity of a cube of comparisons, from its two decompositions through a
diagonal comparison `q : Lx ⋙ Lw ≅ Lv ⋙ Lx₁` and the descriptions `pe = i_w₀⁻¹ ≫ i_w₁`,
`ps = i_v₀⁻¹ ≫ i_v₁` of the two remaining faces. -/
theorem paste_cube {Lw : C ⥤ C₁} {Lv : S ⥤ S₁} (iw₀ : Lw ≅ Lτ ⋙ T) (iw₁ : Lw ≅ T ⋙ Lτ₁)
    (iv₀ : Lv ≅ LsG ⋙ Ls) (iv₁ : Lv ≅ Ls ⋙ LsG₁) (q : Lx ⋙ Lw ≅ Lv ⋙ Lx₁) (B : S)
    (hpe : pe.hom.app (Lx.obj B) = iw₀.inv.app (Lx.obj B) ≫ iw₁.hom.app (Lx.obj B))
    (hps : ps.hom.app B = iv₀.inv.app B ≫ iv₁.hom.app B)
    (P₁ : iw₁.hom.app (Lx.obj B) ≫ Lτ₁.map (px.hom.app B) ≫ pxσ₁.hom.app (Ls.obj B) =
      q.hom.app B ≫ Lx₁.map (iv₁.hom.app B))
    (P₂ : iw₀.hom.app (Lx.obj B) ≫ T.map (pxσ.hom.app B) ≫ px.hom.app (LsG.obj B) =
      q.hom.app B ≫ Lx₁.map (iv₀.hom.app B)) :
    T.map (pxσ.hom.app B) ≫ px.hom.app (LsG.obj B) ≫ Lx₁.map (ps.hom.app B) =
      pe.hom.app (Lx.obj B) ≫ Lτ₁.map (px.hom.app B) ≫ pxσ₁.hom.app (Ls.obj B) := by
  have P₂' : T.map (pxσ.hom.app B) ≫ px.hom.app (LsG.obj B) =
      iw₀.inv.app (Lx.obj B) ≫ q.hom.app B ≫ Lx₁.map (iv₀.hom.app B) := by
    rw [← P₂, Iso.inv_hom_id_app_assoc]
  rw [hpe, hps, reassoc_of% P₂', Category.assoc, P₁, ← Functor.map_comp,
    Iso.hom_inv_id_app_assoc]

/-- **The transported actions in a cube.** If `m : Ls B ⟶ B₁` carries `act` to `act₁` through
`ps`, and the cube of comparisons pastes, then `T` carries the transport
`t₀ = pxσ ≫ Lx(act)` to the transport `t₁ = pxσ₁ ≫ Lx₁(act₁)` through `k = px ≫ Lx₁(m)` and
`pe`. -/
theorem transport_cube {B : S} {B₁ : S₁}
    (hpaste : T.map (pxσ.hom.app B) ≫ px.hom.app (LsG.obj B) ≫ Lx₁.map (ps.hom.app B) =
      pe.hom.app (Lx.obj B) ≫ Lτ₁.map (px.hom.app B) ≫ pxσ₁.hom.app (Ls.obj B))
    (act : LsG.obj B ⟶ B) (act₁ : LsG₁.obj B₁ ⟶ B₁) (m : Ls.obj B ⟶ B₁)
    (hact : Ls.map act ≫ m = ps.hom.app B ≫ LsG₁.map m ≫ act₁)
    (k : T.obj (Lx.obj B) ⟶ Lx₁.obj B₁) (hk : k = px.hom.app B ≫ Lx₁.map m)
    (t₀ : Lτ.obj (Lx.obj B) ⟶ Lx.obj B) (ht₀ : t₀ = pxσ.hom.app B ≫ Lx.map act)
    (t₁ : Lτ₁.obj (Lx₁.obj B₁) ⟶ Lx₁.obj B₁) (ht₁ : t₁ = pxσ₁.hom.app B₁ ≫ Lx₁.map act₁) :
    T.map t₀ ≫ k = pe.hom.app (Lx.obj B) ≫ Lτ₁.map k ≫ t₁ := by
  subst hk ht₀ ht₁
  have n₁ : Lτ₁.map (Lx₁.map m) ≫ pxσ₁.hom.app B₁ =
      pxσ₁.hom.app (Ls.obj B) ≫ Lx₁.map (LsG₁.map m) := pxσ₁.hom.naturality m
  have n₂ : T.map (Lx.map act) ≫ px.hom.app B = px.hom.app (LsG.obj B) ≫ Lx₁.map (Ls.map act) :=
    px.hom.naturality act
  have hact' : Lx₁.map (LsG₁.map m) ≫ Lx₁.map act₁ =
      Lx₁.map (ps.inv.app B) ≫ Lx₁.map (Ls.map act) ≫ Lx₁.map m := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, hact,
      Iso.inv_hom_id_app_assoc]
  have key : T.map (pxσ.hom.app B) ≫ px.hom.app (LsG.obj B) =
      pe.hom.app (Lx.obj B) ≫ Lτ₁.map (px.hom.app B) ≫ pxσ₁.hom.app (Ls.obj B) ≫
        Lx₁.map (ps.inv.app B) := by
    have hid : Lx₁.map (ps.hom.app B) ≫ Lx₁.map (ps.inv.app B) = 𝟙 _ :=
      (Lx₁.mapIso (ps.app B)).hom_inv_id
    rw [← reassoc_of% hpaste, hid]
    exact (congrArg (T.map (pxσ.hom.app B) ≫ ·) (Category.comp_id (px.hom.app (LsG.obj B)))).symm
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% n₁, hact', reassoc_of% n₂, reassoc_of% key]

end Cube

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

section Coherence

variable {X Y X' Y' : Scheme.{u}}

/-- The pullback comparison of a commutative square `g' ≫ p = p' ≫ g` through a common value
`w` of the two composites. -/
theorem pullbackSquareComparison_hom_app_eq_compOfEq {p : X ⟶ Y} {g : Y' ⟶ Y} {p' : X' ⟶ Y'}
    {g' : X' ⟶ X} (sq : CommSq g' p' p g) {w : X' ⟶ Y} (h₁ : p' ≫ g = w) (h₂ : g' ≫ p = w)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))) :
    (pullbackSquareComparison Λ sq).hom.app K =
      (leftDerivedUpperStarCompOfEq Λ h₁).inv.app K ≫
        (leftDerivedUpperStarCompOfEq Λ h₂).hom.app K := by
  subst h₁
  rw [pullbackSquareComparison_hom_app, leftDerivedUpperStarCompOfEq_hom_app_eq Λ h₂]
  rfl

/-- `leftDerivedUpperStarCompOfEq_hom_app_assoc` for the structure maps to `Spec ℤ` and a
factorization `a ≫ b = ab`. -/
theorem leftDerivedUpperStarCompOfEq_toSpecZ_assoc {W Z : Scheme.{u}} (a : W ⟶ Z) (b : Z ⟶ Y)
    {ab : W ⟶ Y} (hab : a ≫ b = ab)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ))) :
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ ab)).hom.app K ≫
        (leftDerivedUpperStarCompOfEq Λ hab).hom.app (L((toSpecZ Y)^*⟦Λ⟧).obj K) =
      (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ a)).hom.app K ≫
        L((a)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ b)).hom.app K) :=
  leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hab (comp_toSpecZ b) (comp_toSpecZ ab)
    (comp_toSpecZ a) K

/-- The comparisons with `Spec ℤ` of the structure maps of `X` and `X₁` are compatible with the
pullback comparison of a square `g₁ ≫ e = e ≫ g`, through a common value `w` of its two
composites. -/
theorem specZ_comparison_of_eq (e : X ⟶ Y) (g : Y ⟶ Y) (g₁ : X ⟶ X) (he : g₁ ≫ e = e ≫ g)
    {w : X ⟶ Y} (hw₀ : e ≫ g = w) (hw₁ : g₁ ≫ e = w)
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology specZ) Ab.{u + 1})
      (condensedRingObj Λ specZ))) :
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app K ≫
        L((e)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g)).hom.app K) ≫
        (pullbackSquareComparison Λ (CommSq.mk he)).hom.app (L((toSpecZ Y)^*⟦Λ⟧).obj K) =
      (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g₁)).hom.app K ≫
        L((g₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app K) :=
  comp_map_comp_eq_of_assoc (Lπ := L((toSpecZ Y)^*⟦Λ⟧)) (Lπ₁ := L((toSpecZ X)^*⟦Λ⟧))
    (Lτ := L((g)^*⟦Λ⟧)) (Lτ₁ := L((g₁)^*⟦Λ⟧)) (Lw := L((w)^*⟦Λ⟧)) L((e)^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g₁))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ w))
    (leftDerivedUpperStarCompOfEq Λ hw₀) (leftDerivedUpperStarCompOfEq Λ hw₁)
    (pullbackSquareComparison Λ (CommSq.mk he)) K
    (pullbackSquareComparison_hom_app_eq_compOfEq Λ (CommSq.mk he) hw₀ hw₁
      (L((toSpecZ Y)^*⟦Λ⟧).obj K))
    (leftDerivedUpperStarCompOfEq_toSpecZ_assoc Λ e g hw₀ K)
    (leftDerivedUpperStarCompOfEq_toSpecZ_assoc Λ g₁ e hw₁ K)

/-- The derived pullback along an isomorphism of schemes is an equivalence, with inverse the
derived pullback along the inverse isomorphism. -/
def leftDerivedUpperStarEquivalence (e : X ≅ Y) :
    DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
        (condensedRingObj Λ Y)) ≌
      DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
        (condensedRingObj Λ X)) :=
  CategoryTheory.Equivalence.mk L((e.hom)^*⟦Λ⟧) L((e.inv)^*⟦Λ⟧)
    ((leftDerivedUpperStarId Λ Y).symm ≪≫ leftDerivedUpperStarCompOfEq Λ e.inv_hom_id)
    ((leftDerivedUpperStarCompOfEq Λ e.hom_inv_id).symm ≪≫ leftDerivedUpperStarId Λ X)

end Coherence

section SchemeCube

variable {P₁ P Y₁ Y : Scheme.{u}} {x₁ : P₁ ⟶ Y₁} {s : Y₁ ⟶ Y} {e : P₁ ⟶ P} {x : P ⟶ Y}
  {a : P ⟶ P} {a₁ : P₁ ⟶ P₁} {g : Y ⟶ Y} {g₁ : Y₁ ⟶ Y₁}
  (hx : x₁ ≫ s = e ≫ x) (hxg : x ≫ g = a ≫ x) (hxg₁ : x₁ ≫ g₁ = a₁ ≫ x₁)
  (hs : g₁ ≫ s = s ≫ g) (he : a₁ ≫ e = e ≫ a)
  {w : P₁ ⟶ P} (hw₀ : e ≫ a = w) (hw₁ : a₁ ≫ e = w)
  {v : Y₁ ⟶ Y} (hv₀ : s ≫ g = v) (hv₁ : g₁ ≫ s = v)
  (C : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
    (condensedRingObj Λ Y)))

include hx hxg hw₀ hv₀ in
/-- The diagonal square `x₁ ≫ v = w ≫ x` of a cube of squares of schemes. -/
theorem cube_commSq : CommSq x₁ w v x :=
  commSq_of_eq_of_eq hx hxg hw₀ hv₀

/-- The pasting of the faces `x₁ ≫ s = e ≫ x` and `x₁ ≫ g₁ = a₁ ≫ x₁` of a cube. -/
theorem cube_paste_front :
    (leftDerivedUpperStarCompOfEq Λ hw₁).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        L((a₁)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C) ≫
        (pullbackSquareComparison Λ (CommSq.mk hxg₁)).hom.app (L((s)^*⟦Λ⟧).obj C) =
      (pullbackSquareComparison Λ (cube_commSq hx hxg hw₀ hv₀)).hom.app C ≫
        L((x₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hv₁).hom.app C) := by
  transport_exact (pullbackSquareComparison_hom_app_paste_of_eq Λ (CommSq.mk hxg₁) (CommSq.mk hx)
    hw₁ hv₁ (cube_commSq hx hxg hw₀ hv₀) C)

/-- The pasting of the faces `x ≫ g = a ≫ x` and `x₁ ≫ s = e ≫ x` of a cube. -/
theorem cube_paste_back :
    (leftDerivedUpperStarCompOfEq Λ hw₀).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        L((e)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hxg)).hom.app C) ≫
        (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app (L((g)^*⟦Λ⟧).obj C) =
      (pullbackSquareComparison Λ (cube_commSq hx hxg hw₀ hv₀)).hom.app C ≫
        L((x₁)^*⟦Λ⟧).map ((leftDerivedUpperStarCompOfEq Λ hv₀).hom.app C) := by
  transport_exact (pullbackSquareComparison_hom_app_paste_of_eq Λ (CommSq.mk hx) (CommSq.mk hxg)
    hw₀ hv₀ (cube_commSq hx hxg hw₀ hv₀) C)

/-- **The cube of pullback comparisons.** For a cube of commutative squares of schemes with
edges `x₁, x, e, s` and endomorphisms `a, a₁, g, g₁`, the two composites of pullback
comparisons from `Le^* La^* Lx^* C` to `Lx₁^* Lg₁^* Ls^* C` agree. -/
theorem pullbackSquareComparison_cube :
    L((e)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hxg)).hom.app C) ≫
        (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app (L((g)^*⟦Λ⟧).obj C) ≫
        L((x₁)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hs)).hom.app C) =
      (pullbackSquareComparison Λ (CommSq.mk he)).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        L((a₁)^*⟦Λ⟧).map ((pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C) ≫
        (pullbackSquareComparison Λ (CommSq.mk hxg₁)).hom.app (L((s)^*⟦Λ⟧).obj C) :=
  paste_cube (Ls := L((s)^*⟦Λ⟧)) (LsG := L((g)^*⟦Λ⟧)) (LsG₁ := L((g₁)^*⟦Λ⟧))
    (Lx := L((x)^*⟦Λ⟧)) (Lx₁ := L((x₁)^*⟦Λ⟧)) (Lτ := L((a)^*⟦Λ⟧)) (Lτ₁ := L((a₁)^*⟦Λ⟧))
    (Lw := L((e ≫ a)^*⟦Λ⟧)) (Lv := L((s ≫ g)^*⟦Λ⟧)) L((e)^*⟦Λ⟧)
    (pullbackSquareComparison Λ (CommSq.mk hxg)) (pullbackSquareComparison Λ (CommSq.mk hx))
    (pullbackSquareComparison Λ (CommSq.mk hs)) (pullbackSquareComparison Λ (CommSq.mk he))
    (pullbackSquareComparison Λ (CommSq.mk hxg₁))
    (leftDerivedUpperStarCompOfEq Λ (rfl : e ≫ a = e ≫ a)) (leftDerivedUpperStarCompOfEq Λ he)
    (leftDerivedUpperStarCompOfEq Λ (rfl : s ≫ g = s ≫ g)) (leftDerivedUpperStarCompOfEq Λ hs)
    (pullbackSquareComparison Λ (cube_commSq hx hxg rfl rfl)) C
    (pullbackSquareComparison_hom_app_eq_compOfEq Λ (CommSq.mk he) rfl he (L((x)^*⟦Λ⟧).obj C))
    (pullbackSquareComparison_hom_app_eq_compOfEq Λ (CommSq.mk hs) rfl hs C)
    (cube_paste_front Λ hx hxg hxg₁ rfl he rfl hs C)
    (cube_paste_back Λ hx hxg rfl rfl C)

/-- **Transport of actions in a cube of schemes.** If `m : Ls^* C ⟶ C₁` carries `act` to `act₁`
through the face `g₁ ≫ s = s ≫ g`, then `Le^*` carries the transport `t₀` of `act` along
`x ≫ g = a ≫ x` to the transport `t₁` of `act₁` along `x₁ ≫ g₁ = a₁ ≫ x₁`, through
`k = c_x ≫ Lx₁^*(m)` and the comparison of `a₁ ≫ e = e ≫ a`. -/
theorem pullbackSquareComparison_transport_cube
    {C₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y₁) Ab.{u + 1})
      (condensedRingObj Λ Y₁))}
    (act : L((g)^*⟦Λ⟧).obj C ⟶ C) (act₁ : L((g₁)^*⟦Λ⟧).obj C₁ ⟶ C₁)
    (m : L((s)^*⟦Λ⟧).obj C ⟶ C₁)
    (hact : L((s)^*⟦Λ⟧).map act ≫ m =
      (pullbackSquareComparison Λ (CommSq.mk hs)).hom.app C ≫ L((g₁)^*⟦Λ⟧).map m ≫ act₁)
    (k : L((e)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶ L((x₁)^*⟦Λ⟧).obj C₁)
    (hk : k = (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x₁)^*⟦Λ⟧).map m)
    (t₀ : L((a)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶ L((x)^*⟦Λ⟧).obj C)
    (ht₀ : t₀ = (pullbackSquareComparison Λ (CommSq.mk hxg)).hom.app C ≫ L((x)^*⟦Λ⟧).map act)
    (t₁ : L((a₁)^*⟦Λ⟧).obj (L((x₁)^*⟦Λ⟧).obj C₁) ⟶ L((x₁)^*⟦Λ⟧).obj C₁)
    (ht₁ : t₁ = (pullbackSquareComparison Λ (CommSq.mk hxg₁)).hom.app C₁ ≫
      L((x₁)^*⟦Λ⟧).map act₁) :
    L((e)^*⟦Λ⟧).map t₀ ≫ k =
      (pullbackSquareComparison Λ (CommSq.mk he)).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        L((a₁)^*⟦Λ⟧).map k ≫ t₁ :=
  transport_cube (Ls := L((s)^*⟦Λ⟧)) (LsG := L((g)^*⟦Λ⟧)) (LsG₁ := L((g₁)^*⟦Λ⟧))
    (Lx := L((x)^*⟦Λ⟧)) (Lx₁ := L((x₁)^*⟦Λ⟧)) (Lτ := L((a)^*⟦Λ⟧)) (Lτ₁ := L((a₁)^*⟦Λ⟧))
    (B := C) (B₁ := C₁) L((e)^*⟦Λ⟧)
    (pullbackSquareComparison Λ (CommSq.mk hxg)) (pullbackSquareComparison Λ (CommSq.mk hx))
    (pullbackSquareComparison Λ (CommSq.mk hs)) (pullbackSquareComparison Λ (CommSq.mk he))
    (pullbackSquareComparison Λ (CommSq.mk hxg₁))
    (pullbackSquareComparison_cube Λ hx hxg hxg₁ hs he C) act act₁ m hact k hk t₀ ht₀ t₁ ht₁

end SchemeCube

section Points

variable {F F₁ : Type u} [CommRing F] [CommRing F₁] (e : Spec (.of F₁) ⟶ Spec (.of F))

/-- The map of stalk coefficient complexes `RΓ(Rπ_* D) ⟶ RΓ(Rπ₁_* D₁)` along a map
`e : Spec F₁ ⟶ Spec F` of points and a map `t : Le^* D ⟶ D₁`. It applies the derived
coefficient sections `RΓ` over `Spec ℤ` to the transpose, under `Lπ₁^* ⊣ Rπ₁_*`, of the composite
`Lπ₁^* Rπ_* D ≅ Le^* Lπ^* Rπ_* D ⟶ Le^* D ⟶ D₁`: the comparison of `e ≫ π = π₁` at `Rπ_* D`,
then `Le^*` of the counit, then `t`. -/
def pointCoefficientPullback
    {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    {D₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F₁)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F₁))))}
    (t : L((e)^*⟦Λ⟧).obj D ⟶ D₁) :
    (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D) ⟶
      (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
        (R((toSpecZ (Spec (.of F₁)))_*⟦Λ⟧).obj D₁) :=
  (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F₁)))).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D) ≫
        L((e)^*⟦Λ⟧).map
          ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).counit.app D) ≫ t))

/-- `pointSectionsHomEquiv_map` for a map `ψ : Rπ_* P ⟶ Rπ₁_* P'` between the direct images
from two points. -/
theorem pointSectionsHomEquiv_map_of_points (n : ℤ)
    {P : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    {P' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F₁)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F₁))))}
    (ψ : R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P ⟶ R((toSpecZ (Spec (.of F₁)))_*⟦Λ⟧).obj P')
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P))) :
    pointSectionsHomEquiv Λ n P'
        (((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
          ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.map ψ)).hom y) =
      ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F₁)))).homEquiv _ _).symm
        ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F)))).homEquiv _ _
          (pointSectionsHomEquiv Λ n P y) ≫ ψ) := by
  have hy := (specZSectionsAddEquiv Λ n (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj P)).surjective y
  obtain ⟨w, hw⟩ := hy
  subst hw
  refine (congrArg (pointSectionsHomEquiv Λ n P')
    (specZSectionsAddEquiv_naturality Λ n ψ w).symm).trans ?_
  refine (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P' _).trans ?_
  refine (congrArg
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F₁)))).homEquiv _ _).symm
    ((shiftEquiv' _ (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_right_symm
      w ψ)).trans ?_
  refine congrArg (fun z ↦
    ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ (Spec (.of F₁)))).homEquiv _ _).symm
      (z ≫ ψ)) ?_
  exact ((Equiv.apply_symm_apply _ _).symm).trans (congrArg _
    (pointSectionsHomEquiv_specZSectionsAddEquiv Λ n P w).symm)

/-- **The pullback on morphisms.** Under `pointSectionsHomEquiv`, the map
`pointCoefficientPullback` is `v ↦ c ≫ Le^*(v) ≫ t` with `c : Lπ₁^* ⟶ Le^* Lπ^*` the
comparison of `e ≫ π = π₁`. -/
theorem pointSectionsHomEquiv_pointCoefficientPullback (n : ℤ)
    {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    {D₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F₁)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F₁))))}
    (t : L((e)^*⟦Λ⟧).obj D ⟶ D₁)
    (y : (DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).obj
        ((condensedRingCoefficientSections Λ specZ).rightDerivedFunctor.obj
          (R((toSpecZ (Spec (.of F)))_*⟦Λ⟧).obj D))) :
    pointSectionsHomEquiv Λ n D₁
        (((DerivedCategory.homologyFunctor _ n).map (pointCoefficientPullback Λ e t)).hom y) =
      (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app (specZUnitShift Λ n) ≫
        L((e)^*⟦Λ⟧).map (pointSectionsHomEquiv Λ n D y) ≫ t := by
  refine (pointSectionsHomEquiv_map_of_points Λ n _ y).trans ?_
  refine ((derivedUpperStarLowerStarAdjunction Λ
    (toSpecZ (Spec (.of F₁)))).homEquiv_naturality_left_symm _ _).trans ?_
  refine (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _)).trans ?_
  exact map_homEquiv_comp_comp_counit_comp_of_comparison _ _ _ _ _

/-- If `e` and `t` are isomorphisms, `pointCoefficientPullback` is bijective on cohomology. -/
theorem bijective_homology_pointCoefficientPullback [IsIso e] (n : ℤ)
    {D : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}
    {D₁ : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F₁)))
      Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F₁))))}
    (t : L((e)^*⟦Λ⟧).obj D ⟶ D₁) [IsIso t] :
    Function.Bijective
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointCoefficientPullback Λ e t)).hom := by
  have hT : Function.Bijective (fun v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj
      (specZUnitShift Λ n) ⟶ D ↦ L((e)^*⟦Λ⟧).map v) :=
    (leftDerivedUpperStarEquivalence Λ (asIso e)).fullyFaithfulFunctor.map_bijective _ _
  have hc := ((((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).app
    (specZUnitShift Λ n)).symm).homCongr (asIso t)).bijective
  have key : (pointSectionsHomEquiv Λ n D₁) ∘
      ((DerivedCategory.homologyFunctor _ n).map (pointCoefficientPullback Λ e t)).hom =
      ((((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).app
        (specZUnitShift Λ n)).symm).homCongr (asIso t)) ∘
        (fun v : L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n) ⟶ D ↦
          L((e)^*⟦Λ⟧).map v) ∘ (pointSectionsHomEquiv Λ n D) := by
    funext y
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom, asIso_hom]
    exact pointSectionsHomEquiv_pointCoefficientPullback Λ e n t y
  have h := (hc.comp hT).comp (pointSectionsHomEquiv Λ n D).bijective
  rw [Function.comp_assoc, ← key] at h
  exact (Function.Bijective.of_comp_iff' (pointSectionsHomEquiv Λ n D₁).bijective _).mp h

end Points

section Charts

variable {k k₁ : Type u} [Field k] [Field k₁] {A A₁ : Type u} [CommRing A] [CommRing A₁]
  {ι : A →+* endStrictRing k} {ι₁ : A₁ →+* endStrictRing k₁} {X X₁ : Scheme.{u}}
  {f : X ⟶ Spec (.of A)} {f₁ : X₁ ⟶ Spec (.of A₁)}
  (s : strictChartSpecial ι₁ f₁ ⟶ strictChartSpecial ι f)
  {C : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι f)))}
  {C₁ : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι₁ f₁)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial ι₁ f₁)))}
  (m : L((s)^*⟦Λ⟧).obj C ⟶ C₁)
  {F F₁ : Type u} [CommRing F] [CommRing F₁]
  (x : Spec (.of F) ⟶ strictChartSpecial ι f) (x₁ : Spec (.of F₁) ⟶ strictChartSpecial ι₁ f₁)
  (e : Spec (.of F₁) ⟶ Spec (.of F)) (hx : x₁ ≫ s = e ≫ x)

/-- The transport `Le^* Lx^* C ≅ Lx₁^* Ls^* C ⟶ Lx₁^* C₁` of the square `x₁ ≫ s = e ≫ x`. -/
def pointPullbackTransport :
    L((e)^*⟦Λ⟧).obj (L((x)^*⟦Λ⟧).obj C) ⟶ L((x₁)^*⟦Λ⟧).obj C₁ :=
  (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x₁)^*⟦Λ⟧).map m

instance [IsIso m] : IsIso (pointPullbackTransport Λ s m x x₁ e hx) := by
  unfold pointPullbackTransport
  infer_instance

/-- The map of stalk coefficient complexes from `C` at `x` to `C₁` at `x₁` along `s`, `e`
and `m`. -/
def pointStalkPullback : pointStalkComplex Λ f C x ⟶ pointStalkComplex Λ f₁ C₁ x₁ :=
  pointCoefficientPullback Λ e (pointPullbackTransport Λ s m x x₁ e hx)

theorem bijective_homology_pointStalkPullback [IsIso e] [IsIso m] (n : ℤ) :
    Function.Bijective
      ((DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ)) n).map
        (pointStalkPullback Λ s m x x₁ e hx)).hom :=
  bijective_homology_pointCoefficientPullback Λ e n _

variable (act : ∀ (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (act₁ : ∀ (σ : Gal(endGenericClosure k₁/endField k₁))
    (hσ : (strictRingGalois σ).comp ι₁ = ι₁),
    L((strictChartSpecialGalois f₁ σ hσ)^*⟦Λ⟧).obj C₁ ⟶ C₁)
  (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
  (σ₁ : Gal(endGenericClosure k₁/endField k₁)) (hσ₁ : (strictRingGalois σ₁).comp ι₁ = ι₁)
  (τ : F →+* F) (τ₁ : F₁ →+* F₁)
  (hxσ : x ≫ strictChartSpecialGalois f σ hσ = Spec.map (CommRingCat.ofHom τ) ≫ x)
  (hxσ₁ : x₁ ≫ strictChartSpecialGalois f₁ σ₁ hσ₁ = Spec.map (CommRingCat.ofHom τ₁) ≫ x₁)
  (hs : strictChartSpecialGalois f₁ σ₁ hσ₁ ≫ s = s ≫ strictChartSpecialGalois f σ hσ)
  (he : Spec.map (CommRingCat.ofHom τ₁) ≫ e = e ≫ Spec.map (CommRingCat.ofHom τ))

theorem pointPullbackTransport_eq :
    pointPullbackTransport Λ s m x x₁ e hx =
      (pullbackSquareComparison Λ (CommSq.mk hx)).hom.app C ≫ L((x₁)^*⟦Λ⟧).map m := by
  unfold pointPullbackTransport
  transport_rfl

/-- `pointStalkSemilinearTransport_eq`, restated with the instances of this file. -/
theorem pointStalkSemilinearTransport_eq_comparison {κ : Type u} [Field κ] {A' : Type u} [CommRing A']
    {ι' : A' →+* endStrictRing κ} {X' : Scheme.{u}} {f' : X' ⟶ Spec (.of A')}
    (C' : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (strictChartSpecial ι' f')) Ab.{u + 1})
      (condensedRingObj Λ (strictChartSpecial ι' f'))))
    (act' : ∀ (σ : Gal(endGenericClosure κ/endField κ)) (hσ : (strictRingGalois σ).comp ι' = ι'),
      L((strictChartSpecialGalois f' σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
    {F' : Type u} [CommRing F'] (x' : Spec (.of F') ⟶ strictChartSpecial ι' f')
    (σ' : Gal(endGenericClosure κ/endField κ)) (hσ' : (strictRingGalois σ').comp ι' = ι')
    (τ' : F' →+* F')
    (hx' : x' ≫ strictChartSpecialGalois f' σ' hσ' = Spec.map (CommRingCat.ofHom τ') ≫ x') :
    pointStalkSemilinearTransport Λ C' act' x' σ' hσ' τ' hx' =
      (pullbackSquareComparison Λ (CommSq.mk hx')).hom.app C' ≫ L((x')^*⟦Λ⟧).map (act' σ' hσ') := by
  rw [pullbackSquareComparison_hom_app]
  unfold pointStalkSemilinearTransport
  simp only [Category.assoc]

/-- The transports of the stalk actions commute with `pointPullbackTransport`, given the
compatibility `hact` of `m` with the actions on the special fibres. -/
theorem pointPullbackTransport_semilinearTransport
    (hact : L((s)^*⟦Λ⟧).map (act σ hσ) ≫ m =
      (pullbackSquareComparison Λ (CommSq.mk hs)).hom.app C ≫
        L((strictChartSpecialGalois f₁ σ₁ hσ₁)^*⟦Λ⟧).map m ≫ act₁ σ₁ hσ₁) :
    L((e)^*⟦Λ⟧).map (pointStalkSemilinearTransport Λ C act x σ hσ τ hxσ) ≫
        pointPullbackTransport Λ s m x x₁ e hx =
      (pullbackSquareComparison Λ (CommSq.mk he)).hom.app (L((x)^*⟦Λ⟧).obj C) ≫
        L((Spec.map (CommRingCat.ofHom τ₁))^*⟦Λ⟧).map (pointPullbackTransport Λ s m x x₁ e hx) ≫
        pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁ :=
  pullbackSquareComparison_transport_cube Λ hx hxσ hxσ₁ hs he C (act σ hσ) (act₁ σ₁ hσ₁) m hact
    (pointPullbackTransport Λ s m x x₁ e hx) (pointPullbackTransport_eq Λ s m x x₁ e hx)
    (pointStalkSemilinearTransport Λ C act x σ hσ τ hxσ)
    (pointStalkSemilinearTransport_eq_comparison Λ C act x σ hσ τ hxσ)
    (pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁)
    (pointStalkSemilinearTransport_eq_comparison Λ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁)

include he in
/-- **Equivariance.** If `m` carries the maps `act σ` to `act₁ σ₁` through the square
`s_{σ₁} ≫ s = s ≫ s_σ`, the map `pointStalkPullback` intertwines the stalk actions of `σ` at
`x` and of `σ₁` at `x₁`. -/
theorem pointStalkPullback_pointStalkAction
    (hact : L((s)^*⟦Λ⟧).map (act σ hσ) ≫ m =
      (pullbackSquareComparison Λ (CommSq.mk hs)).hom.app C ≫
        L((strictChartSpecialGalois f₁ σ₁ hσ₁)^*⟦Λ⟧).map m ≫ act₁ σ₁ hσ₁)
    (n : ℤ) (y : pointStalkCohomology Λ f C x n) :
    ((DerivedCategory.homologyFunctor _ n).map (pointStalkPullback Λ s m x x₁ e hx)).hom
        (((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ f C act x σ hσ τ hxσ)).hom y) =
      ((DerivedCategory.homologyFunctor _ n).map
          (pointStalkAction Λ f₁ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁)).hom
        (((DerivedCategory.homologyFunctor _ n).map (pointStalkPullback Λ s m x x₁ e hx)).hom y) := by
  refine (pointSectionsHomEquiv Λ n (L((x₁)^*⟦Λ⟧).obj C₁)).injective ?_
  refine (pointSectionsHomEquiv_pointCoefficientPullback Λ e n
    (pointPullbackTransport Λ s m x x₁ e hx) _).trans ?_
  refine Eq.trans ?_
    (pointSectionsHomEquiv_pointStalkAction Λ f₁ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁ n _).symm
  refine (congrArg (fun v ↦ (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app
      (specZUnitShift Λ n) ≫ L((e)^*⟦Λ⟧).map v ≫ pointPullbackTransport Λ s m x x₁ e hx)
    (pointSectionsHomEquiv_pointStalkAction Λ f C act x σ hσ τ hxσ n y)).trans ?_
  refine Eq.trans ?_ (congrArg (fun v ↦ (leftDerivedUpperStarCompOfEq Λ
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ₁)))).hom.app (specZUnitShift Λ n) ≫
      L((Spec.map (CommRingCat.ofHom τ₁))^*⟦Λ⟧).map v ≫
      pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁)
    (pointSectionsHomEquiv_pointCoefficientPullback Λ e n
      (pointPullbackTransport Λ s m x x₁ e hx) y)).symm
  exact Langlands.CategoryTheory.transport_comp_map_comp
    (Lτ₁ := L((Spec.map (CommRingCat.ofHom τ))^*⟦Λ⟧))
    (Lτ₂ := L((Spec.map (CommRingCat.ofHom τ₁))^*⟦Λ⟧))
    (A' := L((toSpecZ (Spec (.of F₁)))^*⟦Λ⟧).obj (specZUnitShift Λ n))
    (B := L((toSpecZ (Spec (.of F)))^*⟦Λ⟧).obj (specZUnitShift Λ n))
    (Q₀ := L((x)^*⟦Λ⟧).obj C) (Q := L((x₁)^*⟦Λ⟧).obj C₁)
    L((e)^*⟦Λ⟧) (pullbackSquareComparison Λ (CommSq.mk he))
    ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ e)).hom.app (specZUnitShift Λ n))
    (pointPullbackTransport Λ s m x x₁ e hx)
    ((leftDerivedUpperStarCompOfEq Λ
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ)))).hom.app (specZUnitShift Λ n))
    ((leftDerivedUpperStarCompOfEq Λ
      (comp_toSpecZ (Spec.map (CommRingCat.ofHom τ₁)))).hom.app (specZUnitShift Λ n))
    (pointStalkSemilinearTransport Λ C act x σ hσ τ hxσ)
    (pointStalkSemilinearTransport Λ C₁ act₁ x₁ σ₁ hσ₁ τ₁ hxσ₁)
    (pointSectionsHomEquiv Λ n (L((x)^*⟦Λ⟧).obj C) y)
    (specZ_comparison_of_eq Λ e (Spec.map (CommRingCat.ofHom τ))
      (Spec.map (CommRingCat.ofHom τ₁)) he rfl he (specZUnitShift Λ n))
    (pointPullbackTransport_semilinearTransport Λ s m x x₁ e hx act act₁ σ hσ σ₁ hσ₁ τ τ₁ hxσ
      hxσ₁ hs he hact)

end Charts

end Langlands.Henniart.Laumon
