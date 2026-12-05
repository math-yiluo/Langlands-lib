import Langlands.CategoryTheory.FunctorialConeExchange

/-!
# Shifts of the third vertices of a functorial cone

For a functor `T : C ⥤ Triangle D` with distinguished values whose first two vertices are
identified with functors `F` and `G` (`FunctorialCone.ofTriangleFunctor`), and a family of
distinguished triangles `Z` on the morphisms `α.app X`, a morphism of triangles
`ξ : T P' ⟶ (T P)[n]` induces a map `Z P' ⟶ (Z P)[n]` of the third vertices of the family, by
conjugation with the comparison isomorphisms (`FunctorialCone.shiftTransport`). It is the third
component of a morphism from the triangle of `Z` at `P'` to the shift of the triangle of `Z` at
`P`, whose first two components are those of `ξ` under the identifications with `F` and `G`
(`FunctorialCone.exists_triangleHom_shiftTransport`).

If `ξ` is natural in `P` (a natural transformation `shiftFunctor C n ⋙ T ⟶ T ⋙ [n]`) and commutes
with an exchange `Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T`, the transported maps intertwine the actions
`(exchangeTriangle … P c).hom₃` defined by `Ex` and maps `c : Lg P ⟶ P`
(`FunctorialCone.shiftTransport_action`).
-/

namespace Langlands.CategoryTheory

open _root_.CategoryTheory Category Limits Pretriangulated

section Chase

/-- The diagram chase behind `FunctorialCone.shiftTransport_action`: conjugating by isomorphisms
`tQ`, `tKn` and `tK` preserves the intertwining relation `hstar`. -/
theorem shiftTransport_chase {𝒯 : Type*} [Category* 𝒯] (Ls S : 𝒯 ⥤ 𝒯)
    {ZQ ZKn ZP HQ HKn HP : 𝒯} (tQ : ZQ ≅ HQ) (tKn : ZKn ≅ HKn) (tK : ZP ≅ HP)
    (m : HQ ⟶ HKn) (x : HKn ⟶ S.obj HP) (aP : Ls.obj HP ⟶ HP) (aQ : Ls.obj HQ ⟶ HQ)
    (κZ : Ls.obj (S.obj ZP) ⟶ S.obj (Ls.obj ZP)) (κH : Ls.obj (S.obj HP) ⟶ S.obj (Ls.obj HP))
    (hκ : Ls.map (S.map tK.inv) ≫ κZ = κH ≫ S.map (Ls.map tK.inv))
    (hstar : Ls.map m ≫ Ls.map x ≫ κH ≫ S.map aP = aQ ≫ m ≫ x) :
    Ls.map ((tQ.hom ≫ m ≫ tKn.inv) ≫ tKn.hom ≫ x ≫ S.map tK.inv) ≫ κZ ≫
        S.map (Ls.map tK.hom ≫ aP ≫ tK.inv) =
      (Ls.map tQ.hom ≫ aQ ≫ tQ.inv) ≫ (tQ.hom ≫ m ≫ tKn.inv) ≫ tKn.hom ≫ x ≫ S.map tK.inv := by
  have e : S.map (Ls.map tK.inv) ≫ S.map (Ls.map tK.hom) = 𝟙 _ := by
    rw [← S.map_comp, ← Ls.map_comp, Iso.inv_hom_id, Ls.map_id, S.map_id]
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% hκ, reassoc_of% e, reassoc_of% hstar]

/-- The diagram chase behind `FunctorialCone.shiftTransport_action` on the triangles of `T`. -/
theorem shiftTransport_star_chase {𝒯 : Type*} [Category* 𝒯] (Ls S : 𝒯 ⥤ 𝒯)
    {HQ HKn HP HLP HLQ HLKn HP' : 𝒯} {m : HQ ⟶ HKn} {x : HKn ⟶ S.obj HP}
    {κ : Ls.obj (S.obj HP) ⟶ S.obj (Ls.obj HP)} {exP : Ls.obj HP ⟶ HLP} {tc : HLP ⟶ HP}
    {exQ : Ls.obj HQ ⟶ HLQ} {tc' : HLQ ⟶ HQ} {exKn : Ls.obj HKn ⟶ HLKn} {lcs : HLKn ⟶ HP'}
    {xL : HP' ⟶ S.obj HLP} {tcn : HP' ⟶ HKn} {lm : HLQ ⟶ HLKn}
    (hD3 : Ls.map x ≫ κ ≫ S.map exP = exKn ≫ lcs ≫ xL)
    (hξ : tcn ≫ x = xL ≫ S.map tc)
    (hEx : Ls.map m ≫ exKn = exQ ≫ lm)
    (hc : lm ≫ lcs ≫ tcn = tc' ≫ m) :
    Ls.map m ≫ Ls.map x ≫ κ ≫ S.map (exP ≫ tc) = (exQ ≫ tc') ≫ m ≫ x := by
  rw [S.map_comp, reassoc_of% hD3, ← hξ, reassoc_of% hEx, reassoc_of% hc, Category.assoc]

end Chase

variable {C : Type*} [Category* C] {D : Type*} [catD : Category D] [Preadditive D]
  [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F G : C ⥤ D} {α : F ⟶ G}

namespace FunctorialCone

variable (T : C ⥤ Triangle D) (e₁ : T ⋙ Triangle.π₁ ≅ F) (e₂ : T ⋙ Triangle.π₂ ≅ G)
  (h : Functor.whiskerLeft T Triangle.π₁Toπ₂ ≫ e₂.hom = e₁.hom ≫ α)
  (hT : ∀ X, T.obj X ∈ distTriang D)
  {Z : C → D} {v : ∀ X, G.obj X ⟶ Z X} {w : ∀ X, Z X ⟶ (F.obj X)⟦(1 : ℤ)⟧}
  (hd : ∀ X, Triangle.mk (α.app X) (v X) (w X) ∈ distTriang D) (n : ℤ)

section Vertex

variable {P P' : C} (ξ : T.obj P' ⟶ (Triangle.shiftFunctor D n).obj (T.obj P))

/-- The map `Z P' ⟶ (Z P)[n]` of third vertices of the family `Z` induced by a morphism of
triangles `ξ : T P' ⟶ (T P)[n]`: its third component, conjugated by the comparison isomorphisms
of the functorial cone `ofTriangleFunctor T e₁ e₂ h hT`. -/
noncomputable def shiftTransport : Z P' ⟶ (Z P)⟦n⟧ :=
  ((ofTriangleFunctor T e₁ e₂ h hT).thirdIso (hd P')).hom ≫ ξ.hom₃ ≫
    ((ofTriangleFunctor T e₁ e₂ h hT).thirdIso (hd P)).inv⟦n⟧'

/-- The transported map of an isomorphism of triangles is an isomorphism. -/
theorem isIso_shiftTransport (hξ : IsIso ξ) : IsIso (shiftTransport T e₁ e₂ h hT hd n ξ) := by
  have : IsIso ξ.hom₃ := inferInstanceAs (IsIso (Triangle.π₃.map ξ))
  unfold shiftTransport
  exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' this
    (Functor.map_isIso (shiftFunctor D n) ((ofTriangleFunctor T e₁ e₂ h hT).thirdIso (hd P)).inv))

/-- **The transported map is the third component of a morphism of triangles.** If the first two
components of `ξ` correspond, under the identifications `e₁` and `e₂`, to maps `sF` and `sG`, then
`shiftTransport` is the third component of a morphism from the triangle of `Z` at `P'` to the
shift of the triangle of `Z` at `P` with first two components `sF` and `sG`. -/
theorem exists_triangleHom_shiftTransport (sF : F.obj P' ⟶ (F.obj P)⟦n⟧)
    (sG : G.obj P' ⟶ (G.obj P)⟦n⟧)
    (h₁ : ξ.hom₁ ≫ (e₁.hom.app P)⟦n⟧' = e₁.hom.app P' ≫ sF)
    (h₂ : ξ.hom₂ ≫ (e₂.hom.app P)⟦n⟧' = e₂.hom.app P' ≫ sG) :
    ∃ τ : Triangle.mk (α.app P') (v P') (w P') ⟶
        (Triangle.shiftFunctor D n).obj (Triangle.mk (α.app P) (v P) (w P)),
      τ.hom₁ = sF ∧ τ.hom₂ = sG ∧ τ.hom₃ = shiftTransport T e₁ e₂ h hT hd n ξ := by
  refine ⟨((ofTriangleFunctor T e₁ e₂ h hT).comparison (hd P')).hom ≫
    (ofTriangleFunctorTriangleIso T e₁ e₂ h hT P').hom ≫ ξ ≫
    (Triangle.shiftFunctor D n).map ((ofTriangleFunctorTriangleIso T e₁ e₂ h hT P).inv ≫
      ((ofTriangleFunctor T e₁ e₂ h hT).comparison (hd P)).inv), ?_, ?_, ?_⟩
  · simp only [comp_hom₁, Triangle.shiftFunctor_map_hom₁, comparison_hom_hom₁,
      comparison_inv_hom₁, ofTriangleFunctorTriangleIso_hom_hom₁,
      ofTriangleFunctorTriangleIso_inv_hom₁]
    erw [Category.id_comp, Category.comp_id, h₁, Iso.inv_hom_id_app_assoc]
  · simp only [comp_hom₂, Triangle.shiftFunctor_map_hom₂, comparison_hom_hom₂,
      comparison_inv_hom₂, ofTriangleFunctorTriangleIso_hom_hom₂,
      ofTriangleFunctorTriangleIso_inv_hom₂]
    erw [Category.id_comp, Category.comp_id, h₂, Iso.inv_hom_id_app_assoc]
  · simp only [comp_hom₃, Triangle.shiftFunctor_map_hom₃, ofTriangleFunctorTriangleIso_hom_hom₃,
      ofTriangleFunctorTriangleIso_inv_hom₃]
    erw [Category.id_comp, Category.id_comp]
    rfl

end Vertex

section Action

variable [HasShift C ℤ] (Ls : D ⥤ D) [Ls.CommShift ℤ] (Lg : C ⥤ C) [Lg.CommShift ℤ]
  (Ex : T ⋙ Ls.mapTriangle ⟶ Lg ⋙ T) (ξ : shiftFunctor C n ⋙ T ⟶ T ⋙ Triangle.shiftFunctor D n)

/-- **The transported shift maps intertwine the actions defined by an exchange.** Let `ξ` be a
natural transformation `shiftFunctor C n ⋙ T ⟶ T ⋙ [n]` compatible at `P` with the exchange `Ex`
(`hEx`, the third component of the identity
`Ls(ξ_P) ≫ (shift compatibility of Ls) ≫ Ex_P[n] = Ex_{P[n]} ≫ T(Lg-shift compatibility) ≫ ξ_{Lg P}`),
and let `c : Lg P ⟶ P`, `c' : Lg Q ⟶ Q` and `cs : Q ⟶ P[n]` satisfy `c' ≫ cs = Lg(cs) ≫
(shift compatibility of Lg) ≫ c[n]`. Then the transported map `transportMap cs ≫ shiftTransport ξ_P`
intertwines the transported actions of `Ex` with `c'` and with `c`, the latter shifted by `n`. -/
theorem shiftTransport_action {P Q : C} (cs : Q ⟶ P⟦n⟧) (c : Lg.obj P ⟶ P) (c' : Lg.obj Q ⟶ Q)
    (hEx : Ls.map (ξ.app P).hom₃ ≫ (Ls.commShiftIso n).hom.app (T.obj P).obj₃ ≫
        ((Ex.app P).hom₃)⟦n⟧' =
      (Ex.app (P⟦n⟧)).hom₃ ≫ (T.map ((Lg.commShiftIso n).hom.app P)).hom₃ ≫
        (ξ.app (Lg.obj P)).hom₃)
    (hc : c' ≫ cs = Lg.map cs ≫ (Lg.commShiftIso n).hom.app P ≫ c⟦n⟧') :
    Ls.map ((ofTriangleFunctor T e₁ e₂ h hT).transportMap hd cs ≫
        shiftTransport T e₁ e₂ h hT hd n (ξ.app P)) ≫
      (Ls.commShiftIso n).hom.app (Z P) ≫
      ((ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT) hd Ls
        (exchangeTriangle T e₁ e₂ h hT Ls Lg Ex P c).hom₃)⟦n⟧' =
    (ofTriangleFunctor T e₁ e₂ h hT).transportHom hd (ofTriangleFunctor T e₁ e₂ h hT) hd Ls
        (exchangeTriangle T e₁ e₂ h hT Ls Lg Ex Q c').hom₃ ≫
      (ofTriangleFunctor T e₁ e₂ h hT).transportMap hd cs ≫
      shiftTransport T e₁ e₂ h hT hd n (ξ.app P) := by
  have hξ : (T.map (c⟦n⟧')).hom₃ ≫ (ξ.app P).hom₃ =
      (ξ.app (Lg.obj P)).hom₃ ≫ ((T.map c).hom₃)⟦n⟧' :=
    congrArg TriangleMorphism.hom₃ (ξ.naturality c)
  have hE : Ls.map (T.map cs).hom₃ ≫ (Ex.app (P⟦n⟧)).hom₃ =
      (Ex.app Q).hom₃ ≫ (T.map (Lg.map cs)).hom₃ :=
    congrArg TriangleMorphism.hom₃ (Ex.naturality cs)
  have hc' : (T.map (Lg.map cs)).hom₃ ≫ (T.map ((Lg.commShiftIso n).hom.app P)).hom₃ ≫
      (T.map (c⟦n⟧')).hom₃ = (T.map c').hom₃ ≫ (T.map cs).hom₃ := by
    rw [← comp_hom₃, ← comp_hom₃, ← T.map_comp, ← T.map_comp, ← comp_hom₃, ← T.map_comp, hc]
  have hstar := shiftTransport_star_chase Ls (shiftFunctor D n) hEx hξ hE hc'
  rw [exchangeTriangle_hom₃, exchangeTriangle_hom₃]
  exact shiftTransport_chase Ls (shiftFunctor D n) _ _ _ _ _ _ _ _ _
    ((Ls.commShiftIso n).hom.naturality _) hstar

end Action

end FunctorialCone

end Langlands.CategoryTheory
