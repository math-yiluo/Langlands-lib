import Langlands.Ngo.Counting.GeometricCompactProof
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.GaloisActionModule
import WeilConjectures.SixFunctors.NearbyCycles.HomComp
import WeilConjectures.TraceFormula.HomologyWeilLowerStar
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeComponents

/-! # Transfer for compact cohomology of finite étale Galois covers -/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting.EtaleTransfer

universe u

/-- Comparing proper pushforward with compact supports commutes with inserting
an adjunction unit at the top of a tower. -/
private lemma compactTower {DX DY DZ S : Type*} [Category DX] [Category DY] [Category DZ]
    [Category S] {Lg : DY ⥤ DZ} {Rh : DY ⥤ DX} {Rg : DZ ⥤ DY} {Rgh : DZ ⥤ DX}
    {Sh : DY ⥤ DX} {Sg : DZ ⥤ DY} {Sgh : DZ ⥤ DX} {AX : DX ⥤ S} {AY : DY ⥤ S}
    {AZ : DZ ⥤ S} (adjg : Lg ⊣ Rg) (ih : Sh ≅ Rh) (ig : Sg ≅ Rg) (igh : Sgh ≅ Rgh)
    (lc : Rg ⋙ Rh ≅ Rgh) (sc : Sgh ≅ Sg ⋙ Sh) (ch : Sh ⋙ AX ≅ AY)
    (cg : Sg ⋙ AY ≅ AZ) (cgh : Sgh ⋙ AX ≅ AZ)
    (hL : ∀ P, sc.hom.app P ≫ ih.hom.app (Sg.obj P) ≫ Rh.map (ig.hom.app P) =
      igh.hom.app P ≫ lc.inv.app P)
    (hA : ∀ P, cgh.inv.app P ≫ AX.map (sc.hom.app P) = cg.inv.app P ≫ ch.inv.app (Sg.obj P))
    (M : DY) :
    AX.map (Rh.map (adjg.unit.app M) ≫ lc.hom.app (Lg.obj M)) ≫
        AX.map (igh.inv.app _) ≫ cgh.hom.app _ =
      AX.map (ih.inv.app M) ≫ ch.hom.app M ≫ AY.map (adjg.unit.app M) ≫
        AY.map (ig.inv.app _) ≫ cg.hom.app _ := by
  have hc (P : DZ) : ch.hom.app (Sg.obj P) ≫ cg.hom.app P =
      AX.map (sc.inv.app P) ≫ cgh.hom.app P := by
    rw [← cancel_epi (cgh.inv.app P ≫ AX.map (sc.hom.app P))]
    simp only [Category.assoc, ← AX.map_comp_assoc, Iso.hom_inv_id_app, AX.map_id,
      Category.id_comp, Iso.inv_hom_id_app]
    rw [← Category.assoc, hA, Category.assoc, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  have hi (P : DZ) : Rh.map (ig.inv.app P) ≫ ih.inv.app (Sg.obj P) ≫ sc.inv.app P =
      lc.hom.app P ≫ igh.inv.app P := by
    rw [← cancel_epi (lc.inv.app P), ← cancel_epi (igh.hom.app P), Iso.inv_hom_id_app_assoc,
      Iso.hom_inv_id_app, ← Category.assoc, ← hL]
    simp only [Category.assoc, ← Rh.map_comp_assoc, Iso.hom_inv_id_app, Rh.map_id,
      Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [← ch.hom.naturality_assoc, ← ch.hom.naturality_assoc, hc]
  simp only [Functor.comp_map, ← AX.map_comp_assoc]
  rw [← ih.inv.naturality_assoc, ← ih.inv.naturality_assoc, hi, Category.assoc]

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)] {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]

set_option hygiene false in
local notation "Λℓ" => Profinite.padicAlgClRingObj ℓ

set_option maxHeartbeats 1200000

private lemma compHom (g : Z ⟶ Y) (h : Y ⟶ X) (M : Dᵇc(Z.left)⟦Λℓ⟧) :
    ((boundedConstructibleLowerStarComp ℓ g h).hom.app M).hom =
      (rightDerivedLowerStarComp Λℓ g.left h.left).hom.app M.obj := by
  have hi : ((boundedConstructibleLowerStarComp ℓ g h).inv.app M).hom =
      (rightDerivedLowerStarComp Λℓ g.left h.left).inv.app M.obj :=
    boundedConstructibleLowerStarComp_inv_app_hom ℓ g h M
  erw [← cancel_mono ((rightDerivedLowerStarComp Λℓ g.left h.left).inv.app M.obj),
    Iso.hom_inv_id_app, ← hi, ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
  rfl

/-- Proper comparison, followed by the coefficient identification on the unit. -/
private def comparison (h : Y ⟶ X) [IsProper h.left] :
    (boundedConstructibleLowerShriek ℓ (toPoint X)).obj ((boundedConstructibleLowerStar ℓ h).obj
      ((boundedConstructibleUpperStar Λℓ ℓ h).obj (𝟙_ _))) ≅ compactUnit ℓ Y :=
  (boundedConstructibleLowerShriek ℓ (toPoint X)).mapIso
    ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h).symm.app _) ≪≫
  (boundedConstructibleLowerShriekCompToPoint ℓ h).app _ ≪≫
  (boundedConstructibleLowerShriek ℓ (toPoint Y)).mapIso
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar Λℓ ℓ h)).symm

private lemma unitComparison (h : Y ⟶ X) [IsProper h.left] :
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ h).unit.app (𝟙_ _)) ≫
        (comparison ℓ h).hom = compactUnitMap ℓ h := by
  unfold compactUnitMap compactUnit
  rw [compactPullback_app]
  rw [Category.assoc, Category.assoc]
  rfl

/-- Unit transport along a map of covers, in the full subcategory. -/
private def transport (g : Z ⟶ Y) (h : Y ⟶ X) {j : Z ⟶ X} (w : g ≫ h = j)
    (M : Dᵇc(X.left)⟦Λℓ⟧) :
    (boundedConstructibleLowerStar ℓ h).obj ((boundedConstructibleUpperStar Λℓ ℓ h).obj M) ⟶
    (boundedConstructibleLowerStar ℓ j).obj ((boundedConstructibleUpperStar Λℓ ℓ j).obj M) :=
  ObjectProperty.homMk (derivedUnitTransport Λℓ g.left
    (p := h.left) (q := h.left) (p₁ := j.left) (q₁ := j.left)
    (congrArg (fun t ↦ t.left) w) (congrArg (fun t ↦ t.left) w) M.obj)

private lemma transportComp (g : Z ⟶ Y) (h : Y ⟶ X) (M : Dᵇc(X.left)⟦Λℓ⟧) :
    transport ℓ g h rfl M =
      (boundedConstructibleLowerStar ℓ h).map
          ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app
            ((boundedConstructibleUpperStar Λℓ ℓ h).obj M)) ≫
        (boundedConstructibleLowerStarComp ℓ g h).hom.app _ ≫
        (boundedConstructibleLowerStar ℓ (g ≫ h)).map
          ((boundedConstructibleUpperStarComp Λℓ ℓ g h).inv.app M) := by
  ext1
  simp only [ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleLowerStar_map_hom,
    boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom, compHom,
    boundedConstructibleUpperStarComp_inv_app_hom]
  exact derivedUnitTransport_rfl Λℓ g.left h.left h.left M.obj

private lemma tower (g : Z ⟶ Y) (h : Y ⟶ X) [IsProper g.left] [IsProper h.left]
    (M : Dᵇc(Y.left)⟦Λℓ⟧) :
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleLowerStar ℓ h).map
          ((boundedConstructibleUpperStarLowerStarAdjunction ℓ g).unit.app M) ≫
        (boundedConstructibleLowerStarComp ℓ g h).hom.app _) ≫
      (boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (g ≫ h)).inv.app _) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ (g ≫ h)).hom.app _ =
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h).inv.app M) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ h).hom.app M ≫
      (compactPullback ℓ g).app M := by
  rw [compactPullback_app]
  exact compactTower (boundedConstructibleUpperStarLowerStarAdjunction ℓ g)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ g)
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (g ≫ h))
    (boundedConstructibleLowerStarComp ℓ g h)
    (boundedConstructibleLowerShriekComp_padicAlgCl ℓ g h)
    (boundedConstructibleLowerShriekCompToPoint ℓ h)
    (boundedConstructibleLowerShriekCompToPoint ℓ g)
    (boundedConstructibleLowerShriekCompToPoint ℓ (g ≫ h))
    (boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl_comp ℓ g h)
    (boundedConstructibleLowerShriekCompToPoint_assoc ℓ g h) M

private lemma comparisonHom (h : Y ⟶ X) [IsProper h.left] :
    (comparison ℓ h).hom =
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map
        ((boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ h).inv.app _) ≫
      (boundedConstructibleLowerShriekCompToPoint ℓ h).hom.app _ ≫
      (boundedConstructibleLowerShriek ℓ (toPoint Y)).map
        (Functor.Monoidal.εIso (boundedConstructibleUpperStar Λℓ ℓ h)).inv := rfl

/-- Unit transport becomes the actual proper pullback on compact supports. -/
private lemma transportComparison (g : Z ⟶ Y) (h : Y ⟶ X) {j : Z ⟶ X} (w : g ≫ h = j)
    [IsProper g.left] [IsProper h.left] [IsProper j.left] :
    (boundedConstructibleLowerShriek ℓ (toPoint X)).map (transport ℓ g h w (𝟙_ _)) ≫
      (comparison ℓ j).hom = (comparison ℓ h).hom ≫ compactUnitMap ℓ g := by
  subst j
  rw [transportComp, ← Category.assoc, Functor.map_comp, Category.assoc,
    comparisonHom, comparisonHom, compactUnitMap]
  unfold compactUnit
  let R := boundedConstructibleLowerShriekIsoLowerStar_padicAlgCl ℓ (g ≫ h)
  let B := boundedConstructibleLowerShriekCompToPoint ℓ (g ≫ h)
  rw [← Functor.map_comp_assoc _ ((boundedConstructibleLowerStar ℓ (g ≫ h)).map
        ((boundedConstructibleUpperStarComp Λℓ ℓ g h).inv.app (𝟙_ _))), R.inv.naturality,
    Functor.map_comp _ (R.inv.app _), Category.assoc]
  have hn := B.hom.naturality ((boundedConstructibleUpperStarComp Λℓ ℓ g h).inv.app (𝟙_ _))
  simp only [Functor.comp_map] at hn
  erw [reassoc_of% hn, reassoc_of% (tower ℓ g h ((boundedConstructibleUpperStar Λℓ ℓ h).obj (𝟙_ _)))]
  simp only [Category.assoc]
  rw [← boundedConstructibleUpperStarComp_hom_app_unit ℓ g h, ← Functor.map_comp,
    Iso.inv_hom_id_app_assoc, Functor.map_comp, compactPullback_naturality_assoc]

section Galois

variable (h : Y ⟶ X) [IsFinite h.left] [Etale h.left] [Surjective h.left]
  {Γ : Type u} [Group Γ] [Fintype Γ] (ρ : Γ → (Y ≅ Y)) (w : ∀ a, (ρ a).hom ≫ h = h)
  (mul : ∀ a b, (ρ a).hom ≫ (ρ b).hom = (ρ (a * b)).hom)
  (gal : IsGaloisAction h.left (fun a ↦ (ρ a).hom.left))

include w mul gal in
private lemma traceOnBase (M : Dᵇc(X.left)⟦Λℓ⟧) :
    ∃ t : (boundedConstructibleLowerStar ℓ h).obj ((boundedConstructibleUpperStar Λℓ ℓ h).obj M)
        ⟶ M, (boundedConstructibleUpperStarLowerStarAdjunction ℓ h).unit.app M ≫ t =
          Fintype.card Γ • 𝟙 M ∧
        t ≫ (boundedConstructibleUpperStarLowerStarAdjunction ℓ h).unit.app M =
          ∑ a, transport ℓ (ρ a).hom h (w a) M := by
  let d := fun a ↦ (ρ a).hom.left
  have wd : ∀ a, d a ≫ h.left = h.left := fun a ↦ congrArg (fun t ↦ t.left) (w a)
  have md : ∀ a b, d a ≫ d b = d (a * b) := fun a b ↦ congrArg (fun t ↦ t.left) (mul a b)
  refine ⟨ObjectProperty.homMk ((derivedGaloisTrace Λℓ h.left wd md gal).app M.obj), ?_, ?_⟩
  · have ht := congr_app (derivedUnit_comp_derivedGaloisTrace Λℓ h.left wd md gal) M.obj
    simp only [NatTrans.comp_app, NatTrans.app_nsmul, NatTrans.id_app] at ht
    apply (boundedConstructible _).ι.map_injective
    rw [Functor.map_nsmul, Functor.map_comp, ObjectProperty.ι_map,
      boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom]
    exact ht
  · have ht := congr_app (derivedGaloisTrace_comp_derivedUnit Λℓ h.left wd md gal) M.obj
    simp only [NatTrans.comp_app, NatTrans.app_sum] at ht
    apply (boundedConstructible _).ι.map_injective
    rw [Functor.map_sum, Functor.map_comp]
    simp only [ObjectProperty.ι_map, boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom]
    refine ht.trans (Finset.sum_congr rfl fun a _ ↦ ?_)
    have : IsIso (d a) := inferInstanceAs (IsIso ((Over.forget _).map (ρ a).hom))
    exact (derivedUnitTransport_eq_derivedGaloisAction_app Λℓ h.left wd a a
      (unitTransportHomotopyCompatible Λℓ _ _)
      (CondensedRing.galoisAction_eq_unitTransport Λℓ _ wd a) M.obj).symm

omit [Group Γ] in
private lemma mapTrace {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {U V : C} {W : D} (e : F.obj V ≅ W) (u : U ⟶ V)
    (t : V ⟶ U) (c : Γ → (V ⟶ V)) (p : F.obj U ⟶ W) (q : Γ → (W ⟶ W))
    (ht : u ≫ t = Fintype.card Γ • 𝟙 U) (hn : t ≫ u = ∑ a, c a)
    (hp : F.map u ≫ e.hom = p) (hq : ∀ a, F.map (c a) ≫ e.hom = e.hom ≫ q a) :
    ∃ T : W ⟶ F.obj U, p ≫ T = Fintype.card Γ • 𝟙 _ ∧ T ≫ p = ∑ a, q a := by
  subst p
  refine ⟨e.inv ≫ F.map t, ?_, ?_⟩
  · rw [Category.assoc, Iso.hom_inv_id_assoc, ← F.map_comp, ht, F.map_nsmul, F.map_id]
  · rw [Category.assoc, ← F.map_comp_assoc, hn, F.map_sum, Preadditive.sum_comp,
      Preadditive.comp_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [hq, Iso.inv_hom_id_assoc]

include w mul gal in
private lemma traceCompact :
    ∃ t : compactUnit ℓ Y ⟶ compactUnit ℓ X,
      compactUnitMap ℓ h ≫ t = Fintype.card Γ • 𝟙 _ ∧
      t ≫ compactUnitMap ℓ h = ∑ a, compactUnitMap ℓ (ρ a).hom := by
  obtain ⟨t, ht, hn⟩ := traceOnBase ℓ h ρ w mul gal (𝟙_ _)
  exact mapTrace (boundedConstructibleLowerShriek ℓ (toPoint X)) (comparison ℓ h)
    _ t (fun a ↦ transport ℓ (ρ a).hom h (w a) (𝟙_ _)) _
    (fun a ↦ compactUnitMap ℓ (ρ a).hom) ht hn (unitComparison ℓ h)
    (fun a ↦ transportComparison ℓ (ρ a).hom h (w a))

omit [Group Γ] in
private lemma ofTrace {E : Type*} [Field E] [CharZero E] [Nonempty Γ]
    {C : Type*} [Category C] [Preadditive C] (F : C ⥤ ModuleCat.{u+1} E) [F.Additive]
    {U V : C} (p : U ⟶ V) (t : V ⟶ U) (q : Γ → (V ⟶ V))
    (ht : p ≫ t = Fintype.card Γ • 𝟙 _) (hn : t ≫ p = ∑ a, q a) :
    Function.Injective (F.map p).hom ∧
      ∀ v : F.obj V, (∀ a, (F.map (q a)).hom v = v) → v ∈ LinearMap.range (F.map p).hom := by
  have hp := congrArg F.map ht
  have hq := congrArg F.map hn
  rw [F.map_comp, F.map_nsmul, F.map_id] at hp
  rw [F.map_comp, F.map_sum] at hq
  have hne : (Fintype.card Γ : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have he (x : F.obj U) : (F.map t).hom ((F.map p).hom x) = (Fintype.card Γ : E) • x := by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, hp, Nat.cast_smul_eq_nsmul]
    rfl
  constructor
  · intro x y hxy
    apply smul_right_injective _ hne
    exact (he x).symm.trans ((congrArg (F.map t).hom hxy).trans (he y))
  · intro v hv
    refine ⟨(Fintype.card Γ : E)⁻¹ • (F.map t).hom v, ?_⟩
    rw [map_smul, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hq, ModuleCat.hom_sum,
      LinearMap.sum_apply]
    simp only [hv, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul E,
      inv_smul_smul₀ hne]

include w mul gal in
/-- For a finite étale Galois cover the proper pullback is injective, and
all classes fixed by the covering transformations lie in its range. -/
theorem compactDescent (i : ℤ) :
    Function.Injective (compactMap ℓ i h) ∧
    ∀ v, (∀ a, compactMap ℓ i (ρ a).hom v = v) → v ∈ LinearMap.range (compactMap ℓ i h) := by
  obtain ⟨t, ht, hn⟩ := traceCompact ℓ h ρ w mul gal
  let F := (boundedConstructible (condensedRingObj Λℓ (point k).left)).ι ⋙ gradedHom ℓ k (-i)
  exact ofTrace F (compactUnitMap ℓ h) t (fun a ↦ compactUnitMap ℓ (ρ a).hom) ht hn

end Galois

end Langlands.Ngo.Counting.EtaleTransfer
