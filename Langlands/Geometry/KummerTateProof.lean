import Langlands.Geometry.KummerTate
import WeilConjectures.WeilSheaf.SmoothPurityTateTowerProjection

/-! # Naturality of the passage from compatible roots to the Tate line -/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj

universe u

namespace Langlands.Geometry

namespace KummerTate

variable {X Y : Scheme.{u}} (ℓ : ℕ) (g : X ⟶ Y)

/-- Pullback of abelian sheaves on the small pro-étale sites. -/
abbrev pullAb := upperStar Ab.{u+1} g

/-- The finite projection after pullback and comparison of roots. -/
def leg (n : ℕ) : (pullAb g).obj (roots Y ℓ) ⟶ rootsOfUnitySheaf X (ℓ ^ n) :=
  (pullAb g).map (pr Y ℓ n) ≫ upperStarRootsOfUnitySheafHom g (ℓ ^ n)

lemma leg_step (n : ℕ) : leg ℓ g (n + 1) ≫ transition X ℓ n = leg ℓ g n := by
  have h : (pullAb g).map (transition Y ℓ n) ≫ upperStarRootsOfUnitySheafHom g (ℓ ^ n) =
      upperStarRootsOfUnitySheafHom g (ℓ ^ (n + 1)) ≫ transition X ℓ n :=
    upperStar_map_rootsOfUnityTransition_comp_upperStarRootsOfUnitySheafHom ℓ g n
  rw [leg, leg, Category.assoc, ← h, ← Category.assoc, ← Functor.map_comp, pr_transition]

/-- The same projection expressed in the kernel model for the finite roots. -/
def legKer (n : ℕ) : (pullAb g).obj (roots Y ℓ) ⟶ kernel ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)) :=
  leg ℓ g n ≫ (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).hom

lemma legKer_ι (n : ℕ) : legKer ℓ g n ≫ kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)) =
    leg ℓ g n ≫ inc X (ℓ ^ n) := Category.assoc _ _ _

/-- The pulled-back projections form a cone over the kernel tower on `X`. -/
def rootCone : Cone (Scheme.ProEt.rootsOfUnityTower X ℓ) where
  pt := (pullAb g).obj (roots Y ℓ)
  π := NatTrans.ofOpSequence (fun n => legKer ℓ g n) (by
    intro n
    rw [Scheme.ProEt.rootsOfUnityTower_map]
    refine (Category.id_comp (legKer ℓ g n)).trans ?_
    change legKer ℓ g n = legKer ℓ g (n + 1) ≫ Scheme.ProEt.rootsOfUnityTransition X (ℓ ^ n) ℓ
    apply (cancel_mono (kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)))).mp
    rw [legKer_ι]
    refine Eq.trans ?_ (Category.assoc (legKer ℓ g (n + 1))
      (Scheme.ProEt.rootsOfUnityTransition X (ℓ ^ n) ℓ) (kernel.ι ((ℓ ^ n) • 𝟙 (Scheme.ProEt.gmSheaf X)))).symm
    refine Eq.trans ?_ (congrArg (legKer ℓ g (n + 1) ≫ ·)
      (Scheme.ProEt.rootsOfUnityTransition_ι X (ℓ ^ n) ℓ).symm)
    change _ = legKer ℓ g (n + 1) ≫ kernel.ι ((ℓ ^ (n + 1)) • 𝟙 (Scheme.ProEt.gmSheaf X)) ≫ _
    rw [← Category.assoc, legKer_ι, Category.assoc, ← transition_inc,
      ← Category.assoc, leg_step])

/-- The comparison on inverse limits prescribed by the finite projections. -/
def pullRoots : (pullAb g).obj (roots Y ℓ) ⟶ roots X ℓ := limit.lift _ (rootCone ℓ g)

lemma pullRoots_pr (n : ℕ) : pullRoots ℓ g ≫ pr X ℓ n = leg ℓ g n := by
  have h : pullRoots ℓ g ≫ limit.π (Scheme.ProEt.rootsOfUnityTower X ℓ) (op n) = legKer ℓ g n :=
    limit.lift_π (rootCone ℓ g) (op n)
  exact (Category.assoc _ _ _).symm.trans ((congrArg
    (· ≫ (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).inv) h).trans
    (by change (leg ℓ g n ≫ (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).hom) ≫ _ = _
        rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]))

lemma unique (a : (pullAb g).obj (roots Y ℓ) ⟶ roots X ℓ)
    (ha : ∀ n, a ≫ pr X ℓ n = leg ℓ g n) : a = pullRoots ℓ g := by
  apply limit.hom_ext
  rintro ⟨n⟩
  apply (cancel_mono (rootsOfUnitySheafIsoKernel X (ℓ ^ n)).inv).mp
  exact (Category.assoc _ _ _).trans
    ((ha n).trans ((pullRoots_pr ℓ g n).symm.trans (Category.assoc _ _ _).symm))

variable [Fact ℓ.Prime]

lemma integral_pr (Z : Scheme.{u}) (n : ℕ) :
    integral Z ℓ ≫ limit.π (tateModuleSystem Z ℓ) (op n) = (freeInt Z ℓ).map (pr Z ℓ n) :=
  limit.lift_π (integralCone Z ℓ) (op n)

variable {k : Type u} [Field k] [NeZero (ℓ : k)] (f : Y ⟶ Spec (.of k))

/-- Check the pullback square after one projection using naturality of the free module comparison. -/
private lemma projection_square {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] (F : A ⥤ C) (G : B ⥤ D) (P : C ⥤ D) (Q : A ⥤ B)
    (e : F ⋙ P ≅ Q ⋙ G) {R M : A} {S N : B} {T : C} {U : D}
    (i : F.obj R ⟶ T) (j : G.obj S ⟶ U) (a : Q.obj R ⟶ S) (b : P.obj T ⟶ U)
    (p : R ⟶ M) (q : S ⟶ N) (c : Q.obj M ⟶ N) (r : T ⟶ F.obj M) (s : U ⟶ G.obj N)
    (hi : i ≫ r = F.map p) (hj : j ≫ s = G.map q) (ha : a ≫ q = Q.map p ≫ c)
    (hb : b ≫ s = P.map r ≫ e.hom.app M ≫ G.map c) :
    (P.map i ≫ b) ≫ s = (e.hom.app R ≫ G.map a ≫ j) ≫ s := by
  have he := e.hom.naturality p
  simp only [Functor.comp_map] at he
  rw [Category.assoc, hb, ← Category.assoc, ← Functor.map_comp, hi,
    ← Category.assoc, he, Category.assoc, ← Functor.map_comp,
    Category.assoc, Category.assoc, hj, ← Functor.map_comp, ha]

/-- Transport the pullback square along coefficient extension using its compatibility on free modules. -/
private lemma extend_square {A B C D E H : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] [Category* E] [Category* H]
    (F : A ⥤ C) (G : B ⥤ D) (P : C ⥤ D) (Q : A ⥤ B) (e : F ⋙ P ≅ Q ⋙ G)
    (F' : A ⥤ E) (G' : B ⥤ H) (P' : E ⥤ H) (e' : F' ⋙ P' ≅ Q ⋙ G')
    (L : C ⥤ E) (K : D ⥤ H) (l : F ⋙ L ≅ F') (m : G ⋙ K ≅ G') (t : P ⋙ K ≅ L ⋙ P')
    {R : A} {S : B} {T : C} {U : D}
    (i : F.obj R ⟶ T) (j : G.obj S ⟶ U) (a : Q.obj R ⟶ S) (b : P.obj T ⟶ U)
    (h : P.map i ≫ b = e.hom.app R ≫ G.map a ≫ j)
    (w : K.map (e.hom.app R) ≫ m.hom.app (Q.obj R) =
      t.hom.app (F.obj R) ≫ P'.map (l.hom.app R) ≫ e'.hom.app R) :
    P'.map (l.inv.app R ≫ L.map i) ≫ t.inv.app T ≫ K.map b =
      e'.hom.app R ≫ G'.map a ≫ m.inv.app S ≫ K.map j := by
  have ht := t.inv.naturality i
  have hm := m.inv.naturality a
  simp only [Functor.comp_map] at ht hm
  have wc : P'.map (l.inv.app R) ≫ t.inv.app (F.obj R) ≫ K.map (e.hom.app R) =
      e'.hom.app R ≫ m.inv.app (Q.obj R) := by
    apply (cancel_mono (m.hom.app (Q.obj R))).mp
    simp only [Category.assoc, w, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
    rw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_app, P'.map_id, Category.id_comp]
    exact (Category.comp_id _).symm
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (P'.map (L.map i)), ht,
    Category.assoc, ← Functor.map_comp, h, Functor.map_comp, Functor.map_comp,
    ← Category.assoc (t.inv.app _), ← Category.assoc, wc, Category.assoc,
    ← Category.assoc (G'.map a), hm, Category.assoc]

section Tower

open MonoidalCategory

-- Use the monoidal structure of the coefficient category in `CondensedRing.upperStar`.
attribute [local instance 2000] GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {M : ℕ → Sheaf (Scheme.ProEt.topology Y) Ab.{u+1}} (t : ∀ n, M (n + 1) ⟶ M n)
  {N : ℕ → Sheaf (Scheme.ProEt.topology X) Ab.{u+1}} (s : ∀ n, N (n + 1) ⟶ N n)
  (e : ∀ n, (pullAb g).obj (M n) ≅ N n)
  (he : ∀ n, (pullAb g).map (t n) ≫ (e n).hom = (e (n + 1)).hom ≫ s n)

set_option hygiene false in
local notation "FY" => Mod.freeFunctor (condensedRingObj Λ Y)
set_option hygiene false in
local notation "FX" => Mod.freeFunctor (condensedRingObj Λ X)
set_option hygiene false in
local notation "TY" => Functor.ofOpSequence (X := fun n ↦ (FY).obj (M n)) (fun n ↦ (FY).map (t n))
set_option hygiene false in
local notation "TX" => Functor.ofOpSequence (X := fun n ↦ (FX).obj (N n)) (fun n ↦ (FX).map (s n))

variable (hK : PreservesLimit (TY ⋙ Mod.forget _) (pullAb g))
  {R : Sheaf (Scheme.ProEt.topology Y) Ab.{u+1}} {S : Sheaf (Scheme.ProEt.topology X) Ab.{u+1}}
  (i : (FY).obj R ⟶ limit TY) (j : (FX).obj S ⟶ limit TX) (a : (pullAb g).obj R ⟶ S)
  (p : ∀ n, R ⟶ M n) (q : ∀ n, S ⟶ N n)
  (hi : ∀ n, i ≫ limit.π TY (op n) = (FY).map (p n))
  (hj : ∀ n, j ≫ limit.π TX (op n) = (FX).map (q n))
  (ha : ∀ n, a ≫ q n = (pullAb g).map (p n) ≫ (e n).hom)

include hi hj ha in
private lemma tower_square :
    (CondensedRing.upperStar Λ g).map i ≫ (upperStarLimitFreeTowerIso Λ g t s e he hK).hom =
      (CondensedRing.freeFunctorCompUpperStarIso Λ g).hom.app R ≫ (FX).map a ≫ j := by
  apply limit.hom_ext
  rintro ⟨n⟩
  exact projection_square FY FX (CondensedRing.upperStar Λ g) (pullAb g)
    (CondensedRing.freeFunctorCompUpperStarIso Λ g) i j a
    (upperStarLimitFreeTowerIso Λ g t s e he hK).hom (p n) (q n) (e n).hom
    (limit.π TY (op n)) (limit.π TX (op n)) (hi n) (hj n) (ha n)
    (upperStarLimitFreeTowerIso_hom_comp_π Λ g t s e he hK n)

variable {Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u+1}} [MonObj Λ'] [IsCommMonObj Λ']
  (φ : Λ ⟶ Λ') [IsMonHom φ]

include hi hj ha in
private lemma tower_extend :
    (CondensedRing.upperStar Λ' g).map
        ((Mod.freeFunctorCompExtendScalarsIso (coefficientMap φ Y)).inv.app R ≫
          (Mod.extendScalars (coefficientMap φ Y)).map i) ≫
        (upperStarExtendScalarsLimitFreeTowerIso Λ g t s e φ he hK).hom =
      (CondensedRing.freeFunctorCompUpperStarIso Λ' g).hom.app R ≫
        (Mod.freeFunctor (condensedRingObj Λ' X)).map a ≫
        (Mod.freeFunctorCompExtendScalarsIso (coefficientMap φ X)).inv.app S ≫
        (Mod.extendScalars (coefficientMap φ X)).map j :=
  extend_square FY FX (CondensedRing.upperStar Λ g) (pullAb g)
    (CondensedRing.freeFunctorCompUpperStarIso Λ g)
    (Mod.freeFunctor (condensedRingObj Λ' Y)) (Mod.freeFunctor (condensedRingObj Λ' X))
    (CondensedRing.upperStar Λ' g) (CondensedRing.freeFunctorCompUpperStarIso Λ' g)
    (Mod.extendScalars (coefficientMap φ Y)) (Mod.extendScalars (coefficientMap φ X))
    (Mod.freeFunctorCompExtendScalarsIso (coefficientMap φ Y))
    (Mod.freeFunctorCompExtendScalarsIso (coefficientMap φ X)) (CondensedRing.pullIso φ g)
    i j a (upperStarLimitFreeTowerIso Λ g t s e he hK).hom
    (tower_square g Λ t s e he hK i j a p q hi hj ha)
    (CondensedRing.pullIso_hom_app_free_comp φ g R)

end Tower

/-- Scalar extension of the integral comparison commutes with pullback to `X`. -/
lemma rational_naturality :
    (CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ) g).map (rational Y ℓ) ≫
        (upperStarTateTwistOneIso ℓ g f).hom =
      (CondensedRing.freeFunctorCompUpperStarIso (Profinite.padicAlgClRingObj ℓ) g).hom.app
        (roots Y ℓ) ≫ (freeRat X ℓ).map (pullRoots ℓ g) ≫ rational X ℓ :=
  tower_extend g (Profinite.continuousMapRingObj ℤ_[ℓ])
    (M := fun n => rootsOfUnitySheaf Y (ℓ ^ n)) (N := fun n => rootsOfUnitySheaf X (ℓ ^ n))
    (transition Y ℓ) (transition X ℓ)
    (fun n ↦ have := NeZero.natCast_pow (R := k) ℓ n
      upperStarRootsOfUnitySheafIsoOfInvertible g f (ℓ ^ n))
    (upperStar_map_rootsOfUnityTransition_comp_upperStarRootsOfUnitySheafHom ℓ g)
    (preservesLimit_upperStar_tateModuleSystem ℓ g f)
    (integral Y ℓ) (integral X ℓ) (pullRoots ℓ g) (pr Y ℓ) (pr X ℓ)
    (integral_pr ℓ Y) (integral_pr ℓ X) (pullRoots_pr ℓ g)
    (Profinite.padicIntRingObjToPadicAlgCl ℓ)

end KummerTate

open KummerTate

/-- Projection formula, unique pullback of compatible roots and naturality on the first Tate line. -/
theorem kummerTate : KummerTateStatement.{u} := by
  intro ℓ _
  refine ⟨integral_pr ℓ, ?_⟩
  intro k _ _ X Y g f
  exact ⟨pullRoots ℓ g, pullRoots_pr ℓ g, KummerTate.unique ℓ g, rational_naturality ℓ g f⟩

end Langlands.Geometry
