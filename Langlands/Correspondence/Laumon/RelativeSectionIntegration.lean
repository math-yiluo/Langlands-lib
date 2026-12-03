import Langlands.MathlibBase
import WeilConjectures.TraceFormula.BaseChangeCoherence
import WeilConjectures.TraceFormula.Specialization.ComponentUnitClass

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Adjunction

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  {L : B ⥤ A} {F : A ⥤ B} {R : B ⥤ A}
  {L' : B' ⥤ A'} {F' : A' ⥤ B'} {R' : B' ⥤ A'}
  {G : B ⥤ B'} {G' : A ⥤ A'}

private theorem map_adjointPairing_aux
    (left : L ⊣ F) (left' : L' ⊣ F') (right : F ⊣ R) (right' : F' ⊣ R')
    (θ : G ⋙ L' ≅ L ⋙ G') (β : F ⋙ G ⟶ G' ⋙ F') [IsIso β]
    {M N : B}
    (unit_exchange : G.map (left.unit.app M) ≫ β.app (L.obj M) =
      left'.unit.app (G.obj M) ≫ F'.map (θ.hom.app M))
    (γ : L.obj M ⟶ R.obj N) :
    G.map (left.unit.app M ≫ (right.homEquiv _ _).symm γ) =
      left'.unit.app (G.obj M) ≫ (right'.homEquiv _ _).symm
        (θ.hom.app M ≫ G'.map γ ≫ Adjunction.exceptionalBaseChange right right' β N) := by
  have naturality := β.naturality γ
  simp only [Functor.comp_map] at naturality
  have exchange_transpose :
      (right'.homEquiv _ _).symm (Adjunction.exceptionalBaseChange right right' β N) =
        inv (β.app (R.obj N)) ≫ G.map (right.counit.app N) := by
    rw [Adjunction.exceptionalBaseChange, Equiv.symm_apply_apply]
  rw [Adjunction.homEquiv_naturality_left_symm,
    Adjunction.homEquiv_naturality_left_symm, exchange_transpose]
  simp only [Functor.map_comp]
  rw [← reassoc_of% unit_exchange, ← reassoc_of% naturality, IsIso.hom_inv_id_assoc]
  rw [Adjunction.homEquiv_counit, G.map_comp]

private def pullbackSquareCoherence_aux (θ : G ⋙ L' ≅ L ⋙ G')
    {M : B} {M' : B'} {U : A} {U' : A'}
    (e : U ≅ L.obj M) (e' : U' ≅ L'.obj M') (d : M' ≅ G.obj M)
    (d' : U' ≅ G'.obj U) : Prop :=
  e'.hom ≫ L'.map d.hom ≫ θ.hom.app M = d'.hom ≫ G'.map e.hom

private theorem normalize_adjointPairing_aux
    (left' : L' ⊣ F') (right' : F' ⊣ R')
    (θ : G ⋙ L' ≅ L ⋙ G')
    {M : B} {M' : B'} {U : A} {U' : A'}
    (e : U ≅ L.obj M) (e' : U' ≅ L'.obj M') (d : M' ≅ G.obj M)
    (d' : U' ≅ G'.obj U)
    (unit_square : pullbackSquareCoherence_aux θ e e' d d')
    (γ : U ⟶ R.obj M) (δ : G'.obj (R.obj M) ⟶ R'.obj (G.obj M)) :
    d.hom ≫ (left'.unit.app (G.obj M) ≫ (right'.homEquiv _ _).symm
      (θ.hom.app M ≫ G'.map (e.inv ≫ γ) ≫ δ)) ≫ d.inv =
    left'.unit.app M' ≫ (right'.homEquiv _ _).symm
      (e'.inv ≫ d'.hom ≫ G'.map γ ≫ δ ≫ R'.map d.inv) := by
  unfold pullbackSquareCoherence_aux at unit_square
  have h : L'.map d.hom ≫ θ.hom.app M ≫ G'.map e.inv = e'.inv ≫ d'.hom := by
    rw [← cancel_epi e'.hom, Iso.hom_inv_id_assoc, reassoc_of% unit_square]
    rw [← G'.map_comp, Iso.hom_inv_id, G'.map_id, Category.comp_id]
  simp only [Functor.map_comp, Category.assoc]
  rw [← left'.unit_naturality_assoc]
  rw [← Adjunction.homEquiv_naturality_right_symm, ← Adjunction.homEquiv_naturality_left_symm]
  simp only [Category.assoc, reassoc_of% h]

private theorem map_normalizedPairing_aux
    (left : L ⊣ F) (left' : L' ⊣ F') (right : F ⊣ R) (right' : F' ⊣ R')
    (θ : G ⋙ L' ≅ L ⋙ G') (β : F ⋙ G ⟶ G' ⋙ F') [IsIso β]
    {M : B} {M' : B'} {U : A} {U' : A'}
    (e : U ≅ L.obj M) (e' : U' ≅ L'.obj M') (d : M' ≅ G.obj M)
    (d' : U' ≅ G'.obj U)
    (unit_exchange : G.map (left.unit.app M) ≫ β.app (L.obj M) =
      left'.unit.app (G.obj M) ≫ F'.map (θ.hom.app M))
    (unit_square : pullbackSquareCoherence_aux θ e e' d d')
    (γ : U ⟶ R.obj M) :
    d.hom ≫ G.map (left.unit.app M ≫ (right.homEquiv _ _).symm (e.inv ≫ γ)) ≫ d.inv =
    left'.unit.app M' ≫ (right'.homEquiv _ _).symm
      (e'.inv ≫ (d'.hom ≫ G'.map γ ≫ Adjunction.exceptionalBaseChange right right' β M ≫
        R'.map d.inv)) :=
  (congrArg (d.hom ≫ · ≫ d.inv)
    (map_adjointPairing_aux left left' right right' θ β unit_exchange (e.inv ≫ γ))).trans
      (normalize_adjointPairing_aux left' right' θ e e' d d' unit_square γ
        (Adjunction.exceptionalBaseChange right right' β M))

end Adjunction

section Schemes

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "D" Z => Dᵇc(Over.left Z)⟦Profinite.padicAlgClRingObj ℓ⟧
local notation "L" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "adjL" => boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl ℓ
local notation "adjR" => boundedConstructibleUpperShriekAdjunction ℓ

/-- The unit of the monoidal pullback functor on the bounded constructible category. -/
def pullbackUnitIso {U V : Over (Spec (.of k))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
    (q : U ⟶ V) : 𝟙_ (D U) ≅ (L q).obj (𝟙_ (D V)) :=
  Functor.Monoidal.εIso (L q)

local notation "ε" q => pullbackUnitIso ℓ q

variable {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

private def pullbackSquareCoherence (sq : CommSq g' f' f g)
    {N : D Y} {N' : D Y'} {M : D X} {M' : D X'}
    (e : M ≅ (L f).obj N) (e' : M' ≅ (L f').obj N')
    (d : N' ≅ (L g).obj N) (d' : M' ≅ (L g').obj M) : Prop :=
  pullbackSquareCoherence_aux (G := L g) (G' := L g')
    («L» := L f) (L' := L f')
    (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ sq)
    e e' d d'

/-- The unit comparisons of ordinary pullback commute with the comparison for a square. -/
private theorem upperStarUnit_square (sq : CommSq g' f' f g) :
    pullbackSquareCoherence ℓ sq (ε f) (ε f') (ε g) (ε g') := by
  unfold pullbackSquareCoherence pullbackSquareCoherence_aux
  have unit_comp {U V W : Over (Spec (.of k))}
      [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
      [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
      [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
      (p : U ⟶ V) (q : V ⟶ W) :
      (ε (p ≫ q)).hom ≫
          (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ p q).hom.app
            (𝟙_ _) =
        (ε p).hom ≫ (L p).map (ε q).hom := by
    rw [← cancel_mono ((L p).map (ε q).inv ≫ (ε p).inv)]
    unfold pullbackUnitIso
    rw [Category.assoc, boundedConstructibleUpperStarComp_hom_app_unit]
    simp only [Iso.hom_inv_id, Category.assoc]
    rw [← (L p).map_comp_assoc, Iso.hom_inv_id, (L p).map_id, Category.id_comp, Iso.hom_inv_id]
  have unit_cast {p q : X' ⟶ Y} (h : p = q) :
      (ε p).hom ≫ eqToHom (congrArg (fun r : X' ⟶ Y => (L r).obj (𝟙_ _)) h) =
        (ε q).hom := by
    subst q
    simp only [eqToHom_refl, Category.comp_id]
  rw [boundedConstructiblePullbackSquareComparison_hom_app, ← reassoc_of% (unit_comp f' g),
    Iso.hom_inv_id_app_assoc, reassoc_of% (unit_cast sq.w.symm), unit_comp g' f]

/-- Integrate a relative class along a proper map and read the result at the tensor unit. -/
def relativeIntegral (f : X ⟶ Y) [IsProper f.left]
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D Y))) : 𝟙_ (D Y) ⟶ 𝟙_ (D Y) :=
  (adjL f).unit.app (𝟙_ (D Y)) ≫ ((adjR f).homEquiv _ _).symm ((ε f).inv ≫ γ)

/-- The relative integral pairs the proper unit class with the exceptional transpose. -/
theorem relativeIntegral_eq (f : X ⟶ Y) [IsProper f.left]
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D Y))) :
    relativeIntegral ℓ f γ =
      properUnitClass ℓ f ≫ ((adjR f).homEquiv _ _).symm γ := by
  rw [relativeIntegral, Adjunction.homEquiv_naturality_left_symm]
  simp only [boundedConstructibleUpperStarLowerShriekAdjunction_padicAlgCl,
    Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Iso.symm_hom, properUnitClass, pullbackUnitIso, Category.assoc]
  rw [NatTrans.naturality_assoc]

/-- For a structure morphism to the base point, relative integration is Borel–Moore
integration. -/
theorem relativeIntegral_toPoint (X : Over (Spec (.of k))) [QuasiCompact X.hom] [IsProper X.hom]
    (α : BorelMooreSection ℓ X) :
    letI : IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance
    relativeIntegral ℓ (toPoint X) α = α.integral.asHom := by
  have : IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance
  rw [relativeIntegral_eq, BorelMooreSection.integral_eq, unitClass_eq_properUnitClass]

-- Infer the pairing equality before reading its two sides as relative integrals.
set_option linter.defProp false in
private def map_normalizedPairing_checked (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left]
    {N : D Y} {N' : D Y'} {M : D X} {M' : D X'}
    (e : M ≅ (L f).obj N) (e' : M' ≅ (L f').obj N')
    (d : N' ≅ (L g).obj N) (d' : M' ≅ (L g').obj M)
    (unit_square : pullbackSquareCoherence ℓ sq.toCommSq e e' d d')
    (γ : M ⟶ (R f).obj N) :=
  letI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  map_normalizedPairing_aux (G := L g) (G' := L g') (adjL f) (adjL f') (adjR f) (adjR f')
    (boundedConstructiblePullbackSquareComparison (Profinite.padicAlgClRingObj ℓ) ℓ sq.toCommSq)
    (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq) e e' d d'
    (map_unit_app_comp_boundedConstructibleLowerShriekBaseChange_padicAlgCl_app ℓ sq N)
    unit_square γ

set_option linter.defProp false in
private def map_relativeIntegral_checked (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left]
    (unit_square : pullbackSquareCoherence ℓ sq.toCommSq (ε f) (ε f') (ε g) (ε g'))
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D Y))) :=
  map_normalizedPairing_checked ℓ sq (N := 𝟙_ (D Y)) (N' := 𝟙_ (D Y'))
    (M := 𝟙_ (D X)) (M' := 𝟙_ (D X')) (ε f) (ε f') (ε g) (ε g') unit_square γ

set_option linter.defProp false in
set_option maxHeartbeats 65000 in
private def map_relativeIntegral_inferred (sq : IsPullback g' f' f g)
    [IsProper f.left] [IsProper f'.left]
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D Y))) :=
  map_relativeIntegral_checked ℓ sq (upperStarUnit_square ℓ sq.toCommSq) γ

set_option maxHeartbeats 65000 in
/-- The pullback of a relative integral is the integral of the pulled-back class. -/
theorem map_relativeIntegral (sq : IsPullback g' f' f g) [IsProper f.left] [IsProper f'.left]
    (γ : 𝟙_ (D X) ⟶ (R f).obj (𝟙_ (D Y))) :
    (ε g).hom ≫ (L g).map (relativeIntegral ℓ f γ) ≫ (ε g).inv =
      relativeIntegral ℓ f'
        ((ε g').hom ≫ (L g').map γ ≫ upperShriekBaseChange ℓ sq (𝟙_ (D Y)) ≫
          (R f').map (ε g).inv) := by
  have hPairing := map_relativeIntegral_inferred ℓ sq γ
  rw [upperShriekBaseChange_eq_exceptionalBaseChange]
  unfold relativeIntegral
  exact hPairing

end Schemes

end Langlands.Henniart.Laumon
