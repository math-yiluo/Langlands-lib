import Langlands.Geometry.EtaleFrobeniusCoefficientBaseChange
import Langlands.Geometry.EtaleFrobeniusLocalNaturality

/-! # Base change of special-fibre correspondence coefficients -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Opposite
open EtaleDerivedSections EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R
local notation "Sq[" f "," i "," j "," g "," h "]" => inverseImageSquare R f i j g h

variable {X₀ X₀' C₀ C₀' X X' C C' : Scheme.{u}}
variable {pr : X ⟶ X₀} {pr' : X' ⟶ X₀'} {qr : C ⟶ C₀} {qr' : C' ⟶ C₀'}
variable {p₀ : X₀' ⟶ X₀} {q₀ : C₀' ⟶ C₀} {p : X' ⟶ X} {q : C' ⟶ C}
variable {a₀ b₀ : C₀ ⟶ X₀} {a₀' b₀' : C₀' ⟶ X₀'}
variable {a b : C ⟶ X} {a' b' : C' ⟶ X'}
variable {L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R}

/-- The two orders of pullback around the squares of projections give the
same correspondence coefficient map under the projection comparison. -/
theorem correspondenceCoefficient_baseChange_projection
    (hp : p ≫ pr = pr' ≫ p₀) (hq : q ≫ qr = qr' ≫ q₀)
    (ha₀ : a₀' ≫ p₀ = q₀ ≫ a₀) (hb₀ : b₀' ≫ p₀ = q₀ ≫ b₀)
    (ha₁ : a ≫ pr = qr ≫ a₀) (hb₁ : b ≫ pr = qr ≫ b₀)
    (ha₂ : a' ≫ pr' = qr' ≫ a₀') (hb₂ : b' ≫ pr' = qr' ≫ b₀')
    (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)
    (v : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    Functor.whiskerRight (projectionCoefficientSquareIso L hp).hom I[b'] ≫
        correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₀ hb₀ v) =
      correspondenceCoefficient ha hb (correspondenceCoefficient ha₁ hb₁ v) ≫
        Functor.whiskerRight (projectionCoefficientSquareIso L hp).hom I[a'] := by
  refine NatTrans.ext (funext fun n => ?_)
  let M := L.obj n
  let E := (Sq[pr, p₀, p, pr', hp]).app M
  let T := Sq[qr, q₀, q, qr', hq]
  let A₀ := (Sq[p₀, a₀, a₀', q₀, ha₀]).app M
  let B₀ := (Sq[p₀, b₀, b₀', q₀, hb₀]).app M
  let A₁ := (Sq[pr, a₀, a, qr, ha₁]).app M
  let B₁ := (Sq[pr, b₀, b, qr, hb₁]).app M
  let A₂ := (Sq[pr', a₀', a', qr', ha₂]).app (I[p₀].obj M)
  let B₂ := (Sq[pr', b₀', b', qr', hb₂]).app (I[p₀].obj M)
  let A := (Sq[p, a, a', q, ha]).app (I[pr].obj M)
  let B := (Sq[p, b, b', q, hb]).app (I[pr].obj M)
  have hA : I[a'].map E.hom ≫ A₂.hom ≫ I[qr'].map A₀.hom =
      A.hom ≫ I[q].map A₁.hom ≫ T.hom.app (I[a₀].obj M) :=
    inverseImageSquare_cube hp hq ha₀ ha₁ ha₂ ha M
  have hB : I[b'].map E.hom ≫ B₂.hom ≫ I[qr'].map B₀.hom =
      B.hom ≫ I[q].map B₁.hom ≫ T.hom.app (I[b₀].obj M) :=
    inverseImageSquare_cube hp hq hb₀ hb₁ hb₂ hb M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, projectionCoefficientSquareIso_hom_app]
  change I[b'].map E.hom ≫ (B₂.hom ≫ I[qr'].map (B₀.hom ≫ I[q₀].map (v.app n) ≫ A₀.inv) ≫ A₂.inv) =
    (B.hom ≫ I[q].map (B₁.hom ≫ I[qr].map (v.app n) ≫ A₁.inv) ≫ A.inv) ≫ I[a'].map E.hom
  apply (cancel_mono (A₂.hom ≫ I[qr'].map A₀.hom)).mp
  simp only [Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← I[qr'].map_comp, A₀.inv_hom_id, reassoc_of% hB, hA, Iso.inv_hom_id_assoc,
    ← I[q].map_comp_assoc A₁.inv A₁.hom, A₁.inv_hom_id]
  rw [I[qr'].map_id ((I[a₀] ⋙ I[q₀]).obj M),
    I[q].map_id ((I[a₀] ⋙ I[qr]).obj M)]
  simp only [Category.id_comp]
  erw [Category.comp_id (I[qr'].map (I[q₀].map (v.app n)))]
  have hn := T.hom.naturality (v.app n)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  change _ ≫ _ ≫ T.hom.app (I[b₀].obj (L.obj n)) ≫ _ =
    _ ≫ _ ≫ _ ≫ T.hom.app (I[a₀].obj (L.obj n))
  rw [hn]

/-- The Frobenius coefficient map on the geometric system obtained by
pulling back the model system. -/
def geometricFrobeniusCoefficient {k : Type u} [Field k] [Finite k]
    (f₀ : X₀ ⟶ Spec (.of k)) {F : X ⟶ X} (j : ℕ)
    (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (L : ℕᵒᵖ ⥤ ModuleSheaf X₀ R) :
    (L ⋙ I[pr]) ⋙ I[F] ⟶ L ⋙ I[pr] :=
  (Functor.associator L I[pr] I[F]).hom ≫ Functor.whiskerLeft L
    (frobeniusCoefficient (𝒪 := R) f₀ pr F j hF)

/-- An isomorphism of closed-model coefficients preserving the map of the
correspondence also preserves the geometric fixed-point sum. -/
theorem fixedPointSum_eq_of_modelCoefficientIso
    {k Ω K : Type u} [Field k] [Finite k] [Field Ω] [Field K] [Algebra R K]
    {F : X ⟶ X} {M : ℕᵒᵖ ⥤ ModuleSheaf X₀ R}
    (s : X ⟶ Spec (.of Ω)) (f₀ : X₀ ⟶ Spec (.of k)) (j : ℕ)
    (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (ha : a ≫ pr = qr ≫ a₀) (hb : b ≫ pr = qr ≫ b₀)
    (e : L ≅ M) (v : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) (w : M ⋙ I[b₀] ⟶ M ⋙ I[a₀])
    (hv : Functor.whiskerRight e.hom I[b₀] ≫ w = v ≫ Functor.whiskerRight e.hom I[a₀]) :
    fixedPointSum K s (geometricFrobeniusCoefficient f₀ j hF L) (correspondenceCoefficient ha hb v) =
      fixedPointSum K s (geometricFrobeniusCoefficient f₀ j hF M) (correspondenceCoefficient ha hb w) := by
  apply fixedPointSum_eq_of_iso K s (Functor.isoWhiskerRight e I[pr])
  · refine NatTrans.ext (funext fun n => ?_)
    simpa only [geometricFrobeniusCoefficient, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
      Category.id_comp, Functor.comp_map] using
      (frobeniusCoefficient (𝒪 := R) f₀ pr F j hF).naturality (e.hom.app n)
  · refine NatTrans.ext (funext fun n => ?_)
    let A := Sq[pr, a₀, a, qr, ha]
    let B := Sq[pr, b₀, b, qr, hb]
    have hn := congrArg (fun t => t.app n) hv
    have hB := B.hom.naturality (e.hom.app n)
    have hA := A.inv.naturality (e.hom.app n)
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.comp_map] at hn hA hB
    change I[b].map (I[pr].map (e.hom.app n)) ≫
        (B.hom.app _ ≫ I[qr].map (w.app n) ≫ A.inv.app _) =
      (B.hom.app _ ≫ I[qr].map (v.app n) ≫ A.inv.app _) ≫ I[a].map (I[pr].map (e.hom.app n))
    simp only [Category.assoc, Functor.comp_obj]
    rw [reassoc_of% hB, ← I[qr].map_comp_assoc, hn, I[qr].map_comp, Category.assoc, hA]

/-- Compatible isomorphisms of the models and their geometric fibres preserve
the sum of local Frobenius traces after transporting the closed coefficients. -/
theorem fixedPointSum_geometricModel_baseChange
    {k k' Ω Ω' : Type u} [Field k] [Field k'] [Finite k] [Finite k'] [Field Ω] [Field Ω']
    (K : Type u) [Field K] [Algebra R K]
    {F : X ⟶ X} {F' : X' ⟶ X'} {s : X ⟶ Spec (.of Ω)} {s' : X' ⟶ Spec (.of Ω')}
    (f₀ : X₀ ⟶ Spec (.of k)) (f₀' : X₀' ⟶ Spec (.of k'))
    (hchar : ringChar k = ringChar k') (hcard : Nat.card k = Nat.card k')
    (eX : X' ≅ X) (eC : C' ≅ C) (eΩ : Spec (.of Ω') ≅ Spec (.of Ω))
    (hp : eX.hom ≫ pr = pr' ≫ p₀) (hq : eC.hom ≫ qr = qr' ≫ q₀)
    (ha₀ : a₀' ≫ p₀ = q₀ ≫ a₀) (hb₀ : b₀' ≫ p₀ = q₀ ≫ b₀)
    (ha₁ : a ≫ pr = qr ≫ a₀) (hb₁ : b ≫ pr = qr ≫ b₀)
    (ha₂ : a' ≫ pr' = qr' ≫ a₀') (hb₂ : b' ≫ pr' = qr' ≫ b₀')
    (ha : a' ≫ eX.hom = eC.hom ≫ a) (hb : b' ≫ eX.hom = eC.hom ≫ b)
    (hf : F' ≫ eX.hom = eX.hom ≫ F) (hs : s' ≫ eΩ.hom = eX.hom ≫ s) (j : ℕ)
    (hF : F ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ j))
    (hF' : F' ≫ pr' = pr' ≫ End.asHom (End.of f₀'.modelFrobenius ^ j))
    (v : L ⋙ I[b₀] ⟶ L ⋙ I[a₀]) :
    fixedPointSum K s'
        (geometricFrobeniusCoefficient f₀' j hF' (L ⋙ I[p₀]))
        (correspondenceCoefficient ha₂ hb₂ (correspondenceCoefficient ha₀ hb₀ v)) =
      fixedPointSum K s (geometricFrobeniusCoefficient f₀ j hF L)
        (correspondenceCoefficient ha₁ hb₁ v) := by
  let φ := geometricFrobeniusCoefficient f₀ j hF L
  let v' := correspondenceCoefficient ha₁ hb₁ v
  refine (fixedPointSum_eq_of_iso K s' (projectionCoefficientSquareIso L hp)
    (frobeniusCoefficientPullback hf φ) _ (correspondenceCoefficient ha hb v') _ ?_ ?_).symm.trans ?_
  · exact frobeniusCoefficient_baseChange f₀ f₀' hchar hcard j hp hf hF hF' L
  · exact correspondenceCoefficient_baseChange_projection hp hq ha₀ hb₀ ha₁ hb₁ ha₂ hb₂ ha hb v
  · exact fixedPointSum_eq_baseChange K eX eC eΩ ha hb hf hs φ v'

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
