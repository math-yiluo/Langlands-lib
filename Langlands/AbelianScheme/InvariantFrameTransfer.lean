import Langlands.AbelianScheme.TranslationFrameInvariance
import Langlands.AbelianScheme.InvariantRelativeDifferentials

/-! # Translation-invariant frames carried along an isomorphism of schemes over the base -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Scheme

open Langlands.Scheme.Modules

variable {S : AlgebraicGeometry.Scheme.{u}} (G : Over S) {Y : Over S} (e : G ≅ Y)

/-- The square of the inverse of an isomorphism over `S`, over the identity of `S`. -/
lemma iso_inv_left_w : e.inv.left ≫ G.hom = Y.hom ≫ 𝟙 S := by
  rw [Category.comp_id]
  exact Over.w e.inv

/-- The square of the inverse of an isomorphism over `S` is a pullback square. -/
lemma isPullback_iso_inv_left : IsPullback e.inv.left Y.hom G.hom (𝟙 S) :=
  IsPullback.of_horiz_isIso ⟨iso_inv_left_w G e⟩

variable {κ : Type u} [Fintype κ]

/-- A global frame of `Ω_{G/S}` carried to a global frame of `Ω_{Y/S}` along an isomorphism
`e : G ≅ Y` of schemes over `S`. -/
def isoFrame (E : SheafOfModules.free (R := G.left.ringCatSheaf) κ ≅ relativeDifferentials G.hom) :
    SheafOfModules.free (R := Y.left.ringCatSheaf) κ ≅ relativeDifferentials Y.hom :=
  pullbackSquareFrame (isPullback_iso_inv_left G e) E

variable [MonObj G] [Smooth G.hom] [IsProper G.hom] [GeometricallyConnected G.hom]

/-- Translations of `G`, carried to `Y` along `e`, fix the frame `isoFrame G e E`: transporting
its members along `ξ ↦ e(s(fX ξ) · e⁻¹(y ξ))` is transporting them along `y`. -/
theorem formTransport_isoFrame_mul
    (E : SheafOfModules.free (R := G.left.ringCatSheaf) κ ≅ relativeDifferentials G.hom)
    {X T : AlgebraicGeometry.Scheme.{u}} (fX : X ⟶ T) (tS : T ⟶ S) (s : T ⟶ G.left)
    (hs : s ≫ G.hom = tS) (y : X ⟶ Y.left) (hy : y ≫ Y.hom = fX ≫ tS)
    (hl : (fX ≫ s) ≫ G.hom = (y ≫ e.inv.left) ≫ G.hom)
    (w : (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G ≫ e.hom.left) ≫
      Y.hom = fX ≫ tS)
    {V : X.Opens}
    (h : V ≤ (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G ≫
      e.hom.left) ⁻¹ᵁ ⊤)
    (h' : V ≤ y ⁻¹ᵁ ⊤) (k : κ) :
    formTransport (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G ≫
        e.hom.left) tS w h (globalSectionBasis (isoFrame G e E) ⊤ k) =
      formTransport y tS hy h' (globalSectionBasis (isoFrame G e E) ⊤ k) := by
  have hT : (⊤ : Y.left.Opens) ≤ e.inv.left ⁻¹ᵁ ⊤ := fun _ _ => trivial
  rw [isoFrame, globalSectionBasis_pullbackSquareFrame _ E hT k,
    ← formTransport_comp _ e.inv.left tS (𝟙 S) w (isPullback_iso_inv_left G e).w hT h
      (fun _ _ => trivial),
    ← formTransport_comp y e.inv.left tS (𝟙 S) hy (isPullback_iso_inv_left G e).w hT h'
      (fun _ _ => trivial)]
  have hg : (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G ≫ e.hom.left) ≫
      e.inv.left = Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, e.hom_inv_id, Over.id_left,
      Category.comp_id]
  have w'' : (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul G) ≫ G.hom =
      fX ≫ tS := by
    rw [← hg, Category.assoc, Over.w e.inv]
    exact w
  have hx' : (y ≫ e.inv.left) ≫ G.hom = fX ≫ tS := by
    rw [Category.assoc, Over.w e.inv]
    exact hy
  rw [formTransport_congr (W := ⊤) hg (Category.comp_id tS) _ w'' _ (fun _ _ => trivial),
    formTransport_congr (W := ⊤) rfl (Category.comp_id tS) _ hx' _ (fun _ _ => trivial)]
  exact formTransport_globalSectionBasis_mul G E fX tS s hs (y ≫ e.inv.left) hx' hl w''
    (fun _ _ => trivial) (fun _ _ => trivial) k

/-- The statement `formTransport_isoFrame_mul` for morphisms of `Over S`: for `f : P ⟶ T`,
a family of points `a : T ⟶ G` and `ξ : P ⟶ Y`, transporting the members of
`isoFrame G e E` along `(lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[G] ≫ e.hom).left` over `T.hom` is
transporting them along `ξ.left`. -/
theorem formTransport_isoFrame_lift_mul
    (E : SheafOfModules.free (R := G.left.ringCatSheaf) κ ≅ relativeDifferentials G.hom)
    {T P : Over S} (f : P ⟶ T) (a : T ⟶ G) (ξ : P ⟶ Y)
    (w : (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[G] ≫ e.hom).left ≫ Y.hom = f.left ≫ T.hom)
    (w' : ξ.left ≫ Y.hom = f.left ≫ T.hom) {V : P.left.Opens}
    (h : V ≤ (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[G] ≫ e.hom).left ⁻¹ᵁ ⊤)
    (h' : V ≤ ξ.left ⁻¹ᵁ ⊤) (k : κ) :
    formTransport (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[G] ≫ e.hom).left T.hom w h
        (globalSectionBasis (isoFrame G e E) ⊤ k) =
      formTransport ξ.left T.hom w' h' (globalSectionBasis (isoFrame G e E) ⊤ k) :=
  formTransport_isoFrame_mul G e E f.left T.hom a.left (Over.w a) ξ.left w'
    ((Over.w (f ≫ a)).trans (Over.w (ξ ≫ e.inv)).symm) w h h' k

end Langlands.Scheme

namespace Langlands.AbelianScheme

open Langlands.Scheme Langlands.Scheme.Modules

/-- For an abelian variety `B` over a field `K` and an isomorphism `e : B.X ≅ Y` of schemes
over `K`, the relative differentials of `Y` have a finite global frame which is fixed by the
translations of `B` carried to `Y` along `e`, stated both for morphisms of schemes and for
morphisms of `Over (Spec K)`. -/
theorem exists_translationInvariantFrame_of_iso {K : Type u} [Field K]
    (B : AbelianScheme (Spec (CommRingCat.of K))) {Y : Over (Spec (CommRingCat.of K))}
    (e : B.X ≅ Y) :
    ∃ (κ : Type u) (_ : Fintype κ)
      (E' : SheafOfModules.free (R := Y.left.ringCatSheaf) κ ≅ relativeDifferentials Y.hom),
      (∀ {X T : AlgebraicGeometry.Scheme.{u}} (fX : X ⟶ T) (tS : T ⟶ Spec (CommRingCat.of K))
        (s : T ⟶ B.X.left) (_hs : s ≫ B.X.hom = tS) (y : X ⟶ Y.left)
        (hy : y ≫ Y.hom = fX ≫ tS) (hl : (fX ≫ s) ≫ B.X.hom = (y ≫ e.inv.left) ≫ B.X.hom)
        (w : (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul B.X ≫
          e.hom.left) ≫ Y.hom = fX ≫ tS)
        {V : X.Opens}
        (h : V ≤ (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul B.X ≫
          e.hom.left) ⁻¹ᵁ ⊤)
        (h' : V ≤ y ⁻¹ᵁ ⊤) (k : κ),
        formTransport (Limits.pullback.lift (fX ≫ s) (y ≫ e.inv.left) hl ≫ monoidMul B.X ≫
            e.hom.left) tS w h (globalSectionBasis E' ⊤ k) =
          formTransport y tS hy h' (globalSectionBasis E' ⊤ k)) ∧
      (∀ {T P : Over (Spec (CommRingCat.of K))} (f : P ⟶ T) (a : T ⟶ B.X) (ξ : P ⟶ Y)
        (w : (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[B.X] ≫ e.hom).left ≫ Y.hom = f.left ≫ T.hom)
        (w' : ξ.left ≫ Y.hom = f.left ≫ T.hom) {V : P.left.Opens}
        (h : V ≤ (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[B.X] ≫ e.hom).left ⁻¹ᵁ ⊤)
        (h' : V ≤ ξ.left ⁻¹ᵁ ⊤) (k : κ),
        formTransport (lift (f ≫ a) (ξ ≫ e.inv) ≫ μ[B.X] ≫ e.hom).left T.hom w h
            (globalSectionBasis E' ⊤ k) =
          formTransport ξ.left T.hom w' h' (globalSectionBasis E' ⊤ k)) := by
  obtain ⟨κ, hκ, ⟨E⟩⟩ := exists_finiteFreeRelativeDifferentials B
  let _ : Fintype κ := Fintype.ofFinite κ
  refine ⟨κ, inferInstance, isoFrame B.X e E, ?_, ?_⟩
  · intro X T fX tS s hs y hy hl w V h h' k
    exact formTransport_isoFrame_mul B.X e E fX tS s hs y hy hl w h h' k
  · intro T P f a ξ w w' V h h' k
    exact formTransport_isoFrame_lift_mul B.X e E f a ξ w w' h h' k

end Langlands.AbelianScheme
