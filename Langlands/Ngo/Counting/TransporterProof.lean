import Langlands.Ngo.Counting.Transporter
import Langlands.Ngo.Counting.CoarseTwistsProof

/-! # Twisted mass for a weak action via the class projection -/

open CategoryTheory CategoryTheory.Endofunctor Langlands.GroupoidCardinality
open scoped CategoryTheory.Bicategory

namespace Langlands.Ngo.Counting

universe u v r t w

namespace WeakAction

variable {P : Type u} [Group P] (A : WeakAction.{u,r,t} P) [IsGroupoid A.Fiber]

private theorem rightInverse {x y : A.Transporter} (f : x ⟶ y) :
    ∃ g : y ⟶ x, f ≫ g = 𝟙 x := by
  let p : y.base ⟶ x.base := inv f.base
  have hp : f.base ≫ p = 𝟙 x.base := IsIso.hom_inv_id _
  have h : (A.map (𝟙 x.base).toLoc).toFunctor.obj x.fiber =
      (A.map (f.base ≫ p).toLoc).toFunctor.obj x.fiber := by rw [hp]
  -- The initial part of the composite, transported to have the same source as the unit.
  let a := eqToHom h ≫ (A.mapComp f.base.toLoc p.toLoc).hom.toNatTrans.app x.fiber ≫
    (A.map p.toLoc).toFunctor.map f.fiber
  let : IsGroupoid (A.obj ⟨x.base⟩) := ‹IsGroupoid A.Fiber›
  let b := (A.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber
  refine ⟨⟨p, inv a ≫ b⟩, Pseudofunctor.Grothendieck.Hom.ext _ _ hp ?_⟩
  have ha := IsIso.hom_inv_id_assoc a b
  unfold a at ha
  erw [Category.assoc, Category.assoc] at ha
  exact ha

/-- Every arrow of the transporter of a groupoid is invertible. -/
theorem isGroupoidTransporter : IsGroupoid A.Transporter := by
  constructor
  intro x y f
  obtain ⟨g, hg⟩ := A.rightInverse f
  obtain ⟨k, hk⟩ := A.rightInverse g
  have hfk : f = k := by rw [← Category.comp_id f, ← hk, ← Category.assoc, hg, Category.id_comp]
  exact ⟨⟨g, hg, hfk.symm ▸ hk⟩⟩

variable {M : Type v} [MulAction P M] (c : A.Fiber → M)
  (hc : ∀ x y, c x = c y ↔ Nonempty (x ≅ y))
  (ht : ∀ p x, c ((A.translate p).obj x) = p • c x)

/-- Send a transporter to the arrow with the same label between classes. -/
private def projection : A.Transporter ⥤ ActionCategory P M where
  obj x := ActionCategory.objEquiv P M (c x.fiber)
  map {x y} f := ⟨f.base, by
    change (f.base : P) • c x.fiber = c y.fiber
    rw [← ht]
    apply (hc _ _).mpr
    exact ⟨asIso (show (A.translate f.base).obj x.fiber ⟶ (y.fiber : A.Fiber) from f.fiber)⟩⟩
  map_id _ := Functor.Elements.hom_ext rfl
  map_comp _ _ := Functor.Elements.hom_ext rfl

private theorem projection_full : (A.projection c hc ht).Full := by
  constructor
  intro x y f
  have h : (f.hom : P) • c x.fiber = c y.fiber := f.map_val
  obtain ⟨i⟩ := (hc ((A.translate f.hom).obj x.fiber) y.fiber).mp ((ht _ _).trans h)
  exact ⟨⟨f.hom, i.hom⟩, Functor.Elements.hom_ext rfl⟩

private theorem projection_essSurj (hs : Function.Surjective c) :
    (A.projection c hc ht).EssSurj := by
  constructor
  intro m
  obtain ⟨x, hx⟩ := hs m.back
  refine ⟨⟨SingleObj.star P, x⟩, ⟨eqToIso ?_⟩⟩
  apply (ActionCategory.objEquiv P M).symm.injective
  exact hx

private theorem finiteKernel [IsGroupoid A.Transporter]
    (hf : ∀ x : A.Fiber, Finite (x ⟶ x)) (x : A.Transporter) :
    Finite (InertiaKernel (A.projection c hc ht) x) := by
  let b := (A.mapId ⟨x.base⟩).hom.toNatTrans.app x.fiber
  let : IsGroupoid (A.obj ⟨x.base⟩) := ‹IsGroupoid A.Fiber›
  let : Finite (x.fiber ⟶ x.fiber) := hf x.fiber
  -- Compose the unit comparison with an automorphism in the fibre.
  let lift (k : x.fiber ⟶ x.fiber) : InertiaKernel (A.projection c hc ht) x :=
    ⟨⟨𝟙 x.base, b ≫ k⟩, Functor.Elements.hom_ext rfl⟩
  apply Finite.of_surjective lift
  rintro ⟨⟨p, f⟩, h⟩
  have hp : p = 𝟙 x.base := congrArg (fun g => g.hom) h
  subst p
  refine ⟨inv b ≫ f, Subtype.ext ?_⟩
  exact congrArg (fun u => Pseudofunctor.Grothendieck.Hom.mk (X := x) (Y := x) (𝟙 x.base) u)
    (IsIso.hom_inv_id_assoc b f)

variable (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
  (F : A.Equivariant σ) (hF : ∀ x, c ((A.onFiber σ F).obj x) = τ (c x))

/-- The two images of each object agree on classes, so the comparison uses label one. -/
private noncomputable def comparison :
    A.projection c hc ht ⋙ actionFrobenius σ τ he ≅ A.frobenius σ F ⋙ A.projection c hc ht :=
  NatIso.ofComponents (fun x => asIso ⟨(1 : P), by
    change (1 : P) • τ (c x.fiber) = c ((A.onFiber σ F).obj x.fiber)
    rw [one_smul, hF]⟩) (fun f => by
      apply Functor.Elements.hom_ext
      change 1 * σ f.base = σ f.base * 1
      rw [one_mul, mul_one])

end WeakAction

/-- Passing to classes preserves the twisted mass of a weak action. -/
theorem transporterMass : TransporterMassStatement.{u, v, r, t, w} := by
  intro P _ M _ σ τ he A _ F c hs hc ht hF hf
  have hg := A.isGroupoidTransporter
  refine ⟨hg, ?_⟩
  intro h
  have full := A.projection_full c hc ht
  have ess := A.projection_essSurj c hc ht hs
  let e := A.comparison c hc ht σ τ he F hF
  obtain ⟨h', mass⟩ := (coarseTwists.{u, v, t, max u r, w} P M σ τ he).2
    A.Transporter (A.projection c hc ht)
    (A.finiteKernel c hc ht hf) (A.frobenius σ F) e h
  refine ⟨h', ?_⟩
  intro K _ _ χ hχ
  rw [← mass K (twistWeight σ τ he χ hχ)]
  apply congrArg (weightedCard h')
  unfold WeakAction.weight Weight.pullback
  congr 1
  funext x
  -- The comparison component contributes the right factor 1 to the structure label.
  change (χ x.obj.str.base : K) = (χ (x.obj.str.base * 1) : K)
  rw [mul_one]

end Langlands.Ngo.Counting
