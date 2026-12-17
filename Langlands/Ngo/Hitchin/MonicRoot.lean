import Langlands.GroupScheme.Multiplicative
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-! # The scheme of roots of a monic polynomial -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Polynomial
open Langlands.GroupScheme.Gm

namespace Langlands.Ngo.Hitchin.Spectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {X Y T : Scheme.{u}}

/-- A relative scheme whose points are the roots of a polynomial of global functions. -/
structure RootPresentation (p : X ⟶ Y) (P : Polynomial Γ(Y, ⊤)) (t : Γ(X, ⊤)) : Prop where
  equation : P.eval₂ p.appTop.hom t = 0
  hom_ext : ∀ {T : Scheme.{u}} (x y : T ⟶ X), x ≫ p = y ≫ p → x.appTop t = y.appTop t → x = y
  lift : ∀ {T : Scheme.{u}} (g : T ⟶ Y) (u : Γ(T, ⊤)), P.eval₂ g.appTop.hom u = 0 →
    ∃ x : T ⟶ X, x ≫ p = g ∧ x.appTop t = u

namespace RootPresentation

variable {p : X ⟶ Y} {P : Polynomial Γ(Y, ⊤)} {t : Γ(X, ⊤)}

private theorem spec_comp {R S : CommRingCat.{u}} (φ : R ⟶ S) (f : T ⟶ Spec S) :
    specHomEquiv T R (f ≫ Spec.map φ) = φ ≫ specHomEquiv T S f := by
  apply (specHomEquiv T R).symm.injective
  rw [Equiv.symm_apply_apply]
  change f ≫ Spec.map φ = T.toSpecΓ ≫ Spec.map (φ ≫ specHomEquiv T S f)
  rw [Spec.map_comp, ← Category.assoc]
  exact congrArg (· ≫ Spec.map φ) ((specHomEquiv T S).symm_apply_apply f).symm

private theorem spec_toSpec (g : T ⟶ Y) :
    specHomEquiv T (.of Γ(Y, ⊤)) (g ≫ Y.toSpecΓ) = g.appTop := by
  rw [Scheme.toSpecΓ_naturality]
  exact (specHomEquiv T Γ(Y, ⊤)).apply_symm_apply g.appTop

/-- The comparison with the affine root scheme of the global polynomial. -/
def toAffine (h : RootPresentation p P t) : X ⟶ Spec (.of (AdjoinRoot P)) :=
  (specHomEquiv X _).symm (CommRingCat.ofHom (AdjoinRoot.lift p.appTop.hom t h.equation))

private theorem value (h : RootPresentation p P t) (x : T ⟶ X) :
    (specHomEquiv T _ (x ≫ h.toAffine)).hom (AdjoinRoot.root P) = x.appTop t := by
  rw [specHomEquiv_comp, toAffine, Equiv.apply_symm_apply]
  exact congrArg (fun a => x.appTop a) (AdjoinRoot.lift_root h.equation)

private theorem comm (h : RootPresentation p P t) :
    h.toAffine ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of P)) = p ≫ Y.toSpecΓ := by
  apply (specHomEquiv X _).injective
  rw [spec_comp, spec_toSpec, toAffine, Equiv.apply_symm_apply]
  exact CommRingCat.hom_ext (AdjoinRoot.lift_comp_of h.equation)

private theorem extends_base (f : T ⟶ Spec (.of (AdjoinRoot P))) (g : T ⟶ Y)
    (w : f ≫ Spec.map (CommRingCat.ofHom (AdjoinRoot.of P)) = g ≫ Y.toSpecΓ) :
    (specHomEquiv T _ f).hom.comp (AdjoinRoot.of P) = g.appTop.hom := by
  have e := congrArg (specHomEquiv T _) w
  rw [spec_comp, spec_toSpec] at e
  exact congrArg CommRingCat.Hom.hom e

/-- The relative root scheme is the base change of the spectrum of the monogenic algebra. -/
theorem isPullback (h : RootPresentation p P t) :
    IsPullback h.toAffine p (Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))) Y.toSpecΓ := by
  refine IsPullback.mk' h.comm ?_ ?_
  · intro T x y h₁ h₂
    apply h.hom_ext x y h₂
    rw [← h.value x, ← h.value y, h₁]
  · intro T f g w
    let φ := (specHomEquiv T _ f).hom
    have e : φ.comp (AdjoinRoot.of P) = g.appTop.hom := extends_base f g w
    have heval : P.eval₂ g.appTop.hom (φ (AdjoinRoot.root P)) = 0 := by
      rw [← e, ← hom_eval₂, AdjoinRoot.eval₂_root, map_zero]
    obtain ⟨x, hx, hu⟩ := h.lift g _ heval
    refine ⟨x, ?_, hx⟩
    apply (specHomEquiv T _).injective
    apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · exact (extends_base (x ≫ h.toAffine) g (by
        rw [Category.assoc, h.comm, ← Category.assoc, hx])).trans e.symm
    · exact (h.value x).trans hu

private theorem affine_finite_flat (hP : P.Monic) :
    IsFinite (Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))) ∧
      Flat (Spec.map (CommRingCat.ofHom (AdjoinRoot.of P))) := by
  let := hP.finite_adjoinRoot
  let := hP.free_adjoinRoot
  constructor
  · rw [IsFinite.SpecMap_iff]
    change (algebraMap Γ(Y, ⊤) (AdjoinRoot P)).Finite
    rw [RingHom.finite_algebraMap]
    infer_instance
  · rw [Flat.SpecMap_iff]
    change (algebraMap Γ(Y, ⊤) (AdjoinRoot P)).Flat
    rw [RingHom.flat_algebraMap_iff]
    infer_instance

theorem finite (h : RootPresentation p P t) (hP : P.Monic) : IsFinite p :=
  MorphismProperty.of_isPullback h.isPullback (affine_finite_flat hP).1

theorem flat (h : RootPresentation p P t) (hP : P.Monic) : Flat p :=
  MorphismProperty.of_isPullback h.isPullback (affine_finite_flat hP).2

theorem finrank (h : RootPresentation p P t) (hP : P.Monic) (y : Y) :
    p.finrank y = P.natDegree := by
  obtain ⟨hf, hg⟩ := affine_finite_flat hP
  rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ h.isPullback]
  let q : PrimeSpectrum Γ(Y, ⊤) := Y.toSpecΓ y
  let := q.nontrivial
  let := hP.finite_adjoinRoot
  let := hP.free_adjoinRoot
  refine (Scheme.Hom.finrank_SpecMap_algebraMap Γ(Y, ⊤) (AdjoinRoot P) q).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free]
  exact (AdjoinRoot.powerBasis' hP).finrank

end RootPresentation
end Langlands.Ngo.Hitchin.Spectral
