import Langlands.Ngo.Hitchin.ReductionLifting.Parameters
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-! # Solving equations on affine schemes over a common base -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin.ReductionLifting.Param

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (D : Param.{u}) {S : Scheme.{u}} {U V W B U' V' X Y : Over S}
  [IsAffine U.left] [IsAffine V.left] [IsAffine U'.left] [IsAffine V'.left]
  {a : U ⟶ W} {b : V ⟶ W} {d : B ⟶ W} {a' : U' ⟶ B} {b' : V' ⟶ B}
  {p : U' ⟶ U} {q : V' ⟶ V} (w : W.left ⟶ Spec D.C)
  {F G : (U ⟶ X) → (V ⟶ Y)} {F' G' : (U' ⟶ X) → (V' ⟶ Y)}

omit [IsAffine U.left] [IsAffine U'.left] in
private lemma param_eq (hp : IsPullback p a' a d) :
    p.left ≫ a.left ≫ w = a'.left ≫ d.left ≫ w := by
  rw [← Category.assoc, ← Category.assoc, ← Over.comp_left, ← Over.comp_left, hp.w]

private lemma onTest_comm (p : U' ⟶ U) (q : V' ⟶ V)
    (hf : ∀ x, F' (p ≫ x) = q ≫ F x) (x : (D.test U (a.left ≫ w)).obj ⟶ X) :
    D.onTest (d.left ≫ w) a' b' F' (D.map (a.left ≫ w) (a'.left ≫ d.left ≫ w) p ≫ x) =
      D.map (b.left ≫ w) (b'.left ≫ d.left ≫ w) q ≫ D.onTest w a b F x := by
  simp only [onTest, map, Category.assoc, Iso.inv_hom_id_assoc, hf]

private lemma solve_onTest (e : U ⟶ X) (x' : U' ⟶ X) (p : U' ⟶ U)
    (he : D.Agree (b.left ≫ w) (F e) (G e))
    (hx' : D.Agree (a'.left ≫ d.left ≫ w) x' (p ≫ e)) (hs : F' x' = G' x')
    (H : ∀ e₁ : (D.test U (a.left ≫ w)).obj ⟶ X,
      (D.test V (b.left ≫ w)).Same (D.onTest w a b F e₁) (D.onTest w a b G e₁) →
      ∀ x₁ : (D.test U' (a'.left ≫ d.left ≫ w)).obj ⟶ X,
      (D.test U' (a'.left ≫ d.left ≫ w)).Same x₁ (D.map (a.left ≫ w) (a'.left ≫ d.left ≫ w) p ≫ e₁) →
      D.onTest (d.left ≫ w) a' b' F' x₁ = D.onTest (d.left ≫ w) a' b' G' x₁ →
      ∃ x, (D.test U (a.left ≫ w)).Same x e₁ ∧ D.onTest w a b F x = D.onTest w a b G x) :
    ∃ x, D.Agree (a.left ≫ w) x e ∧ F x = G x := by
  have he₁ := (D.agree_iff_same _ _ _ _).mp he
  have hx₁ := (D.agree_iff_same _ _ _ _).mp hx'
  obtain ⟨x, hx, hxg⟩ := H ((D.iso U (a.left ≫ w)).hom ≫ e)
    (by simpa only [onTest, Iso.inv_hom_id_assoc] using he₁)
    ((D.iso U' (a'.left ≫ d.left ≫ w)).hom ≫ x')
    (by simpa only [map, Category.assoc, Iso.inv_hom_id_assoc] using hx₁)
    (by simp only [onTest, Iso.inv_hom_id_assoc, hs])
  refine ⟨(D.iso U (a.left ≫ w)).inv ≫ x, (D.agree_iff_same _ _ _ _).mpr ?_, ?_⟩
  · rwa [Iso.hom_inv_id_assoc]
  · exact (cancel_epi (D.iso V (b.left ≫ w)).hom).mp hxg

variable [IsAffine W.left] [IsAffine B.left] [Flat d.left] [Surjective d.left]
  [Smooth X.hom] [Smooth Y.hom]

/-- Descent of existence for equations preserving affine combinations on two
schemes over an affine base. The primed schemes are pullbacks along `d`. -/
theorem solve (hp : IsPullback p a' a d) (hq : IsPullback q b' b d)
    (hF : D.Preserves w a b F) (hG : D.Preserves w a b G)
    (hF' : D.Preserves (d.left ≫ w) a' b' F') (hG' : D.Preserves (d.left ≫ w) a' b' G')
    (hf : ∀ x, F' (p ≫ x) = q ≫ F x) (hg : ∀ x, G' (p ≫ x) = q ≫ G x)
    (e : U ⟶ X) (he : D.Agree (b.left ≫ w) (F e) (G e)) (x' : U' ⟶ X)
    (hx' : D.Agree (a'.left ≫ d.left ≫ w) x' (p ≫ e)) (hs : F' x' = G' x') :
    ∃ x, D.Agree (a.left ≫ w) x e ∧ F x = G x := by
  have hp' : IsPullback p.left a'.left a.left d.left := hp.map (Over.forget S)
  have hq' : IsPullback q.left b'.left b.left d.left := hq.map (Over.forget S)
  let : Algebra Γ(W.left, ⊤) Γ(B.left, ⊤) := d.left.appTop.hom.toAlgebra
  let : Algebra Γ(W.left, ⊤) Γ(U.left, ⊤) := a.left.appTop.hom.toAlgebra
  let : Algebra Γ(W.left, ⊤) Γ(V.left, ⊤) := b.left.appTop.hom.toAlgebra
  let : Algebra Γ(B.left, ⊤) Γ(U'.left, ⊤) := a'.left.appTop.hom.toAlgebra
  let : Algebra Γ(B.left, ⊤) Γ(V'.left, ⊤) := b'.left.appTop.hom.toAlgebra
  let : Algebra Γ(U.left, ⊤) Γ(U'.left, ⊤) := p.left.appTop.hom.toAlgebra
  let : Algebra Γ(V.left, ⊤) Γ(V'.left, ⊤) := q.left.appTop.hom.toAlgebra
  let : Algebra Γ(W.left, ⊤) Γ(U'.left, ⊤) := (a'.left.appTop.hom.comp d.left.appTop.hom).toAlgebra
  let : Algebra Γ(W.left, ⊤) Γ(V'.left, ⊤) := (b'.left.appTop.hom.comp d.left.appTop.hom).toAlgebra
  have hpu := isPushout_appTop_of_isPullback hp'.flip
  have hpv := isPushout_appTop_of_isPullback hq'.flip
  have : IsScalarTower Γ(W.left, ⊤) Γ(B.left, ⊤) Γ(U'.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(W.left, ⊤) Γ(B.left, ⊤) Γ(V'.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower Γ(W.left, ⊤) Γ(U.left, ⊤) Γ(U'.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => congr(($(hpu.w)).hom c)
  have : IsScalarTower Γ(W.left, ⊤) Γ(V.left, ⊤) Γ(V'.left, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun c => congr(($(hpv.w)).hom c)
  have : Algebra.IsPushout Γ(W.left, ⊤) Γ(B.left, ⊤) Γ(U.left, ⊤) Γ(U'.left, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpu
  have : Algebra.IsPushout Γ(W.left, ⊤) Γ(B.left, ⊤) Γ(V.left, ⊤) Γ(V'.left, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpv
  have : Module.FaithfullyFlat Γ(W.left, ⊤) Γ(B.left, ⊤) :=
    (Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine d.left).mp ⟨inferInstance, inferInstance⟩
  have : Flat p.left := MorphismProperty.of_isPullback hp'.flip inferInstance
  have : Flat q.left := MorphismProperty.of_isPullback hq'.flip inferInstance
  have : Module.Flat Γ(U.left, ⊤) Γ(U'.left, ⊤) := p.left.flat_appTop
  have : Module.Flat Γ(V.left, ⊤) Γ(V'.left, ⊤) := q.left.flat_appTop
  refine D.solve_onTest (b' := b') w e x' p he hx' hs ?_
  exact Test.solve (U := D.test U (a.left ≫ w)) (V := D.test V (b.left ≫ w))
    (U' := D.test U' (a'.left ≫ d.left ≫ w)) (V' := D.test V' (b'.left ≫ d.left ≫ w))
    (R := Γ(W.left, ⊤)) (B := Γ(B.left, ⊤))
    (D.change _ _ p (D.param_eq w hp)) (D.change _ _ q (D.param_eq w hq))
    (D.preserves_test w a b hF) (D.preserves_test w a b hG)
    (D.preserves_test _ a' b' hF') (D.preserves_test _ a' b' hG')
    (D.onTest_comm w p q hf) (D.onTest_comm w p q hg)

end Langlands.Ngo.Hitchin.ReductionLifting.Param
