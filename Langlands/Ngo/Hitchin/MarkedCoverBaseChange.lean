import Langlands.Ngo.Hitchin.MarkedCoverFunctions
import Langlands.AlgebraicGeometry.FiniteFreeQuasiProjectiveQuotientProof

/-! # Base change for detection of functions on a marked cover -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules Langlands.AlgebraicGeometry.Modules.DerivedSections
open scoped TensorProduct

namespace Langlands.Ngo.Hitchin.MarkedCover

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {Y Z Y' Z' : Scheme.{u}}

private lemma scalar {S : CommRingCat.{u}} (p : Y ⟶ Spec S) (i : Z ⟶ Y) (s : S) :
    i.appTop ((structureRingHom p).hom s) = (structureRingHom (i ≫ p)).hom s := by
  have h : structureRingHom p ≫ i.appTop = structureRingHom (i ≫ p) := by
    simp [structureRingHom]
  exact congrArg (fun a : S ⟶ Γ(Z, ⊤) => a.hom s) h

variable (p : Y ⟶ Spec (CommRingCat.of k)) (i : Z ⟶ Y) [IsProper p] [IsProper (i ≫ p)]
    (hi : Function.Injective i.appTop) {g : Y' ⟶ Y} {v : Z' ⟶ Z} {j : Z' ⟶ Y'}

include hi in
/-- Restriction along a morphism of proper schemes over a field remains injective
on functions after an arbitrary affine base change if it is so over the field. -/
theorem affine_injective {S : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ S} {p' : Y' ⟶ Spec S}
    (h : IsPullback g p' p (Spec.map φ)) (e : IsPullback v j i g) :
    Function.Injective j.appTop := by
  let := φ.hom.toAlgebra
  let := GlobalFunctionsAlgebra.algebra p
  let := GlobalFunctionsAlgebra.algebra (i ≫ p)
  let := GlobalFunctionsAlgebra.algebra p'
  let := GlobalFunctionsAlgebra.algebra (j ≫ p')
  let l : Γ(Y, ⊤) →ₐ[k] Γ(Z, ⊤) :=
    { toRingHom := i.appTop.hom
      commutes' := scalar p i }
  let a := FieldGlobalFunctions.baseChangeAlgebraEquiv p φ p' g h
  let b := FieldGlobalFunctions.baseChangeAlgebraEquiv (i ≫ p) φ (j ≫ p') v (e.paste_vert h)
  have comm (x : S ⊗[k] Γ(Y, ⊤)) : j.appTop (a x) = b (l.toLinearMap.lTensor S x) := by
    induction x using TensorProduct.inductionOn with
    | add _ _ hx hy => simp only [map_add, hx, hy]
    | tmul s y =>
      change j.appTop (a (s ⊗ₜ[k] y)) = b (s ⊗ₜ[k] i.appTop y)
      dsimp only [a, b]
      rw [FieldGlobalFunctions.baseChangeAlgebraEquiv_tmul,
        FieldGlobalFunctions.baseChangeAlgebraEquiv_tmul, map_mul, scalar]
      congr 1
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ← e.w,
        Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  intro x y hxy
  obtain ⟨x, rfl⟩ := a.surjective x
  obtain ⟨y, rfl⟩ := a.surjective y
  rw [comm, comm] at hxy
  exact congrArg a (Module.Flat.lTensor_preserves_injective_linearMap l.toLinearMap hi
    (b.injective hxy))

include hi in
/-- Descent of detection to arbitrary test schemes over the field. -/
theorem baseChange_injective {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of k)}
    {p' : Y' ⟶ T} (h : IsPullback g p' p t) (e : IsPullback v j i g) :
    Function.Injective j.appTop := by
  intro a b hab
  apply Langlands.AlgebraicGeometry.appTop_ext_of_openCover (T.affineCover.pullback₁ p')
  intro r
  let w := T.affineCover.f r
  let f := pullback.fst p' w
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (w ≫ t)
  have hc : IsPullback (f ≫ g) (pullback.snd p' w) p (Spec.map φ) := by
    rw [hφ]
    exact (IsPullback.of_hasPullback p' w).paste_horiz h
  let d := pullback.snd j f
  have hd : IsPullback (pullback.fst j f ≫ v) d i (f ≫ g) :=
    (IsPullback.of_hasPullback j f).paste_horiz e
  change f.appTop a = f.appTop b
  apply affine_injective p i hi hc hd
  change (pullback.snd j f).appTop _ = (pullback.snd j f).appTop _
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
    ← pullback.condition, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, hab]

variable {X X' T : Scheme.{u}} (x : X ⟶ Spec (CommRingCat.of k)) (q : Y ⟶ X) (z : Z ⟶ X)
  [IsProper x] [ConnectedSpace X] [IsProper q] [Flat q] [IsReduced Y] [IsProper z] [Nonempty Z]
  {t : T ⟶ Spec (CommRingCat.of k)} {x' : X' ⟶ T} {f : X' ⟶ X} {q' : Y' ⟶ X'} {z' : Z' ⟶ X'}

/-- Restriction to the marked fibre on the test scheme, with no reducedness
or finiteness condition on the test scheme. -/
def testEmbedding (hx : IsPullback f x' x t) (hq : IsPullback g q' q f)
    (hz : IsPullback v z' z f) : Γ(Y', ⊤) ↪ Γ(pullback q' z', ⊤) := by
  let w := pullback.map q' z' q z g v f hq.w.symm hz.w.symm
  have hw : IsPullback w (pullback.fst q' z') (pullback.fst q z) g := by
    refine IsPullback.of_right ?_ (show w ≫ pullback.fst q z = pullback.fst q' z' ≫ g
      by simp [w]) (IsPullback.of_hasPullback q z).flip
    rw [show w ≫ pullback.snd q z = pullback.snd q' z' ≫ v by simp [w], hq.w]
    exact (IsPullback.of_hasPullback q' z').flip.paste_horiz hz
  exact ⟨(pullback.fst q' z').appTop,
    baseChange_injective (q ≫ x) (pullback.fst q z) (injective x q z) (hq.paste_vert hx) hw⟩

end Langlands.Ngo.Hitchin.MarkedCover
