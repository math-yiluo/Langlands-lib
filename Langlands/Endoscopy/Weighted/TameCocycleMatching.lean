import Langlands.Endoscopy.Weighted.LabelledChart
import Langlands.Endoscopy.Weighted.ArithmeticTorusClass
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Tame representatives of torus classes with matching leading coefficients -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open LocalDuality Representation TwistedConjugacy
open scoped CategoryTheory.MonObj

universe i x y g r u v

/-- The value of a geometric character at a point of the torus with
coefficients in the separable closure. -/
def geometricValue {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : geometricCharacters T)
    (t : affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))) :
    (SeparableClosure F)ˣ :=
  Lie.characterValue χ
    ((Lie.affineBaseChangeEquiv F (SeparableClosure F) T.toGrp (SeparableClosure F)).symm t)

section Matching

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {k : Type*} [Field k] [Finite k]
  {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
  {π' : UnramifiedQuotient L Γ}

/-- A map on the absolute Galois group taking the value `1` at every
automorphism that fixes the tame field pointwise. -/
def TrivialOffTame (P : LabelField π₀ π) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (z : Gal(SeparableClosure F/F) →
      affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))) : Prop :=
  ∀ g : Gal(SeparableClosure F/F), (∀ a : P.tame.tameField, g a.val = a.val) → z g = 1

/-- At automorphisms of the two separable closures that restrict to
realizations of the same tame operator, the values of corresponding
characters lie in the tame fields and have the same graded term: the same
graded valuation and the same reduction at every depth. -/
def TameReductionMatch (P : LabelField π₀ π) (Q : LabelField π₀ π')
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of L))}
    (eT : D.X ≃ₗ[ℤ] geometricCharacters T) (eU : D.X ≃ₗ[ℤ] geometricCharacters U)
    (z : Gal(SeparableClosure F/F) →
      affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F)))
    (z' : Gal(SeparableClosure L/L) →
      affinePoints U.toGrp (CommAlgCat.of L (SeparableClosure L))) : Prop :=
  ∀ (τ : TameOperator k) (g : Gal(SeparableClosure F/F)) (g' : Gal(SeparableClosure L/L))
    (σ : Gal(P.tame.tameField/F)) (σ' : Gal(Q.tame.tameField/L)),
    τ.Realizes P.tame σ → (∀ a : P.tame.tameField, g a.val = (σ a).val) →
    τ.Realizes Q.tame σ' → (∀ b : Q.tame.tameField, g' b.val = (σ' b).val) →
    ∀ χ : D.X, ∃ (a : P.tame.tameField) (b : Q.tame.tameField),
      a.val = (geometricValue (eT χ) (z g) : SeparableClosure F) ∧
      b.val = (geometricValue (eU χ) (z' g') : SeparableClosure L) ∧
      SameGradedTerm P.grading.graded Q.grading.graded a b

end Matching

/-- Two labelled charts over the same list, one over each local field, and
cup-normalized classes on their tori whose images are the projections of
one common cocharacter have locally constant representatives that are
trivial off the tame fields and whose values at automorphisms realizing a
common tame operator have matching graded valuations and leading
coefficients at corresponding characters. -/
def TameCocycleMatchingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
    {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π₀ : Gal(AlgebraicClosure k/k) →* Γ} {π : UnramifiedQuotient F Γ}
    {π' : UnramifiedQuotient L Γ} {P : LabelField π₀ π} {Q : LabelField π₀ π'}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {l : ToralLabel D (AlgebraicClosure k)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {U : CommGroupScheme (Spec (CommRingCat.of L))}
    (A : LabelledChart P ρ S l T) (B : LabelledChart Q ρ S l U) {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    IsTorus T.toGrp → IsTorus U.toGrp →
    ∀ (y : D.Y)
      (dA : TorusH1 F (SeparableClosure F) T ≃* TorusClasses F (SeparableClosure F) T)
      (dB : TorusH1 L (SeparableClosure L) U ≃* TorusClasses L (SeparableClosure L) U),
      IsTorusClassMap F (SeparableClosure F) T dA →
      IsTorusClassMap L (SeparableClosure L) U dB →
      ∀ (c : TorusH1 F (SeparableClosure F) T) (c' : TorusH1 L (SeparableClosure L) U),
        (dA c).toAdd.val = A.projection y → (dB c').toAdd.val = B.projection y →
        ∃ (z : Cocycle Gal(SeparableClosure F/F)
              (affinePoints T.toGrp (CommAlgCat.of F (SeparableClosure F))))
          (hz : IsLocallyConstant z.val)
          (z' : Cocycle Gal(SeparableClosure L/L)
              (affinePoints U.toGrp (CommAlgCat.of L (SeparableClosure L))))
          (hz' : IsLocallyConstant z'.val),
          lcClass z hz = c ∧ lcClass z' hz' = c' ∧
            TrivialOffTame P z.val ∧ TrivialOffTame Q z'.val ∧
            TameReductionMatch P Q A.characters B.characters z.val z'.val

end Langlands.Endoscopy.Weighted
