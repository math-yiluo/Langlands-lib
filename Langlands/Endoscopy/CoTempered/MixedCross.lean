import Langlands.Endoscopy.Parameter.SignedCrossProduct

/-! The single mixed block in the beta quotient of AGIKMS §7.6. -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart
open scoped Classical

universe u
namespace MixedCross
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
  (lift : Option (QuadraticWeilLift F E)) (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
  {t m n : ℕ} {d : Fin t → ℕ}
  (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i))

/-- The sign of the tempered diagonal restriction, computed on infinitesimal classes. -/
def sign : ℂ :=
  (-1 : ℂ) ^ DualPairs.pairCount (fun b => match lift with
    | none => Langlands.VirtualRepresentation.Weil.dualBasisEquiv b
    | some s => s.conjugateDual b) (∑ i, infinitesimalClasses (aClassOf (X i)))

/-- Conjugation in the tensor product, trivial over the base field. -/
def conjRep (A : ARep nonarchimedean (weilSubgroup F E) m) :
    ARep nonarchimedean (weilSubgroup F E) m :=
  match lift with
  | none => A
  | some s => s.conjugateA A

/-- Modified gamma factor in the specified tensor order. -/
def gamma (A : ARep nonarchimedean (weilSubgroup F E) m)
    (B : ARep nonarchimedean (weilSubgroup F E) n) : ℂ → ℂ :=
  normalizedGamma.{u,u} F E (tensorL (associatedArtinRep A) (associatedArtinRep B)) ψ μ

/-- The transition from the original parameter to the diagonal restriction at `k`. -/
def transition (k : Fin t) (z : ℂ) : ℂ :=
  ∏ i ∈ Finset.univ.erase k,
    gamma ψ μ (swapRep (X i)) (conjRep lift (swapRep (X k))) z /
    gamma ψ μ (swapRep (X i)) (conjRep lift (diagonalA (X k))) z

/-- Only the mixed block `A` contributes a nontrivial quotient against the GL block `T`. -/
def ratio (A : ARep nonarchimedean (weilSubgroup F E) m)
    (T : ARep nonarchimedean (weilSubgroup F E) n) (z : ℂ) : ℂ :=
  gamma ψ μ (conjRep lift (swapRep T)) (diagonalA A) z /
    gamma ψ μ (conjRep lift (swapRep T)) (swapRep A) z
end MixedCross

open MixedCross

/-- Analytic part of Corollary 4.5.3 for one possibly non-tempered block on the plus side
and one tempered block on the minus side, conditional on the two diagonal transitions. -/
def MixedCrossStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E)
    {m : ℕ} {d : Fin (m + 1) → ℕ}
    (X : ∀ i, ARep nonarchimedean (weilSubgroup F E) (d i)) (k : Fin m) {a : ℂ},
    (∀ i, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some s => s.aData) (X i).val a) →
    (∀ i, i ≠ k.castSucc → TemperedA (X i)) →
    ∀ {β βp : ℂ}, β ≠ 0 → βp ≠ 0 →
    let P : ∀ i : Fin m, ARep nonarchimedean (weilSubgroup F E) (d i.castSucc) :=
      fun i => X i.castSucc
    let T := X (Fin.last m)
    let r := sign lift X
    let rp := sign lift (d := fun i => d i.castSucc) P
    let rm := sign lift (d := fun _ : Fin 1 => d (Fin.last m)) (fun _ => T)
    ExtendsAtZero (transition lift ψ μ X k.castSucc) (r / β) →
    ExtendsAtZero (transition lift ψ μ (d := fun i => d i.castSucc) P k) (rp / βp) →
    ExtendsAtZero (fun z => r / (rp * rm) * ratio lift ψ μ (X k.castSucc) T z)
        (β / (βp * rm)) ∧
      ∀ s : QuadraticWeilLift F E, lift = some s →
        ExtendsAtZero (s.signedCrossProduct.{u,u} ψ μ (d := d) (fun i => aClassOf (X i))
          (finSumFinEquiv : Fin m ⊕ Fin 1 ≃ Fin (m + 1))) (β / (βp * rm))

end Langlands.Endoscopy.CoTempered
