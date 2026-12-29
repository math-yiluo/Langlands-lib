import Langlands.Endoscopy.Classification.LateTame
import Langlands.Endoscopy.Classification.LateAssembly

/-! # Tame lines at auxiliary places -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Matrix Weil

universe u
variable {W : Type u} [Group W] [TopologicalSpace W]

/-- Irreducibility, boundedness, trivial Deligne action and tameness as required
of the local factors at a finite auxiliary place. -/
def TameFactor {m : ℕ} (wild : Subgroup W) (r : LRep nonarchimedean W m) : Prop :=
  Tempered.WeakGlobalization.IrreducibleLocal r ∧ TemperedL r ∧
  (∀ t, r.val (deligneIn nonarchimedean W t) = 1) ∧ ∀ w ∈ wild, lWeil r.val w = 1

/-- The same outside lift as in `quadraticAction`, before adjoining the Arthur factor. -/
def quadraticLAction (η : Quadratic W) : ConjugationData (LSource nonarchimedean η.val.ker) :=
  let w := η.property.2.1.choose
  let hw : w ^ 2 ∈ η.val.ker := by
    change η.val (w ^ 2) = 1
    rw [map_pow, η.property.2.2]
  (ConjugationData.ofLift η.val.ker w hw).prodTrivial SL₂

/-- Unramified ordinary lines and simultaneously prescribed signs on distinct
conjugate self-dual lines for an unramified quadratic extension. -/
def LateLinesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {d : W →ₜ* Degree} {wild : Subgroup W}
    {n : ℕ} (C : TameCocycle d wild n), 0 < n →
    (∃ η : Quadratic W, ∀ w, η.val w = (-1 : ℂˣ) ^ (d w).toAdd) ∧
    (∀ s : ℂˣ, s ^ 2 = 1 → ∃ r : LRep nonarchimedean W 1,
      TameFactor wild r ∧ HasParity (.untwisted _) r.val 1 ∧
      ∀ w, (lWeil r.val w).val 0 0 = ↑(s ^ (d w).toAdd)) ∧
    ∀ η : Quadratic W, (∀ w, w ∈ η.val.ker ↔ Even (d w).toAdd) →
    ∀ m : ℕ, m ≤ n → ∀ s : Fin m → ℂˣ, (∀ j, s j ^ 2 = 1) →
    ∃ r : Fin m → LRep nonarchimedean η.val.ker 1,
      Function.Injective (fun j => lClassOf (r j)) ∧
      ∀ j, TameFactor (wild.comap η.val.ker.subtype) (r j) ∧
        HasParity (quadraticLAction η) (r j).val (s j : ℂ) ∧
        ∀ w : η.val.ker, (lWeil (r j).val w).val 0 0 =
          ↑(C.χ w.val ^ j.val * s j ^ ((d w.val).toAdd / 2))

end Langlands.Endoscopy.Classification
