import Langlands.Stabilization.Local.Weighted.Expansions.CyclicTests
import Langlands.Stabilization.Local.Weighted.Expansions.PowerSeparation
import Langlands.ClassFieldTheory.Local.NormStatement

/-! # Products of norm equations for the auxiliary torus -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

variable {K : Type u} [Field K] {I : Type} [Fintype I] {N : ℕ}

/-- The simultaneous monomial map. -/
def monomialRows (I : Type) [Fintype I] (N : ℕ) (K : Type u) [Field K] :
    (I → Kˣ) →* ((I → ZMod N) → Kˣ) where
  toFun x m := powerRow m x
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun _ => map_mul _ x y

/-- Take the field norm in each coordinate of a family of extensions. -/
def fieldNormRows (E : (I → ZMod N) → IntermediateField K (AlgebraicClosure K)) :
    (∀ m, (E m)ˣ) →* ((I → ZMod N) → Kˣ) where
  toFun t m := Units.map (Algebra.norm K (S := E m)) (t m)
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun m => map_mul _ (x m) (y m)

/-- A block is the pullback of the field norm maps along all monomials. -/
def normBlock (E : (I → ZMod N) → IntermediateField K (AlgebraicClosure K)) :=
  torusPullback (monomialRows I N K) (fieldNormRows E)

/-- Multiply the projected elements of all blocks. -/
def normBlockProduct {J : Type u} [Fintype J]
    (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K)) :
    (∀ j, normBlock (E j)) →* (I → Kˣ) where
  toFun x := ∏ j, (x j).val.1
  map_one' := by change (∏ _ : J, (1 : I → Kˣ)) = 1; simp
  map_mul' x y := Finset.prod_mul_distrib

/-- The rational image in III.2.2 (2)–(3), with genuine norm maps. -/
def TorusNormImageStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {I : Type} [Fintype I]
    (N : ℕ) [NeZero N] (V : Subgroup (I → F.Carrierˣ)),
    (powMonoidHom N).range ≤ V →
    ∃ (J : Type u) (_ : Fintype J) (d : J → (I → F.Carrierˣ))
      (E : J → (I → ZMod N) → IntermediateField F.Carrier (AlgebraicClosure F.Carrier)),
      (∀ j, d j ∈ V) ∧
      (∀ j m, FiniteDimensional F.Carrier (E j m) ∧ IsAbelianGalois F.Carrier (E j m) ∧
        ∀ t, t ∈ (Units.map (Algebra.norm F.Carrier (S := E j m))).range ↔
          PowerCoset N (powerRow m (d j)) t) ∧
      (∀ j x, x ∈ (torusProjection (monomialRows I N F.Carrier) (fieldNormRows (E j))).range ↔
        PowerCoset N (d j) x) ∧
      (normBlockProduct E).range = V

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.TorusNormImageStatement
