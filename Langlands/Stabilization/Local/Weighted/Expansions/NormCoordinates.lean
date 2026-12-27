import Langlands.Stabilization.Local.Weighted.Expansions.NormBaseChange

/-! # Simultaneous rational image and geometric coordinates for norm pullbacks -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open scoped TensorProduct Classical
open GroupScheme.splitTorus

universe u

namespace NormRows

/-- The same integer exponents in every coefficient ring. -/
def monomials (I : Type) [Fintype I] (N : ℕ) (R : Type u) [CommRing R] :
    (I → Rˣ) →* ((I → ZMod N) → Rˣ) where
  toFun x m := powerRow m x
  map_one' := funext fun _ => map_one _
  map_mul' x y := funext fun m => map_mul (powerRow m) x y

variable {I : Type} [Fintype I] {N : ℕ} {J : Type u} [Fintype J]
    {K : Type u} [Field K] (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K))
    {T : Type u} [CommGroup T] {R : Type u} [CommRing R] [Algebra K R]

/-- The projection in the tensor presentation. -/
def projection (i : T →* (I → Rˣ)) : Points E i (monomials I N R) →* T :=
  (MonoidHom.fst _ _).comp (Points E i (monomials I N R)).subtype

/-- Choose the inclusion of each intermediate field as its distinguished embedding. -/
abbrev distinguished : ∀ j m, Emb E j m := fun j m => (E j m).val

abbrev Index (j₀ : J) := SplitNorm.Free I j₀ (distinguished E)

/-- Retain the base, the non-distinguished blocks, and the non-distinguished
embedding values of each tensor unit. -/
def chart [CharZero K] [∀ j m, FiniteDimensional K (E j m)]
    [Algebra (AlgebraicClosure K) R] [IsScalarTower K (AlgebraicClosure K) R]
    (j₀ : J) (i : T →* (I → Rˣ)) :
    Points E i (monomials I N R) →* T × (Index E j₀ → Rˣ) where
  toFun w := (w.val.1, Sum.elim (fun a => (w.val.2 a.1).val.1 a.2)
    (fun a => coords (E a.1 a.2.1) R ((w.val.2 a.1).val.2 a.2.1) a.2.2))
  map_one' := by
    refine Prod.ext rfl (funext ?_)
    rintro (a | ⟨j, m, s⟩)
    · rfl
    · exact congrFun (map_one (coords (E j m) R)) s
  map_mul' v w := by
    refine Prod.ext rfl (funext ?_)
    rintro (a | ⟨j, m, s⟩)
    · rfl
    · exact congrFun (map_mul (coords (E j m) R) ((v.val.2 j).val.2 m)
        ((w.val.2 j).val.2 m)) s

end NormRows

open NormRows

/-- A single finite family of extensions realizes prescribed images on rational
points and has a split projection with connected kernel after splitting. -/
def NormCoordinatesStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {I : Type} [Fintype I]
    (N : ℕ) [NeZero N] (V : Subgroup (I → F.Carrierˣ)),
    (powMonoidHom N).range ≤ V →
    letI := Algebra.charZero_of_charZero (Padic p) F.Carrier
    ∃ (J : Type u) (_ : Fintype J) (j₀ : J)
      (E : J → (I → ZMod N) → IntermediateField F.Carrier (AlgebraicClosure F.Carrier))
      (_ : ∀ j m, FiniteDimensional F.Carrier (E j m)),
      (∀ j m, IsAbelianGalois F.Carrier (E j m)) ∧
      (∀ {T : Type u} [CommGroup T] (i : T →* (I → F.Carrierˣ)),
        (projection E i).range = V.comap i) ∧
      Finite (Index E j₀) ∧
      ConnectedSpace (laurentGroupScheme (Index E j₀)
        (CommRingCat.of (AlgebraicClosure F.Carrier))).X.left ∧
      ∀ (R : Type u) [CommRing R] [Algebra F.Carrier R] [Algebra (AlgebraicClosure F.Carrier) R]
        [IsScalarTower F.Carrier (AlgebraicClosure F.Carrier) R]
        {T : Type u} [CommGroup T] (i : T →* (I → Rˣ)), Function.Bijective (chart E j₀ i)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormCoordinatesStatement
