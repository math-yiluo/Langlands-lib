import Langlands.Endoscopy.Weighted.FacetModelPieces
import Langlands.Endoscopy.Weighted.FacetVertex
import Langlands.Endoscopy.Weighted.FacetMotion

/-! # Detecting a subgroup apartment by its integral toral vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- For a normalized chart, the pullback of a geometric filtration by an
inner automorphism lies in the same apartment if its depth-zero lattice
contains the integral toral vectors. -/
def FacetToralDetectionStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {R U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {W : Words U}, C.NormalizedBy W →
  ∀ (v : ToralPoint D ℚ) (z : GeometricLie.Points (SeparableClosure F) C.G),
    (∀ X : ToralPoint D (SeparableClosure F),
      (∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)) →
        C.splitBound v 0 (adjoint C.G (SeparableClosure F) z (C.expand (X, 0)))) →
    ∃ w : ToralPoint D ℚ, ∀ (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))),
      C.splitBound v d (adjoint C.G (SeparableClosure F) z Y) ↔ C.splitBound w d Y

/-- The filtration can be tested by finitely many linear forms taking tame
values on tame vectors, with rational shifts of prime-to-residue-characteristic
denominator. The forms need not be independent. -/
def Chart.HasTamePresentation {D : BasedDatum.{i,x,y}} {S : Set D.I}
    {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} (M : Chart S P)
    (L : ℚ → Additive (lieKernel M.G (SeparableClosure F)) → Prop) : Prop :=
  ∃ (J : Type (max i x)) (_ : Finite J) (q : J → ℚ)
        (f : J → Additive (lieKernel M.G (SeparableClosure F)) →ₗ[SeparableClosure F]
          SeparableClosure F),
      (∀ j, ¬ ringChar k ∣ (q j).den) ∧
      (∀ Y, (∀ σ ∈ B.tameField.fixingSubgroup, σ • Y = Y) → ∀ j, f j Y ∈ B.tameField) ∧
      ∀ d Y, L d Y ↔ ∀ j, (((d - q j : ℚ) : ℝ) : WithTop ℝ) ≤
        LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (f j Y)

/-- Rational conjugacy into a maximal apartment, tested only on the integral
toral vectors. The conjugated filtration is Galois stable and presented by
finitely many linear inequalities over the tame field with tame shifts. -/
def FacetToralDescentStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {S U : Set D.I} {k : Type r} [Field k] [Finite k]
    {N : ℕ}, WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {M : Chart S P} {W : Words U} {t : Transport S k},
    M.NormalizedBy W → M.Realizes t → M.MaxApartment →
  ∀ (v : ToralPoint D ℚ), TamePoint (ringChar k) v →
  ∀ (a : GeometricLie.Points (SeparableClosure F) M.G),
    let L := fun (d : ℚ) (Y : Additive (lieKernel M.G (SeparableClosure F))) =>
      M.splitBound v d (adjoint M.G (SeparableClosure F) a Y)
    (∀ (σ : Gal(SeparableClosure F/F)) d Y, L d (σ • Y) ↔ L d Y) →
    M.HasTamePresentation L →
    ∃ m : rationalPoints M.G, ∀ X : ToralPoint D (SeparableClosure F),
      (∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (X χ)) →
        L 0 (M.geometricAdjoint m⁻¹ (M.expand (X, 0)))

end Langlands.Endoscopy.Weighted.Facet
