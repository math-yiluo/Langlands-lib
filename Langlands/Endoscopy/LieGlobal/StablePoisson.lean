import Langlands.Endoscopy.LieGlobal.StableClasses
import Langlands.Endoscopy.LieGlobal.SupportedPoisson

/-! # Lie Poisson sums indexed by stable classes and rational transporters -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints Global.RankinSelbergGlobal GroupScheme Weighted.RationalLie

universe u

section
variable {k : Type u} [Field k] [NumberField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  (f : Additive (lieKernel G (Adeles k)) → ℂ)

/-- Rational vectors that give some nonzero value in the theta integral. -/
def contributing : Set (Additive (lieKernel G k)) :=
  {X | ∃ g : normOneSubgroup k G, conjugateValue g.val⁻¹ f X ≠ 0}

local notation "K" => AlgebraicClosure k

/-- Stable bases exist on the support. Any stable bases of a regular set
containing the support give a convergent iterated orbital expansion. -/
def HasStableExpansion [LocallyOfFiniteType G.X.hom] (s : ℂ) : Prop :=
  (∀ X ∈ contributing f, RegularTorus X) ∧
  (∃ (I : Type u) (_ : Countable I) (r : I → Additive (lieKernel G k)),
    StableBases K (contributing f) r) ∧
  ∀ (P : Set (Additive (lieKernel G k))), contributing f ⊆ P →
    (∀ X ∈ P, RegularTorus X) →
    ∀ {I : Type u} (r : I → Additive (lieKernel G k)), StableBases K P r →
      let D := Σ i, LieClasses K (r i)
      let v := fun d : D => classVector K (r d.1) d.2
      (∀ d : D, RegularTorus (v d) ∧ Nonempty (LieOrbitalMeasures (v d))) ∧
      ∀ M : ∀ d : D, LieOrbitalMeasures (v d),
        (∀ d : D, (M d).Converges f ∧
          (v d ∈ contributing f → 0 < ((M d).rational Set.univ).toReal)) ∧
        (∀ i, Summable (fun c : LieClasses K (r i) => (M ⟨i,c⟩).term f)) ∧
        HasSum (fun i => ∑' c : LieClasses K (r i), (M ⟨i,c⟩).term f) s

end

/-- Both iterated orbital sums have the same value. -/
def StablePoissonStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {n : ℕ} (c : Lie.FiniteCoordinates G n) (B : RationalGL k n), IsInvariantGram c B →
    ∀ (ψ : AddChar (Adeles k) ℂ), IsStandardAdditiveCharacter k ψ →
    ∀ f, IsLieSchwartz c f → HasEllipticProjection f →
      HasEllipticProjection (lieFourier c B ψ f) →
      let s := ∫ z, lieTheta f z ∂normOneRationalQuotientHaarMeasure k G
      HasStableExpansion f s ∧ HasStableExpansion (lieFourier c B ψ f) s

end Langlands.Endoscopy.LieGlobal
