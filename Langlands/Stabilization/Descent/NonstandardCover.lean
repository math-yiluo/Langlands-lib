import Langlands.Stabilization.Descent.NonstandardTamagawa
import Langlands.Stabilization.Descent.NonstandardReduction
import Langlands.Stabilization.Descent.NonstandardSubstitution
import Langlands.Stabilization.Descent.CoveringLeviIndex
import Langlands.Endoscopy.Weighted.RegularDistributionTransfer

/-! # The comparison on proper Levi subgroups in VII.9.5 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Local Coefficient Endoscopy Endoscopy.Nonstandard Endoscopy.Parameter
open Endoscopy.Weighted MeasureTheory Module
open scoped Classical Local

universe u

/-- The dual centre of the Levi on the roots `R`, and the real realization
of the integral dual of its invariant characters. -/
structure LeviMeasure (F : Type) [Field F] (A : BasedDatum.{0,0,0}) (R : Set A.I) where
  s : Gal(AlgebraicClosure F/F) →* basedAutomorphisms A.datum A.base
  smooth : IsOpen (s.ker : Set Gal(AlgebraicClosure F/F))
  span : Submodule.span ℤ (A.datum.coroot '' A.simple) = ⊤
  stable : ∀ g i, i ∈ A.simple ∩ R → (s g).val.indexEquiv i ∈ A.simple ∩ R
  W : Type
  [group : Group W]
  n : ℕ
  π : W →* Gal(AlgebraicClosure F/F)
  B : Subgroup (ComplexGL n × W)
  Z : Subgroup (ComplexGL n)
  C : CentreModel π B Z
  p : A.Y →ₗ[ℤ] C.M
  equivariant : ∀ g y, p (pinnedTorusAction A s g y) = C.ρ g (p y)
  onto : Function.Surjective p
  ker : LinearMap.ker p = Submodule.span ℤ (A.datum.coroot '' (A.simple ∩ R))
  E : Type
  [add : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]
  μ : Measure E
  [haar : μ.IsAddHaarMeasure]
  Λ : Submodule ℤ E
  [disc : DiscreteTopology Λ]
  [lattice : IsZLattice ℝ Λ]
  integral : centreLattice C.ρ ≃ₗ[ℤ] Λ

attribute [instance] LeviMeasure.group LeviMeasure.add LeviMeasure.space LeviMeasure.dim LeviMeasure.meas
  LeviMeasure.borel LeviMeasure.haar LeviMeasure.disc LeviMeasure.lattice

namespace LeviMeasure

variable {F : Type} [Field F] {A : BasedDatum.{0,0,0}} {R : Set A.I} (L : LeviMeasure F A R)

/-- Evaluation of invariant characters on cocharacters, in the integral lattice. -/
def eval : A.Y →ₗ[ℤ] L.Λ :=
  L.integral.toLinearMap ∘ₗ (invariantCharacters L.C.ρ).subtype.dualMap ∘ₗ
    Module.Dual.eval ℤ L.C.M ∘ₗ L.p

/-- Restrict the real scalar action to rational numbers. -/
abbrev rational : Module ℚ L.E := Module.compHom L.E (algebraMap ℚ ℝ)

attribute [local instance] rational

/-- Projection of rational cocharacters to the real space of the Levi. -/
def project : A.YQ →ₗ[ℚ] L.E := (L.Λ.subtype ∘ₗ L.eval).liftBaseChange ℚ

/-- The modified Tamagawa number of VII.4.1. -/
def modified [NumberField F] : ℝ := (L.C.tau : ℝ) * (ZLattice.covolume L.Λ L.μ)⁻¹

end LeviMeasure

/-- The comparison for a Levi pair, using strict induction for the pair of
covers. The two pushforwards use VII.4.6 with unit factors on the covers. -/
def NonstandardCoverStatement : Prop :=
  ∀ {F Γ Ω : Type} [Field F] [NumberField F] [Group Γ] [Finite Γ] [Fintype Ω]
    {A B : BasedDatum.{0,0,0}} {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
    (q : SimpleCorootMatching M Ω) (N : (matchedCenter q).Clearing)
    (L : LeviMeasure F A M.first) (K : LeviMeasure F B M.second)
    (r : Gal(AlgebraicClosure F/F) →* Γ), Function.Surjective r →
    (∀ g, (L.s g).val = ρ.first (r g)) → (∀ g, (K.s g).val = ρ.second (r g)) →
    ∀ (j : L.E ≃L[ℝ] K.E), MeasurePreserving j L.μ K.μ →
    (∀ y, j (L.project y) = K.project (ψ.push y)) →
    K.modified / L.modified = (N.coefficient : ℝ) ∧
    ∀ (P : Presentations.{u}) (n : ℕ), P.Below n →
    ∀ (G H : Pinned F) (T : Triple G H), inductionBound T < n →
    ∀ (V : Finset (Place F)) (hV : GoodPlaces T V),
    let U := P.atTriple F G H T V hV
    ∀ {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
      (J : X →ₗ[ℂ] Y) (x : X) (y : Y)
      (i : NilTensor U.D.first →ₗ[ℂ] X) (k : NilTensor U.D.second →ₗ[ℂ] Y),
      (∀ a, U.D.Identifies a → ∀ z, J (i z) = k (U.D.transport a z)) →
      (∀ z, U.C.Realizes U.D.first U.D.dg z → (↑(L.modified⁻¹) : ℂ) • x = i z) →
      (∀ z, U.E.Realizes U.D.second U.D.dh z → (↑(K.modified⁻¹) : ℂ) • y = k z) →
      Nonempty (Cover (matchedCenter q) J x y) ∧ (N.coefficient : ℂ) • J x = y

end Langlands.Stabilization.Descent.Nonstandard
