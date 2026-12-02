import Langlands.Correspondence.Laumon.KernelAcyclicity

/-!
# Acyclicity on the finite chart from the specialization of constant families

`FiniteFourierChartAcyclicityStatement` asks that the vanishing cycles of the Fourier kernel
vanish on the affine part `A × s̄_a` of the chart at a finite target point. On that open the kernel
is the constant family of the source complex tensored with the lisse Artin–Schreier kernel. This
module states, as `AffineLineConstantFamilySpecializationStatement`, that the specialization map
of a constant family on the affine line over a finite field is an isomorphism over the end trait
of a finite extension, and as `FiniteFourierChartAcyclicityReductionStatement` that it implies
`FiniteFourierChartAcyclicityStatement`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- **The specialization map of a constant family on the affine line is an isomorphism**, the
consequence for `ℚ̄_ℓ`-complexes of the universal local acyclicity of SGA 4½, *Th. finitude*,
Cor. 2.16 (stated there for torsion coefficients): let `k` be a finite field, `ℓ ≠ char k` a prime,
`κ/k` a finite extension and `Z = 𝔸¹_k ×_k S` the base change of the affine line
`𝔸¹_k = affineLine k` to the end trait `S = Spec (endRing κ)` along `k → κ → endRing κ`, with its
projections `g : Z ⟶ 𝔸¹_k` and `f : Z ⟶ S`. Then for every bounded constructible `ℚ̄_ℓ`-complex
`K` on `𝔸¹_k` the specialization map `Li^*((Lg^* K)^nr) ⟶ Ψ_f(Lg^* K)` of the chart `f` over the
strict trait is an isomorphism. -/
def AffineLineConstantFamilySpecializationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (κ : Type u) [Field κ] [Algebra k κ] [Finite κ] (Z : Scheme.{u})
    (g : Z ⟶ affineLine k) (f : Z ⟶ Spec (.of (endRing κ))),
    IsPullback g f (affineLine k ↘ Spec (.of k))
      (Spec.map (CommRingCat.ofHom ((endConstantHom κ).comp (algebraMap k κ)))) →
    ∀ K : Dᵇc(affineLine k)⟦Profinite.padicAlgClRingObj ℓ⟧,
      IsIso (nearbySpecialization (Profinite.padicAlgClRingObj ℓ) (ι := endStrictRingHom κ) f
        (L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj K.obj))

/-- **Acyclicity on the finite chart from constant families**:
`AffineLineConstantFamilySpecializationStatement` implies `FiniteFourierChartAcyclicityStatement`,
in the same universe `u`. -/
def FiniteFourierChartAcyclicityReductionStatement : Prop :=
  AffineLineConstantFamilySpecializationStatement.{u} → FiniteFourierChartAcyclicityStatement.{u}

end Langlands.Henniart.Laumon
