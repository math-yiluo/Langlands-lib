import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.GaloisTransportEmbedding
import Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction
import Langlands.WeilDeligne.InductionAlong
import WeilConjectures.AlgebraicGeometry.NormalizationCover

/-!
# The generic monodromy of a finite direct image

Let `f : Y → X` be a finite morphism of smooth integral curves over a finite field with
separable extension of function fields `K(Y) / K(X)`. For a constructible `ℓ`-adic complex `K`
on `Y`, `f_! = f_*` is exact, so the cohomology sheaves of `f_! K` are the direct images
`f_* 𝓗^i(K)`, and the direct image along the generic fibre `Spec K(Y) → Spec K(X)` turns a
representation of `Gal(K(Y)^sep / K(Y))` into the representation of `Gal(K(X)^sep / K(X))`
induced along the embedding `K(Y) ⊆ K(X)^sep` (Raynaud 1965, §4, proof of Lemme 1, p. 134, for
`A = f_* A'`).

`FinitePushforwardGenericMonodromyStatement` states this for the generic monodromies: on any
nonempty opens `U ⊆ X` and `V ⊆ Y` on which `𝓗^i(f_! K)` and `𝓗^i(K)` are lisse,
`genericMonodromy (𝓗^i(f_! K)|_U)` is equivalent to the representation induced from
`genericMonodromy (𝓗^i(K)|_V)` along `galoisTransportHom τ hτ`, for every isomorphism
`τ : K(Y)^sep ≃ K(X)^sep` of separable closures over `K(X)`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **The generic monodromy of a finite direct image is induced.** For a finite morphism
`f : Y → X` of smooth integral curves over a finite field with separable extension of function
fields, an isomorphism `τ : K(Y)^sep ≃ K(X)^sep` restricting to the identity of `K(X)`, a
constructible complex `K` on `Y`, an integer `i`, and nonempty opens `U ⊆ X`, `V ⊆ Y` on which
`𝓗^i(f_! K)` and `𝓗^i(K)` are lisse, the generic monodromy of `𝓗^i(f_! K)|_U` is equivalent
to the representation induced from the generic monodromy of `𝓗^i(K)|_V` along
`Gal(K(Y)^sep/K(Y)) → Gal(K(X)^sep/K(X))`, `σ ↦ τ σ τ⁻¹`. -/
def FinitePushforwardGenericMonodromyStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
    [QuasiCompact X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom]
    [QuasiCompact Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (hgen : f.left (genericPoint Y.left) = genericPoint X.left)
    (_ : letI := (f.left.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.left.functionField Y.left.functionField),
    haveI : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
    letI := (f.left.functionFieldMap hgen).hom.toAlgebra
    haveI : FiniteDimensional X.left.functionField Y.left.functionField :=
      f.left.finiteDimensional_functionField hgen
    ∀ (τ : SeparableClosure Y.left.functionField ≃+* SeparableClosure X.left.functionField)
      (hτ : ∀ a : X.left.functionField,
        τ (algebraMap Y.left.functionField (SeparableClosure Y.left.functionField)
            (algebraMap X.left.functionField Y.left.functionField a)) =
          algebraMap X.left.functionField (SeparableClosure X.left.functionField) a)
      (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ)
      (U : X.left.Opens) [Nonempty U]
      (hU : ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
        (curveCohomologySheaf ℓ X.left ((boundedConstructibleLowerShriek ℓ f).obj K) i)))
      (V : Y.left.Opens) [Nonempty V]
      (hV : ProEtale.IsAdicLisseSheaf ((V.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ Y.left K i))),
      Nonempty (FiniteRepresentation.Equiv (genericMonodromy X.left U ℓ ⟨_, hU⟩)
        (FiniteRepresentation.induceAlong (galoisTransportHom τ hτ)
          (galoisTransportHom_injective τ hτ) (genericMonodromy Y.left V ℓ ⟨_, hV⟩)))

end Langlands.Henniart.Laumon
