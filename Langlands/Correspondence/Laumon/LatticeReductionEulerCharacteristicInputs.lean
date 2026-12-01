import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseTorsionModelInputs

/-!
# The Euler characteristic of a lattice reduction: uniqueness and existence

`Langlands.Henniart.Laumon.LatticeReductionEulerCharacteristicStatement` (module
`Langlands.Correspondence.Laumon.LisseTorsionModelInputs`) asserts that a finite locally constant
sheaf `F₀` of `Λ`-modules which is a lattice reduction of a lisse `ℓ`-adic sheaf `F` on a nonempty
open `U` of a smooth integral curve over a finite field has the compact-support Euler
characteristic of `F`. This module splits it into a uniqueness and an existence statement:

* `FiniteLocallyConstantGenericIsoStatement`: on a normal integral locally noetherian scheme, two
  finite locally constant sheaves of modules over a finite field with isomorphic generic Galois
  modules (`torsionGenericMonodromy`) are isomorphic. This is the classification of finite
  locally constant sheaves by the fundamental group (SGA 1, Exposé V, §7) together with the
  surjectivity of `Gal(K^sep/K) → π₁(U)` for normal `U` (SGA 1, Exposé V, Proposition 8.2).
* `LatticeReductionModelStatement`: for a monodromy-stable `𝒪_E`-lattice `T` of `F`, given by a
  basis of the generic monodromy and matrices over `𝒪_E`, and a ring homomorphism
  `φ : 𝒪_E → Λ` to a finite field, there is a finite locally constant sheaf of `Λ`-modules with
  generic Galois module `T ⊗_{𝒪_E, φ} Λ` and the compact-support Euler characteristic of `F`.
* `LatticeReductionEulerCharacteristicReductionStatement`: the two statements imply
  `LatticeReductionEulerCharacteristicStatement`.

The module states these propositions and proves none of them.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- **Finite locally constant sheaves are determined by their generic Galois modules.** Let `C`
be an integral locally noetherian scheme with function field `K`, `U` a nonempty open of `C`
whose local rings are integrally closed, and `Λ` a finite field. Two finite locally constant
étale sheaves `G₁`, `G₂` of `Λ`-modules on `U` whose generic Galois modules
`torsionGenericMonodromy Λ U Gᵢ`, representations of `Gal(K^sep/K)` over `Λ`, are isomorphic,
are isomorphic sheaves.

`U` is connected, and the fibre functor at the geometric generic point identifies finite étale
`U`-schemes with finite sets with a continuous action of `π₁(U)` (SGA 1, Exposé V, §7, p. 115);
finite locally constant sheaves of sets are the sheaves of sections of finite étale `U`-schemes,
and those of `Λ`-modules correspond to finite `Λ`-modules with a continuous `Λ`-linear action of
`π₁(U)`. Since `U` is normal, `Gal(K^sep/K) = π₁(Spec K) → π₁(U)` is surjective (SGA 1,
Exposé V, Proposition 8.2, p. 117), so restriction to `Gal(K^sep/K)` is fully faithful
(SGA 1, Exposé V, Proposition 6.9, p. 113) and an isomorphism of generic Galois modules is an
isomorphism of `π₁(U)`-modules. -/
def FiniteLocallyConstantGenericIsoStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] [IsLocallyNoetherian C] (U : C.Opens) [Nonempty U],
    (∀ x ∈ U, IsIntegrallyClosed (C.presheaf.stalk x)) →
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ]
      (G₁ G₂ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)),
      Scheme.IsFiniteLocallyConstantSheaf G₁ → Scheme.IsFiniteLocallyConstantSheaf G₂ →
      Nonempty (torsionGenericMonodromy Λ U G₁ ≅ torsionGenericMonodromy Λ U G₂) →
      Nonempty (G₁ ≅ G₂)

set_option synthInstance.maxHeartbeats 400000 in
/-- **The reduction of a stable lattice has a finite locally constant model with the Euler
characteristic of the sheaf.** Let `X` be a smooth integral curve over a finite field `k`,
`ℓ ≠ char k` a prime, `U ⊆ X` a nonempty open and `F` a lisse `ℓ`-adic sheaf on `U`. Let `E` be
a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ`, `b` a basis of the generic monodromy
`genericMonodromy X U ℓ F` indexed by `Fin n`, and `A g` matrices over the ring of integers
`𝒪_E = PadicAlgCl.integers ℓ E` such that `g ∈ Gal(K(X)^sep/K(X))` acts on the generic
monodromy by the image of `A g` in the basis `b`. Then for every finite field `Λ` and ring
homomorphism `φ : 𝒪_E → Λ` there is a finite locally constant étale sheaf `G` of `Λ`-modules on
`U` with a basis `b₀` of its generic Galois module `torsionGenericMonodromy Λ U G` in which `g`
acts by `φ (A g)`, and `χ_c(U_k̄, G) = χ_c(U_k̄, F)`:
`torsionCompactEulerCharacteristic Λ (openOver X U).hom G` equals
`compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)`.

The `𝒪_E`-span `T` of `b` is a lattice stable under the monodromy of `F`, which acts on it
through the fundamental group of `U`, continuously for the `ℓ`-adic topology; `G` is the finite
locally constant sheaf of `T ⊗_{𝒪_E, φ} Λ`. The complex `RΓ_c(U_k̄, T)` is a perfect complex of
`𝒪_E`-modules; `RΓ_c(U_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the compactly supported cohomology of `F`
and `RΓ_c(U_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `G`, so both Euler characteristics are the Euler
characteristic of this perfect complex. -/
def LatticeReductionModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U]
    (F : ProEtale.LisseSheaf ℓ U) (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ))
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (genericMonodromy X.left U ℓ F))
    (A : Gal(SeparableClosure X.left.functionField/X.left.functionField) →
      Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E)),
    (∀ g, LinearMap.toMatrix b b ((genericMonodromy X.left U ℓ F).representation g) =
        (A g).map (fun a ↦ algebraMap E (PadicAlgCl ℓ) a)) →
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (φ : PadicAlgCl.integers ℓ E →+* Λ),
      ∃ G : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ),
        Scheme.IsFiniteLocallyConstantSheaf G ∧
        (∃ b₀ : Module.Basis (Fin n) Λ (torsionGenericMonodromy Λ U G),
          ∀ g, LinearMap.toMatrix b₀ b₀ ((torsionGenericMonodromy Λ U G).ρ g) = (A g).map φ) ∧
        torsionCompactEulerCharacteristic Λ (openOver X U).hom G =
          compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)

/-- **The reduction of the Euler characteristic comparison to uniqueness and existence.**
`FiniteLocallyConstantGenericIsoStatement` and `LatticeReductionModelStatement` imply
`LatticeReductionEulerCharacteristicStatement`.

Let `F₀` be a finite locally constant lattice reduction of `F`, with the data `E`, `φ`, `b`,
`b₀` and `A` of `IsLatticeReduction`. `LatticeReductionModelStatement` gives a finite locally
constant `G` with a basis of its generic Galois module in which `g` acts by `φ (A g)`, as on the
basis `b₀` of the generic Galois module of `F₀`, and with `χ_c(U_k̄, G) = χ_c(U_k̄, F)`. The
two bases identify the generic Galois modules of `G` and `F₀`. The open `U` of the smooth curve
`X` is normal and locally noetherian, so `FiniteLocallyConstantGenericIsoStatement` gives
`G ≅ F₀`, and isomorphic sheaves have the same compactly supported cohomology. -/
def LatticeReductionEulerCharacteristicReductionStatement : Prop :=
  FiniteLocallyConstantGenericIsoStatement.{u} → LatticeReductionModelStatement.{u} →
    LatticeReductionEulerCharacteristicStatement.{u}

end Langlands.Henniart.Laumon
