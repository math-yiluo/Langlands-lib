import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyExtension
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.LocalSystems

/-!
# The Euler characteristic of a lattice reduction, through the fundamental group

`Langlands.Henniart.Laumon.LatticeReductionModelStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionEulerCharacteristicInputs`) asks, for a lisse
`ℓ`-adic sheaf `F` on a nonempty open `U` of a smooth integral curve over a finite field and a
`Gal(K^sep/K)`-stable `𝒪_E`-lattice of its generic monodromy, for a finite locally constant sheaf
of `Λ`-modules whose generic Galois module is the reduction of the lattice along
`φ : 𝒪_E → Λ`, with the compact-support Euler characteristic of `F`. This module isolates the
comparison of Euler characteristics, stated with the fundamental group in place of the Galois
group of the function field:

* `MonodromyLatticeEulerCharacteristicStatement`: on a regular connected separated scheme `Y`
  of finite type over a finite field, let `F` be a lisse `ℓ`-adic sheaf, `t` a geometric point
  and `π` a fundamental group at `t`, and suppose that `π` acts on the stalk `F_t` by matrices
  `A g` over `𝒪_E` in a basis. A finite locally constant sheaf `G` of `Λ`-modules with a basis
  of `G_t` in which `π` acts by `φ (A g)` has `χ_c(Y_k̄, G) = χ_c(Y_k̄, F)`.
* `LatticeReductionModelReductionStatement`: `MonodromyLatticeEulerCharacteristicStatement`
  implies `LatticeReductionModelStatement`.

The module states these propositions and proves neither of them.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- **Reducing a monodromy-stable lattice preserves the compact-support Euler
characteristic.** Let `k` be a finite field, `ℓ ≠ char k` a prime and `Y` a separated scheme
of finite type over `k` which is regular and connected. Let `F` be a lisse `ℓ`-adic sheaf on `Y`,
`t` a geometric point of `Y` with values in an algebraic closure of a field `Ω`, and `π` a
fundamental group of the fibre functor of finite étale `Y`-schemes at `t`
(`CategoryTheory.PreGaloisCategory.IsFundamentalGroup`), in the universe of `Y`. Let `E` be a
finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ`, `b` a basis of the stalk `F_t` indexed by
`Fin n`, and `A g` matrices over `𝒪_E = PadicAlgCl.integers ℓ E` for `g ∈ π` such that `g` acts
on `F_t`, through the monodromy of lisse sheaves `AlgebraicGeometry.ProEtale.universalLisseMonodromy`,
by the image of `A g` in the basis `b`. Let `Λ` be a finite field, `φ : 𝒪_E → Λ` a ring
homomorphism and `G` a finite locally constant étale sheaf of `Λ`-modules on `Y` with a basis
`b₀` of its stalk `G_t` indexed by `Fin n` in which `g` acts, through
`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.galoisRep`, by the matrix `φ (A g)`.
Then `χ_c(Y_k̄, G) = χ_c(Y_k̄, F)`: `torsionCompactEulerCharacteristic Λ Y.hom G` equals
`compactEulerCharacteristic k ℓ Y (lisseComplex ℓ Y.left F)`.

The `𝒪_E`-span `T` of `b` is a lattice of `F_t` stable under `π`, which acts on it continuously,
and `G` is the finite locally constant sheaf of `T ⊗_{𝒪_E, φ} Λ`. The complex `RΓ_c(Y_k̄, T)` is
a perfect complex of `𝒪_E`-modules; `RΓ_c(Y_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the compactly
supported cohomology of `F` and `RΓ_c(Y_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `G`, so both Euler
characteristics are the Euler characteristic of this perfect complex. -/
def MonodromyLatticeEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [IsSeparated Y.hom] [IsLocallyNoetherian Y.left] [CompactSpace Y.left]
    [QuasiSeparatedSpace Y.left] [IsRegular Y.left] [ConnectedSpace Y.left]
    (F : ProEtale.LisseSheaf ℓ Y.left) (Ω : Type u) [Field Ω]
    (t : Spec (.of (AlgebraicClosure Ω)) ⟶ Y.left) (π : Type u) [Group π] [TopologicalSpace π]
    [IsTopologicalGroup π] [CompactSpace π] [∀ P, MulAction π ((Scheme.FiniteEtale.fiber t).obj P)]
    [PreGaloisCategory.IsFundamentalGroup (Scheme.FiniteEtale.fiber t) π]
    (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E] (n : ℕ)
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (ProEtale.LisseMonodromy.StalkSpace t F))
    (A : π → Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E)),
    (∀ g, LinearMap.toMatrix b b ((ProEtale.universalLisseMonodromy ℓ Y.left Ω).rep t F
        (PreGaloisCategory.toAut (Scheme.FiniteEtale.fiber t) π g)) =
        (A g).map (fun a ↦ algebraMap E (PadicAlgCl ℓ) a)) →
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (φ : PadicAlgCl.integers ℓ E →+* Λ)
      (G : Sheaf (Scheme.smallEtaleTopology Y.left) (ModuleCat.{u + 1} Λ))
      (hG : Scheme.IsFiniteLocallyConstantSheaf G)
      (b₀ : Module.Basis (Fin n) Λ
        (((Scheme.pointSmallEtale t).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj G)),
      (∀ g, LinearMap.toMatrix b₀ b₀ (hG.galoisRep t π g) = (A g).map φ) →
      torsionCompactEulerCharacteristic Λ Y.hom G =
        compactEulerCharacteristic k ℓ Y (lisseComplex ℓ Y.left F)

/-- **The lattice-reduction model from the comparison through the fundamental group.**
`MonodromyLatticeEulerCharacteristicStatement` implies `LatticeReductionModelStatement`.

Let `X`, `U`, `F`, `E`, `b`, `A`, `Λ` and `φ` be as in `LatticeReductionModelStatement`, and
`K` the function field of `X`. The open `U` is a regular connected separated scheme of finite
type over `k`. Let `t` be the geometric point of `U` over its generic point with values in an
algebraic closure of `K^sep`, and `π` a fundamental group at `t`. As `U` is normal and
connected, `Gal(K^sep/K) → π` is surjective (SGA 1, Exposé V, Proposition 8.2, p. 117), and the
generic monodromy of `F` is its monodromy at `t` restricted along this map. So every `g ∈ π`
acts on `F_t`, in the basis given by `b`, by the matrix `A σ` of any `σ ∈ Gal(K^sep/K)` above
`g`; this matrix has entries in `𝒪_E` and does not depend on `σ`. Since `Λ` is finite, `φ`
kills the maximal ideal of `𝒪_E`, so `π` acts on `T ⊗_{𝒪_E, φ} Λ`, for `T` the `𝒪_E`-span of
the basis, through a finite quotient; let `G` be the corresponding finite locally constant sheaf.
In the basis `1 ⊗ b_i`, `g ∈ π` acts on `G_t` by `φ (A σ)`, and the generic Galois module of `G`
is this stalk with `Gal(K^sep/K)` acting through `π`, so `σ` acts on it by `φ (A σ)`.
`MonodromyLatticeEulerCharacteristicStatement`, applied to `U`, `t`, `π` and `G`, gives
`χ_c(U_k̄, G) = χ_c(U_k̄, F)`. -/
def LatticeReductionModelReductionStatement : Prop :=
  MonodromyLatticeEulerCharacteristicStatement.{u} → LatticeReductionModelStatement.{u}

end Langlands.Henniart.Laumon
