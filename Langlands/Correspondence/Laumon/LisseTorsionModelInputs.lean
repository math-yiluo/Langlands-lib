import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.AdicEulerPoincareInputs
import Langlands.Sheaf.PointActionModules

/-!
# Lattice reductions of lisse ℓ-adic sheaves on a curve

`Langlands.Henniart.Laumon.LisseTorsionModelStatement` (module
`Langlands.Correspondence.Laumon.AdicEulerPoincareInputs`) asks for a finite coefficient model of
a lisse `ℓ`-adic sheaf `F` on a nonempty open `U` of a smooth integral curve over a finite field:
a finite locally constant sheaf `F₀` of modules over a finite field `Λ` of characteristic `ℓ`
with the rank, the compact-support Euler characteristic and the Swan conductors of `F`. The
model on the open `U` used here is the stable-lattice construction: the reduction of a lattice
stable under the monodromy of `F`. In the sources, Raynaud 1965, §4, remark (a), p. 135,
compares the Grothendieck classes of the reductions modulo `ℓ` of two free `ℤ_ℓ[G]`-lattices
with the same rational character, for a finite group `G`; Laumon 1987, Théorème (2.2.1.2),
p. 156, is the downstream `ℓ`-adic Euler–Poincaré formula, whose reduction in the Library
(`AdicEulerPoincareReductionStatement`) uses the model.

This module defines what it means for `F₀` to be such a reduction, at the generic point of `U`,
and splits the statement into four inputs about it:

* `torsionGenericMonodromy Λ U F₀`: the representation of `Gal(K(C)^sep/K(C))` on the fibre at
  the geometric point `Spec K(C)^sep` of the pullback of `F₀` to the generic point `Spec K(C)`;
* `IsLatticeReduction Λ U ℓ F F₀`: in suitable bases, the generic monodromy of `F` is given by
  matrices over the ring of integers `𝒪_E` of a finite extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ`,
  and that of `F₀` by their images under a ring homomorphism `𝒪_E → Λ`;
* `LisseLatticeReductionStatement`: lattice reductions exist, and constant sheaves are lattice
  reductions of `ℚ̄_ℓ`;
* `LatticeReductionRankStatement`, `LatticeReductionSwanStatement` and
  `LatticeReductionEulerCharacteristicStatement`: a lattice reduction has the rank, the Swan
  conductors and the compact-support Euler characteristic of the sheaf;
* `LisseTorsionModelReductionStatement`: the four inputs imply `LisseTorsionModelStatement`.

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

section LatticeReduction

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U]

/-- The **generic Galois module** of an étale sheaf `F` of `Λ`-modules on a nonempty open `U` of
an integral scheme `C`: the fibre of the pullback of `F` along the generic point
`Spec K(C) → U` (`curveGenericPoint`) at weil-conjectures's Galois point
`Spec K(C)^sep → Spec K(C)` (`AlgebraicGeometry.Scheme.galoisPoint`), with the action of
`Gal(K(C)^sep/K(C))` by transport of structure (`AlgebraicGeometry.Scheme.galoisPointAct`), as a
`Λ`-linear representation (`Langlands.Sheaf.PointActionModules.sheafFiberRep`). Laumon 1987,
Remarque (2.1.2.1), p. 152, identifies `ℚ̄_ℓ`-sheaves on the generic point `η` of a henselian
trait with representations of its Galois group `G` by the fibre functor at `η̄`; this is the same
fibre functor at the generic point of `U`, with finite coefficients. -/
def torsionGenericMonodromy (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    Rep.{u + 1} Λ Gal(SeparableClosure C.functionField/C.functionField) :=
  (Langlands.Sheaf.PointActionModules.sheafFiberRep
      (Scheme.galoisPoint C.functionField (SeparableClosure C.functionField))
      (Scheme.galoisPointAct C.functionField (SeparableClosure C.functionField)) Λ).obj
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F)

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- **`F₀` is the reduction of a lattice of `F`**, at the generic point. There are a finite
extension `E` of `ℚ_ℓ` inside `ℚ̄_ℓ = PadicAlgCl ℓ`, a ring homomorphism `φ : 𝒪_E → Λ` from its
ring of integers `𝒪_E = PadicAlgCl.integers ℓ E`, a basis `b` of the generic monodromy
`genericMonodromy C U ℓ F` of `F` over `ℚ̄_ℓ`, a basis `b₀` of the generic Galois module
`torsionGenericMonodromy Λ U F₀` of `F₀` over `Λ`, both indexed by `Fin n`, and matrices
`A g` over `𝒪_E` for `g ∈ Gal(K(C)^sep/K(C))`, such that `g` acts on `F` by the matrix `A g`
in the basis `b` and on `F₀` by the matrix `φ (A g)` in the basis `b₀`.

Equivalently, the `𝒪_E`-span `T` of `b` is a lattice stable under the generic monodromy of `F`,
and the generic Galois module of `F₀` is `T ⊗_{𝒪_E, φ} Λ`. Laumon 1987, (2.1.2), p. 152, defines
the modules over the Galois group `G` of a henselian trait as continuous
`ℚ̄_ℓ`-representations defined over a finite extension of `ℚ_ℓ`. For a finite group `G`,
Raynaud 1965, §4, remark (a), p. 135, compares the Grothendieck classes of the reductions
modulo `ℓ` of two free `ℤ_ℓ[G]`-lattices with the same rational character. -/
def IsLatticeReduction (F : ProEtale.LisseSheaf ℓ U)
    (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) : Prop :=
  ∃ (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) (_ : FiniteDimensional ℚ_[ℓ] E)
    (φ : PadicAlgCl.integers ℓ E →+* Λ) (n : ℕ)
    (b : Module.Basis (Fin n) (PadicAlgCl ℓ) (genericMonodromy C U ℓ F))
    (b₀ : Module.Basis (Fin n) Λ (torsionGenericMonodromy Λ U F₀))
    (A : Gal(SeparableClosure C.functionField/C.functionField) →
      Matrix (Fin n) (Fin n) (PadicAlgCl.integers ℓ E)),
    ∀ g, LinearMap.toMatrix b b ((genericMonodromy C U ℓ F).representation g) =
        (A g).map (fun a ↦ algebraMap E (PadicAlgCl ℓ) a) ∧
      LinearMap.toMatrix b₀ b₀ ((torsionGenericMonodromy Λ U F₀).ρ g) = (A g).map φ

end LatticeReduction

set_option synthInstance.maxHeartbeats 400000 in
/-- **Lattice reductions exist.** Let `X` be a smooth integral curve over a finite field `k`,
`ℓ ≠ char k` a prime and `U ⊆ X` a nonempty open.

1. For every lisse `ℓ`-adic sheaf `F` on `U` there are a finite field `Λ` of characteristic `ℓ`
   and a finite locally constant étale sheaf `F₀` of `Λ`-modules on `U` that is a lattice
   reduction of `F` (`IsLatticeReduction`).
2. For every finite field `Λ` of characteristic `ℓ`, the constant sheaf `Λ_U`
   (`constantTorsionSheaf`) is finite locally constant and a lattice reduction of the constant
   lisse sheaf `ℚ̄_ℓ` (`AlgebraicGeometry.ProEtale.LisseSheaf.unit`).

The first clause is the stable-lattice construction of the model used here: the monodromy of
`F` is a continuous representation of the fundamental group of `U`, defined over a finite
extension `E` of `ℚ_ℓ` (Laumon 1987, (2.1.2) and Remarque (2.1.2.1), p. 152, record the same
description for the Galois group of a henselian trait); the group is compact, so it stabilizes
an `𝒪_E`-lattice `T`, and `T/𝔪_E T` is a continuous representation of the fundamental
group on a finite `Λ`-vector space, `Λ = 𝒪_E/𝔪_E`, which is the generic Galois module of a
finite locally constant sheaf on the normal connected scheme `U`. In the second clause the
monodromy of `ℚ̄_ℓ` and the Galois module of `Λ_U` are trivial of dimension `1`, and one may take
`E = ℚ_ℓ`, `n = 1`, `A g = 1` and `φ : ℤ_ℓ → 𝔽_ℓ ⊆ Λ`. -/
def LisseLatticeReductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U],
    (∀ F : ProEtale.LisseSheaf ℓ U,
      ∃ (Λ : Type (u + 1)) (_ : Field Λ) (_ : Finite Λ), ringChar Λ = ℓ ∧
        ∃ F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ),
          Scheme.IsFiniteLocallyConstantSheaf F₀ ∧ IsLatticeReduction Λ U ℓ F F₀) ∧
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ = ℓ →
      Scheme.IsFiniteLocallyConstantSheaf (constantTorsionSheaf Λ U) ∧
        IsLatticeReduction Λ U ℓ (ProEtale.LisseSheaf.unit ℓ) (constantTorsionSheaf Λ U)

/-- **A lattice reduction has the same rank.** Let `U` be a nonempty open of an integral scheme
`C`, `Λ` a field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` an étale sheaf of `Λ`-modules on `U`
that is a lattice reduction of `F`. Then the dimension `torsionGenericRank Λ U F₀` of the stalk of
`F₀` at the geometric generic point `Spec K(C)^sep → U` is the rank `lisseRank ℓ U F` of `F`, the
dimension of its stalk at the geometric generic point of the scheme `U` (`genericStalk`).

Both bases in `IsLatticeReduction` have `n` elements. The generic Galois module of `F₀` is the
stalk of `F₀` at `Spec K(C)^sep → U`. The generic monodromy of `F` is its stalk at the geometric
point `Spec (AlgebraicClosure K(C)^sep) → U` over the generic point, and stalks of an `ℓ`-adic
sheaf at two geometric points over the same point are isomorphic. -/
def LatticeReductionRankStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (ℓ : ℕ) [Fact ℓ.Prime]
    (Λ : Type (u + 1)) [Field Λ] (F : ProEtale.LisseSheaf ℓ U)
    (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)),
    IsLatticeReduction Λ U ℓ F F₀ → torsionGenericRank Λ U F₀ = lisseRank ℓ U F

set_option synthInstance.maxHeartbeats 400000 in
/-- **A lattice reduction has the same Swan conductors.** Let `U` and `W` be nonempty opens of an
integral scheme `C`, `Q` an ideal of the integral closure of `Γ(C, W)` in `K(C)^sep`, `D` a
completion datum at `Q` (`PlaceCompletionDatum`) and `ℓ` a prime that is nonzero in `K(C)`. Let
`Λ` be a finite field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` an étale sheaf of `Λ`-modules on
`U` that is a lattice reduction of `F`. Then the Swan conductor `torsionCompletionSwan Λ F₀ D` of
the local Galois module of `F₀` at `Q` is the Swan conductor `completionSwan U ℓ F D` of the local
monodromy of `F` at `Q`, both computed with `D`.

The local Galois module at `Q` of `F₀`, and the local monodromy at `Q` of `F`, are the
restrictions of the generic ones to the decomposition group `Gal(K(C)^sep/K_Q)`. Since a ring
homomorphism `𝒪_E → Λ` to a finite field has kernel `𝔪_E`, `Λ` has characteristic `ℓ`. The
datum `D` embeds `K_Q` into `κ((t))`, so the characteristic `p` of the finite field `κ` is that of
`K(C)`, and `p ≠ ℓ`. For `v > 0` the upper ramification group `G^v` of `κ((t))`, acting through
the isomorphism of `D`, lies in the wild inertia group `P`, a pro-`p` group, which acts through a
finite quotient (Laumon 1987, Lemme (2.1.2.2), p. 152); so `G^v` acts on the lattice `T` through
a finite `p`-group `H`. The average `e = |H|⁻¹ Σ_{h ∈ H} h` is an
idempotent matrix over `𝒪_E` whose image in `ℚ̄_ℓ` and in `Λ` projects onto the `G^v`-invariants,
so the invariants of `F` and of `F₀` have the same dimension. Laumon's Swan conductor
`s(V) = Σ_λ λ · dim V_λ` ((2.1.2.5), p. 152) is `∫_0^∞ codim V^{G^v} dv`, since
`V^{G^v} = ⊕_{λ < v} V_λ`; `torsionCompletionSwan` is the same integral for `F₀`. -/
def LatticeReductionSwanStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (U : C.Opens) [Nonempty U] (W : C.Opens) [Nonempty W]
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (D : PlaceCompletionDatum C W Q) (ℓ : ℕ) [Fact ℓ.Prime], ((ℓ : ℕ) : C.functionField) ≠ 0 →
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (F : ProEtale.LisseSheaf ℓ U)
      (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)),
      IsLatticeReduction Λ U ℓ F F₀ → torsionCompletionSwan Λ F₀ D = completionSwan U ℓ F D

set_option synthInstance.maxHeartbeats 400000 in
/-- **A lattice reduction has the same compact-support Euler characteristic.** Let `X` be a
smooth integral curve over a finite field `k`, `ℓ ≠ char k` a prime, `U ⊆ X` a nonempty open,
`Λ` a finite field, `F` a lisse `ℓ`-adic sheaf on `U` and `F₀` a finite locally constant étale
sheaf of `Λ`-modules on `U` that is a lattice reduction of `F`. Then
`χ_c(U_k̄, F₀) = χ_c(U_k̄, F)`: `torsionCompactEulerCharacteristic` of `F₀` is
`compactEulerCharacteristic` of `F` placed in degree `0` (`lisseComplex`).

This general lattice comparison uses perfectness and derived coefficient change for compactly
supported cohomology, with the `ℓ`-adic side computed by Weil realization. On the normal
connected scheme `U` a finite locally constant sheaf is determined by its generic Galois module,
so `F₀` is the sheaf `T ⊗_{𝒪_E, φ} Λ` of the lattice `T`. The complex `RΓ_c(U_k̄, T)` is a
perfect complex of `𝒪_E`-modules, `RΓ_c(U_k̄, T) ⊗_{𝒪_E} ℚ̄_ℓ` computes the compactly supported
cohomology of `F` and `RΓ_c(U_k̄, T) ⊗^L_{𝒪_E, φ} Λ` that of `F₀`, so both Euler
characteristics are the Euler characteristic of the perfect complex. Raynaud 1965, §4, p. 136,
illustrates reduction modulo `ℓ` in a special case: constant coefficients on a proper Galois
cover `C′ → C`, where he obtains his formula (3) for `𝔽_ℓ` from the character identity (4) for
free `ℤ_ℓ[G]`-lattices by remark (a). -/
def LatticeReductionEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U]
    (Λ : Type (u + 1)) [Field Λ] [Finite Λ] (F : ProEtale.LisseSheaf ℓ U)
    (F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)),
    Scheme.IsFiniteLocallyConstantSheaf F₀ → IsLatticeReduction Λ U ℓ F F₀ →
      torsionCompactEulerCharacteristic Λ (openOver X U).hom F₀ =
        compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F)

/-- **The reduction of the finite coefficient model to lattice reductions.** The existence of
lattice reductions `LisseLatticeReductionStatement` and the comparisons of rank, Swan conductors
and compact-support Euler characteristics `LatticeReductionRankStatement`,
`LatticeReductionSwanStatement` and `LatticeReductionEulerCharacteristicStatement` imply
`LisseTorsionModelStatement`.

For the first clause, a finite locally constant lattice reduction `F₀` of `F` is the model: the
Swan comparison applies to every `PointCompletionChoice`, since `ℓ ≠ char k` is nonzero in the
function field of `X`, a `k`-algebra. For the second clause, the Euler characteristic comparison
applied to `Λ_U` and `ℚ̄_ℓ` gives `χ_c(U_k̄, Λ_U) = χ_c(U_k̄, ℚ̄_ℓ)`, with `ℚ̄_ℓ` placed in
degree `0` isomorphic to the monoidal unit of `Dᵇc(U)⟦ℚ̄_ℓ⟧`. -/
def LisseTorsionModelReductionStatement : Prop :=
  LisseLatticeReductionStatement.{u} → LatticeReductionRankStatement.{u} →
    LatticeReductionSwanStatement.{u} → LatticeReductionEulerCharacteristicStatement.{u} →
    LisseTorsionModelStatement.{u}

end Langlands.Henniart.Laumon
