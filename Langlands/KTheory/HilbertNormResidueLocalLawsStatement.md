# Continuity and nondegeneracy of the arithmetic Hilbert symbol

The module `Langlands.KTheory.HilbertNormResidueLocalLawsStatement` defines
the proposition `Langlands.KTheory.HilbertNormResidueLocalLawsStatement.{u}`.
The file states it and contains no proof of it.

## Statement

For every field `F : Type u` in an arbitrary universe `u`, with
`[ValuativeRel F]`, `[TopologicalSpace F]` and
`[IsNonarchimedeanLocalField F]`, every positive natural number `n` (given as
`[NeZero n]`) and every `hζ : (primitiveRoots n F).Nonempty`, put

- `s = hilbertNormResiduePairing hζ : Fˣ →* Fˣ →* rootsOfUnity n F`, the
  arithmetic Hilbert norm-residue symbol `(a, b)ₙ` as a bimultiplicative
  pairing (module `Langlands.KTheory.HilbertNormResiduePairing`). Its value
  `hilbertNormResidue hζ a b` is the Kummer character of `b` evaluated at the
  arithmetic Artin automorphism `σ_a` of `a`, so it is `σ_a(β) / β` for any
  `n`-th root `β` of `b` (module `Langlands.KTheory.HilbertNormResidue`);
- `q = pairingOnUnitPowerQuotient n s`, the pairing that `s` induces on
  `UnitsModPow F n = Fˣ/Fˣⁿ` in both arguments (module
  `Langlands.KTheory.HilbertPowerQuotient`). On the classes of units `a` and
  `b` its value is `s a b` (`pairingOnUnitPowerQuotient_mk`).

The proposition is the conjunction of three assertions:

1. `Continuous (fun p : Fˣ × Fˣ ↦ s p.1 p.2)`: the symbol `(a, b)ₙ` is
   jointly continuous in `(a, b)`;
2. `Function.Injective q`;
3. `Function.Injective q.flip`.

## Topologies

The units `Fˣ` carry Mathlib's topology on the units of a topological monoid,
`Units.instTopologicalSpaceUnits`: it is induced by
`Units.embedProduct : Fˣ → F × Fᵐᵒᵖ`, `u ↦ (u, op u⁻¹)`, so it is the
coarsest topology for which both `u ↦ u` and `u ↦ u⁻¹` are continuous into
`F`. A nonarchimedean local field has an instance `ContinuousInv₀ F`
(inversion is continuous at every nonzero point), so by
`Units.isEmbedding_val₀` this unit topology is the subspace topology of
`Fˣ = F \ {0}` in `F`. The domain `Fˣ × Fˣ` of assertion 1 has the product
topology.

The target `rootsOfUnity n F` is a subgroup of `Fˣ`, and its type carries
the subspace topology of `Fˣ`. It is finite and `Fˣ` is Hausdorff, so this
topology is discrete. Assertion 1 therefore says that `(a, b)ₙ` is locally
constant on `Fˣ × Fˣ`.

## Nondegeneracy in Lean

The map `q` is a group homomorphism from `UnitsModPow F n` to the group of
characters `UnitsModPow F n →* rootsOfUnity n F`, and `q.flip` (Mathlib's
`MonoidHom.flip`) is the same pairing with its arguments exchanged. A group
homomorphism is injective exactly when its kernel is trivial. Since every
class in `UnitsModPow F n` is the class of a unit, assertion 2 says: if
`(a, b)ₙ = 1` for every `b : Fˣ`, then `a` is an `n`-th power in `Fˣ`, that
is, it lies in `Langlands.GaloisCohomology.unitsPow F n`. Assertion 3 says
the same with the arguments exchanged: if `(a, b)ₙ = 1` for every `a : Fˣ`,
then `b` is an `n`-th power. Assertions 2 and 3 together say that the
pairing `q` on `Fˣ/Fˣⁿ` has trivial left and right kernels, which is what
nondegeneracy means here.

The proposition does not assert that `q` or `q.flip` is surjective onto the
character group `UnitsModPow F n →* rootsOfUnity n F`, and it does not
assert that `Fˣ/Fˣⁿ` is finite. Surjectivity follows from assertion 2 and
that finiteness: a finite abelian group `A` of exponent dividing `n` has
exactly `|A|` homomorphisms into the cyclic group `rootsOfUnity n F` of order
`n`, so an injective homomorphism from `A` into its character group is
bijective.

## Scope

The field may have characteristic zero or positive characteristic. The
hypothesis `hζ` forces the characteristic of `F` not to divide `n`, since in
characteristic `p` there is no primitive root of unity of order divisible by
`p`. No condition is imposed on the residue characteristic, so the wild case
in mixed characteristic, where the residue characteristic divides `n`, is
included. The case `n = 1` is included and is trivial.

## Sources

The proposition collects standard properties of the `n`-th power norm-residue
(Hilbert) symbol. Each part is either stated in the sources below or derived
from them as described.

- John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
  Studies 72 (1971), Remark 15.10, printed p. 152, literature ID
  `milnor-1971-introduction-algebraic-k-theory`. With `K` the extension of
  `F` obtained by adjoining the `n`-th roots of all elements of `F*`, Kummer
  theory identifies `G = Gal(K/F)` with `Hom(F*, μₙ)`, `σ` corresponding to
  `β ↦ σ(ⁿ√β)/ⁿ√β`. The composite `F* → F*/norm K* ≅ G ≅ Hom(F*, μₙ)` with
  the reciprocity isomorphism is adjoint to the norm-residue pairing. This
  gives the pairing and the order of its arguments. Milnor does not state
  in this remark that the pairing is nondegenerate on `F*/F*ⁿ`.
- Milnor, §16, printed p. 156: for a completion `F_v` of a number field that
  is a local field or `ℝ`, the `m(v)`-th power norm-residue symbol, where
  `m(v)` is the number of roots of unity in `F_v`, is a continuous Steinberg
  symbol. That is joint continuity for this one exponent, and only in
  characteristic zero.
- Jürgen Neukirch, *Algebraic Number Theory*, Grundlehren der mathematischen
  Wissenschaften 322 (1999), literature ID
  `neukirch-1999-algebraic-number-theory`. There a local field is a field
  that is complete for a discrete valuation and has a finite residue field,
  of either characteristic (Chapter II, §5, printed p. 134). Chapter V, §3,
  printed p. 333 assumes that the local field `K` contains the `n`-th roots
  of unity and that `n` is prime to the characteristic of `K`. With
  `L = K(ⁿ√K*)`, class field theory gives `G(L|K) ≅ K*/K*ⁿ`, and Kummer
  theory gives `Hom(G(L|K), μₙ) ≅ K*/K*ⁿ`. Evaluation therefore defines
  "a nondegenerate bilinear pairing" `K*/K*ⁿ × K*/K*ⁿ → μₙ`, the Hilbert
  symbol, with `(a, K(ⁿ√b)|K) ⁿ√b = (a, b) ⁿ√b`. This is Proposition (3.1):
  the norm-residue symbol of the first argument acts on an `n`-th root of the
  second, as in `hilbertNormResidue`. Proposition (3.2)(vi), printed p. 334,
  restates nondegeneracy in the first argument: if `(a, b) = 1` for all `b`,
  then `a ∈ K*ⁿ`. Assertions 2 and 3 are this nondegeneracy in both
  arguments.
- Joint continuity for every `n` is derived as follows. By Neukirch,
  Chapter V, Proposition (1.5), printed p. 322, under the same hypotheses
  `N_{L|K} L* = K*ⁿ`. By Theorem (1.4), printed p. 321, the norm groups of
  finite abelian extensions of `K` are open subgroups of finite index in
  `K*`, so `Fˣⁿ` is open in `Fˣ`. The symbol is trivial whenever either
  argument is an `n`-th power. It is therefore constant on each open set
  `aFˣⁿ × bFˣⁿ`, hence locally constant and continuous.

The Library's symbol uses the arithmetic normalization of the Artin map.
Replacing the reciprocity map by its inverse replaces the symbol by its
pointwise inverse, which changes none of the three assertions.
