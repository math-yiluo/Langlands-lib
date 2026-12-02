# Same-level coefficient lifting: proof of `RationalCuspidalFixedCoefficientLiftingStatement`

Module: `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalFixedCoefficientLiftingProof`,
namespace `Langlands.HarishChandraSchwartz`.

## Result

`Langlands.HarishChandraSchwartz.rationalCuspidalFixedCoefficientLifting :
RationalCuspidalFixedCoefficientLiftingStatement.{u, uV}`

The statement and its correspondence with Waldspurger 2003 (VIII.5, printed p. 332) are in
`RationalCuspidalCentralStatements.md`. It says: let `F` be a nonarchimedean local field (of
either characteristic) and `G` a connected reductive group over `F` with a maximal split torus
`i` and a generic cocharacter `ν`. Let `K` be a compact open subgroup of `G(F)` with
`G(F) = P₀(F) K` and `ρ` a closed matrix representation; these fix the actual Schwartz space
`RationalSchwartzSpace hKc hPK ρ`. Let `s` be a split component with point image
`A_G(F) = (rationalPoints.map s).range`, `muA` a Haar measure on `A_G(F)`, `mu` a Haar measure on
the Borel quotient `G(F) ⧸ A_G(F)` and `χ` a continuous unitary character of `A_G(F)`. Let `H` be
a compact open subgroup of `G(F)` and `ω` a class in
`discreteSeriesCentralFixed A_G(F) _ mu χ H`: a discrete-series class, in the carrier universe
`uV`, on which `A_G(F)` acts by `χ` and which has a nonzero `H`-fixed vector. Then every
`H`-bi-invariant function `f` in the coefficient space of the canonical representative
`ω.val.out.obj` lies in `rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H`: there is a
cuspidal Schwartz function `φ`, bi-invariant under the same `H`, whose central integral
`p_χ(φ)(g) = ∫ χ(a)⁻¹ φ(a g) d muA(a)` is `f`.

The theorem has the complete closed proposition as its type. It keeps the field universe `u`
independent of the representation-carrier universe `uV`. It covers both characteristics and
includes nonsplit, non-quasi-split and relative-rank-zero groups. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

The Lean term is one application:

```
DiscreteCoefficientCuspLift.rationalCuspidalFixedCoefficientLifting_of_joint
  BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
  rationalSchwartzConstantTermConvergence
```

It combines three results of the Library.

1. `Langlands.BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence :
   JointSpecialCompactBasisExistenceStatement.{u}` (module
   `Langlands.BruhatTits.SpecialCompact.JointBasisProof`): for every connected reductive group
   over every nonarchimedean local field, maximal split torus and generic cocharacter, there is a
   special compact subgroup with its simultaneous standard basis, standard-Levi inheritance,
   Iwasawa products and Cartan comparisons (Renard V.5.1–V.5.2).
2. `rationalSchwartzConstantTermConvergence :
   RationalSchwartzConstantTermConvergenceStatement.{u}` (module
   `RationalSchwartzConstantTermConvergenceProof`): for every `φ` in the actual Schwartz space,
   every proper standard parabolic `P_J = M_J U_J`, every Haar measure on `U_J(F)` and all
   `x, y ∈ G(F)`, the function `v ↦ φ(x v y)` is integrable on `U_J(F)`.
3. `DiscreteCoefficientCuspLift.rationalCuspidalFixedCoefficientLifting_of_joint` (module
   `RationalDiscreteCoefficientCuspLift`): the implication from the two propositions above to
   `RationalCuspidalFixedCoefficientLiftingStatement.{u, uV}`.

The mathematical argument is in item 3 and is described in
`RationalDiscreteCoefficientCuspLift.md`. In outline, for the data of the statement:

- `exists_constantTermPremises_of_joint` extracts from item 1 a compact subgroup `K0` with
  `SimultaneousStandardBasisAt i ν K0` and `FiniteCartanCovering F i ν K0`, the structural data
  of Waldspurger's Corollary III.1.2.
- The discrete-series class supplies `IsSquareIntegrableModCentralSubgroup` for the canonical
  representative `ω.val.out.obj` and the quotient Haar measure `mu`. Its first conjunct,
  `IsAdmissible`, is used in the coefficient decay bound and in radical vanishing, where
  admissibility of the representation and its contragredient gives admissible normalized
  Jacquet modules. Membership in `discreteSeriesCentralFixed` also gives the action of `A_G(F)`
  by `χ`.
- `exists_cuspidal_lift` produces the explicit function `φ = m⁻¹ · f · c`. Here `G¹` is
  `rationalCommonNormKernel G`, `c` is the transversal cutoff `transversalCutoff G¹ A_G(F)`
  pulled back from `G(F) ⧸ G¹` (the indicator of one `G¹`-coset in each coset of
  `G¹ A_G(F)`, a finite union of cosets since `G(F) ⧸ G¹ A_G(F)` is finite), and
  `m = muA(A_G(F) ∩ G¹)` is the central mass for the given Haar measure `muA`; it is positive
  and finite because `A_G(F) ∩ G¹` is open and compact in `A_G(F)`. The product `f c` is a
  Schwartz function by the rapid decay of coefficients of square-integrable representations
  (Corollary III.1.2, with `K0`) and Waldspurger III.7. It is cuspidal: coefficients of a
  representation that is square integrable modulo `A_G(F)` are integrably cuspidal along every
  proper standard radical, which uses item 2, and `c` is constant on every translate `x U y`
  because the radical lies in `G¹`. The central integral is `p_χ(f c) = m f`, since
  `f(a g) = χ(a) f(g)` and `a ↦ c(a g)` is the indicator of a translate of `A_G(F) ∩ G¹`; hence
  `p_χ(φ) = f`.
- A compact subgroup `H` lies in `G¹`, so `c` is `H`-bi-invariant, and `φ` is `H`-bi-invariant
  whenever `f` is. Thus `φ` lies in `rationalCuspidalLevel hKc hPK ρ H` and `f = p_χ(φ)` lies in
  the raw level image at `H`.

The cutoff preserves the level by its `G¹`-invariance. The factor `m⁻¹` is the inverse of the
given Haar mass on `A_G(F) ∩ G¹`.

## Dependencies

The three imported modules, `RationalDiscreteCoefficientCuspLift`,
`RationalSchwartzConstantTermConvergenceProof` and
`Langlands.BruhatTits.SpecialCompact.JointBasisProof`, are in the Library. Together with a proof
of `RationalCuspidalCentralProjectionFiniteStatement`, this theorem is the second premise of
`RationalCuspidalCentralProjectionFiniteStatement.fixedCoefficientFiniteness` (module
`RationalCuspidalCentralStatements`).

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après Harish-Chandra)*,
J. Inst. Math. Jussieu 2 (2003), 235–333. The retained original has literature ID
`waldspurger-2003-plancherel` and SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

In VIII.5, printed p. 332, Waldspurger uses the inclusion of the `H × H`-invariant coefficients
of the classes in `E₂(G)^H_χ` into `p_χ(°C_H)`. He obtains `A₂(G)_χ ⊂ p_χ(°C(G))` in VIII.4.2
from wave packets (Theorem VII.2.5) and Fourier inversion on the central-character fibre.
In VIII.5 he invokes `G × G`-equivariance of `p_χ` to pass to the fixed level. The Lean proof
uses the Schwartz product construction of III.7 (printed p. 273), the rapid decay estimate of
Corollary III.1.2 (printed pp. 263–264) and radical vanishing to construct the lift at that
level. [Waldspurger 2003](https://doi.org/10.1017/S1474748003000082)
