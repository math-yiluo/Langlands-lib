# Imaginary-axis continuation of relative Eisenstein series

Module `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationProof`. Its theorem
`Langlands.Global.relativeEisensteinImaginaryContinuation` proves the Library statement
`Langlands.Global.RelativeEisensteinImaginaryContinuationStatement` (module
`Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationStatement`) without hypotheses.
The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Statement proved

Take a number field \(F\), an affine group scheme \(G\) over \(F\), locally of finite type, with
a standard parabolic family `fam`, standard indices \(L\le J\) (`hLJ`) and a presentation
`t : NestedLeviParabolic fam L J` of \(P_L\) as the inverse image of a parabolic subgroup of the
Levi \(M_J\). Let \(K\subseteq G(\mathbb A)\) be a maximal compact subgroup with the Iwasawa
property for \(P_L\) (`hKL`) and for the minimal standard parabolic, whose inverse images in all
standard Levi subgroups are maximal compact. Let `rho` be a closed matrix representation of
\(G\), `hsmooth` a smoothness witness, and \(\psi\in\mathcal A^2_{P_L}\)
(`IsSquareIntegrableInducedForm K … (fam.p L) (fam.iU L) (fam.l L) ψ`). Then there are a
function \(E\) of \(\mu\in X^*(P_L)\otimes\mathbb C\) with values in functions on
\(G(\mathbb A)\) and a set \(D\) of parameters such that:

1. \(D\) contains every imaginary parameter, `Set.range (imaginaryParameter F (fam.P L)) ⊆ D`;
2. \(\mu\mapsto E(\mu)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D\),
   for every \(g\);
3. for some \(R\), whenever the parameter `fam.intrinsicNestedParameterEquiv hLJ μ` of the
   intrinsic parabolic \(P_L\cap M_J\) of \(M_J\) is \(R\)-regular for its intrinsic root
   presentation, the relative series
   \(\sum_{\gamma\in P_L(F)\backslash P_J(F)}\psi_\mu(\gamma g)\) is absolutely summable at every
   \(g\) and \(E(\mu)\) is its sum;
4. at every imaginary parameter \(\mu\), \(E(\mu)\) is automorphic on
   \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\) for \(K_\infty=K\cap G(\mathbb A_\infty)\)
   and `rho`.

The [statement page](AdelicRelativeEisensteinImaginaryContinuationStatement.md) explains the
notation, the identification of the relative series with Eisenstein series of \(M_J\), the
choice of compact subgroup and the correspondence with the sources.

## Proof

The proof is one term that applies Library theorems; it contains no other argument. All names
are in the namespace `Langlands.Global`.

```lean
relativeEisensteinImaginaryContinuationReduction eisensteinImaginaryAxisHolomorphy
  relativeEisensteinHolomorphyAutomorphy
```

1. `relativeEisensteinImaginaryContinuationReduction` (module
   `Langlands.Global.AdelicRelativeEisensteinImaginaryContinuationReduction`) proves
   `RelativeEisensteinImaginaryContinuationReductionStatement`, the implication
   \[
     \texttt{EisensteinImaginaryAxisHolomorphyStatement}\to
     \texttt{RelativeEisensteinHolomorphyAutomorphyStatement}\to
     \texttt{RelativeEisensteinImaginaryContinuationStatement}.
   \]
   Its [page](AdelicRelativeEisensteinImaginaryContinuationReduction.md) describes the
   argument. The first premise, with the Library's meromorphic continuation and absolute
   convergence of Eisenstein series, gives `EisensteinImaginaryContinuationStatement` through
   `eisensteinImaginaryContinuationBridge`. The reduction then works with the intrinsic
   presentation `t.intrinsicPresentation hLJ` of \(P_L\cap M_J\) in \(M_J\) and the inverse
   image \(K_M\) of \(K\) in \(M_J(\mathbb A)\). The normalized slices of \(\psi\) along \(M_J\)
   are square-integrable induced forms of \(P_L\cap M_J\)
   (`StandardParabolicFamily.nestedLeviSquareIntegrableInduction` at the origin of the relative
   split coordinates). `NestedLeviParabolic.relativeEisensteinContinuation` then gives \(E\),
   \(D\) and \(R\) satisfying items 1–3. Since the ambient parabolic morphism of the intrinsic
   presentation is `fam.intrinsicNestedParabolicHom hLJ`, its regularity condition is exactly the
   one of item 3. Item 4 is the second premise applied to the same data, to \(\psi\) (which is
   automorphic on \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\) as part of
   \(\psi\in\mathcal A^2_{P_L}\)), to \(E\), \(D\) and the agreement of item 3, at the imaginary
   parameters, which lie in \(D\) by item 1.
2. `eisensteinImaginaryAxisHolomorphy` (module
   `Langlands.Global.AdelicEisensteinImaginaryHolomorphyProof`) proves
   `EisensteinImaginaryAxisHolomorphyStatement` (Lapid 2011, Proposition 6): every pointwise
   meromorphic continuation of the Eisenstein series of a square-integrable induced form agrees
   on the common domain of holomorphy with one whose domain of holomorphy contains the
   imaginary axis. Its [page](AdelicEisensteinImaginaryHolomorphyProof.md) describes its
   proof, from the description of the singularities of Eisenstein series along root
   hyperplanes and Lapid's bound (19) for wave packets.
3. `relativeEisensteinHolomorphyAutomorphy` (module
   `Langlands.Global.AdelicRelativeEisensteinHolomorphyAutomorphyProof`) proves
   `RelativeEisensteinHolomorphyAutomorphyStatement`: for the same data, with \(\psi\) only
   automorphic on \(U_L(\mathbb A)M_L(F)\backslash G(\mathbb A)\), a pointwise meromorphic
   function with domain of holomorphy \(D\) that agrees with the relative Eisenstein series on a
   regular region takes values at the points of \(D\) that are automorphic on
   \(U_J(\mathbb A)M_J(F)\backslash G(\mathbb A)\). Its
   [page](AdelicRelativeEisensteinHolomorphyAutomorphyProof.md) describes its proof, through
   Eisenstein series on \(M_J\) for the normalized Levi slices and the slice criterion for
   automorphy.

The universes match: the target and both premises are stated for number fields
\(F\) in `Type`, and `eisensteinImaginaryAxisHolomorphy` has exactly the type of the first
premise of the reduction.

## Sources

The composition is internal to the Library. The mathematics follows the sources cited by the
statement page:

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*, in
  *On Certain L-Functions*, Clay Mathematics Proceedings 13, American Mathematical Society
  (2011), pp. 309–331: Proposition 6 (§8, p. 329), holomorphy of the Eisenstein series of
  \(\varphi\in\mathcal A^2_P\) on \(i\mathfrak a_P^*\), here applied to the Levi \(M_J\) and the
  parabolic \(P_L\cap M_J\).
- J. Bernstein and E. Lapid, *On the meromorphic continuation of Eisenstein series*, Journal of
  the American Mathematical Society 37 (2024), 187–234: Theorem 2.3 (1) and (6) (p. 191),
  meromorphic continuation, automorphy of regular values and singularities along root
  hyperplanes, applied to \(M_J\). [Bernstein–Lapid](https://doi.org/10.1090/jams/1020)
- C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge
  Tracts in Mathematics 113, Cambridge University Press (1995): I.2.17 (pp. 37–38), automorphic
  forms on \(U(\mathbb A)M(F)\backslash G(\mathbb A)\) and their slices along \(M\).

## Scope

The theorem concerns one pair of nested standard parabolics \(P_L\subseteq P_J\) and one
\(\psi\in\mathcal A^2_{P_L}\) at a time. Holomorphy and automorphy are asserted on the imaginary
axis only through items 1 and 4; item 4 is stated at imaginary parameters, although the second
premise gives automorphy at every point of \(D\).
