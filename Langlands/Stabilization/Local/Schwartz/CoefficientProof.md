# Height coefficients of compact tests and of their orbital classes

`Langlands.Stabilization.Local.Schwartz.coefficient` proves
`CoefficientStatement` of `Langlands.Stabilization.Local.Schwartz.Coefficient`,
with the same universe parameters. It is the pair of
`compactCoefficient : CompactCoefficientStatement` and
`orbitalClassCoefficient : ClassCoefficientStatement`. The proof uses only the
axioms `propext`, `Classical.choice` and `Quot.sound`.

## Source

C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, Progress in Mathematics 317, Birkhäuser, 2016, VIII.1.7
"Fonctions de Schwartz", printed pp. 950–952 (PDF pp. 390–392). Formula (2) on
printed p. 951 expresses $I^{\widetilde G}(\tilde\pi_{\tilde\lambda},\phi)$ for a
compactly supported $\phi$ as the finite sum
$\sum_X e^{\langle\tilde\lambda,X\rangle}I^{\widetilde G}(\tilde\pi,X,\phi)$, with
the coefficients given by (1), and remarks that the sum has only finitely many
nonzero terms. The same page defines Schwartz functions by the rapid decay of
(3) and the function (4). MW give no proof of (2). The Lean proof below is the
direct verification sketched in the section "Why it holds" of
`Coefficient.md`.

## Notation

As in `Coefficient.md`, `D : HeightChart G Λ` is a chart with height
$L(g)=\texttt{D.origin}+\texttt{D.linear}(g)$, and `D.slice X` multiplies by
the indicator of the fibre $L=X$. For $b:\Lambda\to\mathbf C$,
`heightMultiply D.linear D.loc D.origin b` (from
`Langlands.Stabilization.Local.HeightCutoff`) multiplies a compact test by
$b\circ L$. For a distribution $T$ and a compact test $\phi$, write
$c(X)=\texttt{heightCoefficient D T (D.includeTest φ) X}=T(1_{L=X}\phi)$.

## The Lean proof

1. **Finitely supported families decrease rapidly**
   (`rapidlyDecreasing_of_finite`). If $c$ has finite support $F$, then for a
   real linear form $l$ and an exponent $N$ the bound
   $|l(x)|^N\|c(x)\|\le\sum_{y\in F}|l(y)|^N\|c(y)\|$ holds for every $x$: the
   left side is $0$ off $F$ and is one of the nonnegative summands on $F$.

2. **Slices as height multipliers** (`slice_includeTest`). The slice of
   `D.includeTest φ` at $X$ is `heightMultiply` of $\phi$ by the indicator of
   $X$. Both are $g\mapsto 1_{L(g)=X}\,\phi(g)$; the proof compares them
   pointwise by cases on $L(g)=X$.

3. **A finite expansion** (`exists_slice_expansion`,
   `exists_heightCoefficient_expansion`). `heightMultiply_expansion` of
   `Langlands.Stabilization.Local.HeightCutoffProof` gives a finite set
   $S\subset\Lambda$ with $(b\circ L)\phi=\sum_{x\in S}b(x)\,1_{L=x}\phi$ for
   every $b$. Here $S$ contains the finitely many values of the locally constant
   height on the compact support of $\phi$. For $X\notin S$, taking $b=1_{\{X\}}$
   makes every summand vanish, so the slice at $X$ is $0$. Applying a
   distribution $T$ gives $T((b\circ L)\phi)=\sum_{x\in S}b(x)c(x)$, and
   $c(X)=0$ for $X\notin S$.

4. **The complex twist as a multiplier** (`complexTrace_eq_heightMultiply`).
   The twisted trace `complexTrace D dg ρ hρ A l` at $\phi$ equals
   $T\bigl((e^{l}\circ L)\phi\bigr)$, where $T$ is `twistedDistribution dg ρ hρ A`.
   The scalar $e^{l(\text{origin})}$ in front of $A$ comes out by
   `BaseChange.twistedDistribution_smul`. The kernel of `complexCharacter D l` is
   open, being the preimage under the locally constant height of a set.
   So `BaseChange.twistedDistribution_twist_eq_comp` turns the twist of $\rho$
   into multiplication of the test by the character. Finally
   $e^{l(\text{origin})}e^{l(\texttt{D.linear}(g))}=e^{l(L(g))}$.

5. **The compact statement** (`compactCoefficient`). Fix $S$ as in step 3 for
   $T$ and $\phi$.
   - The set of heights with a nonzero slice lies in $S$, hence is finite.
   - For a complex form $l$, steps 4 and 3 with $b=e^{l}$ give
     $\sum_{x\in S}e^{l(x)}c(x)$. The family $X\mapsto e^{l(X)}c(X)$ is
     supported in $S$, so this finite sum is its `finsum`
     (`finsum_eq_sum_of_support_subset`).
   - For $\mu$ in the imaginary torus,
     `Spectral.imaginaryTrace_eq_heightMultiply` gives
     $T\bigl((e_\bullet(\mu)\circ L)\phi\bigr)$ with $e_x(\mu)=$`phase x μ`. Step
     3 gives $\sum_{x\in S}e_x(\mu)c(x)$, which is the `tsum` defining
     `series c μ = spectralFunction D T (D.includeTest φ) μ` (`tsum_eq_sum`).
   - For any family $\mathcal T$ and $T'\in\mathcal T$, the height coefficients of
     $\phi$ for $T'$ vanish off $S$, so they decrease rapidly by step 1.

6. **Orbital classes** (`orbitalClassCoefficient`). `O.component X` and
   `O.ofCompact` are defined by `Submodule.mapQ` of `D.slice X` and
   `D.includeTest`. So `Submodule.mapQ_apply` gives
   `O.component X (mkQ φ) = mkQ (D.slice X φ)` (`component_mkQ`) and
   `O.ofCompact (mkQ f) = mkQ (D.includeTest f)` (`ofCompact_mkQ`).
   - The first clause follows: both sides at $X$ are $T(\texttt{mkQ}(\texttt{D.slice X φ}))$.
   - For a compact class $c$, choose $f$ with $c=\texttt{mkQ}\,f$
     (`Submodule.mkQ_surjective`). The component of `O.ofCompact c` at $X$ is the
     class of the slice of `D.includeTest f`, which is $0$ for $X\notin S$
     (step 3 for $f$). So only finitely many components are nonzero. Every
     `classCoefficient O T (O.ofCompact c)` vanishes outside this finite set,
     hence decreases rapidly by step 1.

The argument uses neither temperedness of $\rho$ nor an intertwining property
of $A$, and it applies to every linear form on compact orbital classes.

## Dependencies

`Spectral.heightMultiply_expansion` and
`Spectral.imaginaryTrace_eq_heightMultiply` are in
`Langlands.Stabilization.Local.HeightCutoffProof`.
`BaseChange.twistedDistribution_smul` is in
`Langlands.BaseChange.TwistedCharacter.Basic` and
`BaseChange.twistedDistribution_twist_eq_comp` in
`Langlands.BaseChange.TwistedCharacter.TwistRegularity`.
