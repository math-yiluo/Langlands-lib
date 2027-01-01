# Changing conventions in the matching identity

`Langlands.Endoscopy.Transfer.ConventionsStatement` concerns [matching for one datum](Matching.md) over a nonarchimedean local field of characteristic zero. It separates the change of pairing from the change of absolute scalar. It keeps the Haar measures and regular loci fixed throughout.

## Inputs and formulas

Use the notation of Kottwitz–Shelstad, *On splitting invariants and sign conventions in endoscopic transfer* (2012), §§5.3–5.5, pp. 13–15. `FactorTerms` takes the evaluations $I=\Delta_I^{\mathrm{new}}$, $II=\Delta_{II}$ and $III=\Delta_{III}$ on pairs in the matching locus. In (5.3.1) and (5.4.1) the two products before the discriminant are

$$
 b_D=I\,II^{-1}\,III, \qquad b'=(I\,III)^{-1}\,II.
$$

`renormalized` and `prime` implement these products. Both use the same input $III$ as in those two equations. The modification by inverse $\chi$-data in the other expression for $\Delta_D$ has already been accounted for by the exponent of $II$. The formulas specialize to the two corresponding ordinary variants as explained in §§5.3–5.4. No construction of the splitting invariant, root terms or cohomological pairings is asserted here.

For either product $b$, `coefficient` forms $e\,b\,\Delta_{IV}$ with extension by zero outside the locus. Here $\Delta_{IV}$ denotes the [full moving determinant quotient `deltaIV`](Matching.md). In the twisted case this includes moving toral directions on the source. Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999), §3.3, p. 28 and §4.5, p. 46, remove the whole Lie algebra of the ambient maximal torus. Applying their absolute normalization therefore requires accounting for the toral determinant.

The scalar $e$ is a supplied nonzero complex number. The base product here takes $e=1$. For Whittaker normalization in the quasi-split case with a preserved splitting, (5.5.1) and (5.5.2) of the 2012 paper both multiply their products by $\varepsilon_L(V,\psi)$, even if this number differs from its inverse. The epsilon factor itself is an input. Any further common scalar needed to change discriminant or row conventions must be included in $e$. All comparisons here use `MatchesWith` and its local Haar transport. Changing the rule for transporting measures is a separate operation.

Take `Source` $D$ and `Stable` $S$ with classical characters $\omega,\chi$. `MatchesPrime` uses these data. With the renormalized pairings, the characters of the same parameters become $\omega^{-1},\chi^{-1}$ (2012, §4.3 and p. 14). `MatchesD` uses `inverseSource` and `inverseStable` accordingly. In particular its target test transforms by $\chi$ under central translation, whereas the classical target transforms by $\chi^{-1}$. The predicates use the raw, full-stabilizer source and the sum over auxiliary rational classes in the form of (5.5.1) of the 1999 paper.

## Comparison

The statement first gives $b_D=(b')^{-1}$. `FactorLaw` is the zero-extension law of `SimultaneousTransfer.Factors` for a supplied product. The statement identifies this law for $b'$ with the one for $b_D$ with inverted characters. At every pair the coefficient for $D$ equals the prime coefficient multiplied by the inverse square of the zero extension of $b'$, with Lean's $0^{-1}=0$ off the locus. Thus the discriminant survives the switch unchanged. For each convention, scaling the coefficient by $e$ is equivalent to scaling the target test by $e$ in the matching equation.

The last clauses give a derived comparison between the two spaces of matching tests. Write $b=b'$ and let $a$ on $G(F)$ and $v$ on $J(F)$ be nowhere vanishing locally constant weights. `CompatibleWeights` requires

$$
\begin{aligned}
 a(x^{-1}p\alpha(x))&=|\omega(x)|^2a(p) &&(p\text{ regular}),\\
 v(cy)&=|\chi(c)|^2v(y),\\
 v(y)&=v(\delta) &&(y\text{ geometrically conjugate to regular }\delta),\\
 a(p)&=v(\delta)|b(\delta,p)|^2 &&((\delta,p)\text{ related}).
\end{aligned}
$$

The weights can both be one when $\omega,\chi,b$ are unitary. For compatible weights and any $e$, the statement gives bijections on the test spaces with pointwise formulas

$$
 f_D(x)=a(x)\overline{f(x)},\qquad
 g_D(y)=\frac{e}{\bar e}\,v(y)\overline{g(y)}.
$$

They carry matching for the prime product with scalar $e$ to matching for the renormalized product with that same scalar, in both directions. Existence of matching tests is therefore equivalent under these hypotheses. The origin of the weights is the identity $z^{-1}|z|^2=\bar z$ for each nonzero character or factor value. On a related pair this gives $b^{-1}a(p)=v(\delta)\bar b$. The scalar $e/\bar e$ compensates for conjugating the prime equation. The result neither assumes unitarity for the coefficient comparison nor asserts existence of compatible weights in general.
