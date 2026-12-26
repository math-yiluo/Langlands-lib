# Proof of the exceptional normalization of the signed table self-map

`Langlands.Endoscopy.Tempered.signedOuterNormalization` proves `SignedOuterNormalizationStatement`, the normalization clause of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem 1.8.1(1), p. 27, in the form needed by the trace argument of Appendix D.2, pp. 181–182. It covers every inducing class, including a class with a two-dimensional Whittaker space when the parabolic lies in the identity subgroup $H$. Write $S$ for the table self-map, $\rho$ for the table induction and $\delta$ for the ambient involution, so that $\delta\notin H$ and $\delta^2=1$. The claim is $\ell(S\rho(\delta)y)=\ell(y)$ for every Whittaker functional $\ell$ of the class and every vector $y$.

The proof uses three results: `signedLeviWhittaker` (module `SignedLeviWhittakerProof`), `shiftedRealization` (module `ShiftedRealizationProof`) and `outerJacquetTest` (module `OuterJacquetTest`).

## Zero Whittaker space

If the space of Whittaker functionals for the class is not nontrivial, then $\ell=0$ and both sides vanish. This is the only case in which the hypotheses provide no generic realization.

## The inducing equivalence

Otherwise the hypothesis gives a generic realization $Z$, a lift $u$ whose representative is $(1,\epsilon_0)$ times the lift of the Weyl element, and a nonzero inducing Whittaker functional $\omega$ with `OuterEquationData` for the normalized operator $T$. The residual hypothesis `SignedResidualGeneric` gives $\epsilon_0^2=1$ in both of its alternatives. Every inducing class is the support of a residual occurrence $k$, and equality of labels gives equality of pairings on the fiber of $k$. So `signedLeviWhittaker` applies and shows that $\omega$ is fixed by the shifted Levi operator `R.shifted`. With $\epsilon_0^2=1$, `shiftedRealization` gives an equivalence $E:u\tau\to\tau$ of the realized inducing representation whose underlying linear map is this shifted operator, so $\omega\circ E=\omega$. Under the identification `toD` of table sections with sections of the realization, the self-map `u.selfMap τ T E` corresponds to $S$.

## The test section (`pairedTest`)

Since $\omega\circ E=\omega$, also $\omega\circ E^{-1}=\omega$. Unpacking `OuterEquationData` gives a conjugate parabolic $Q$, a conjugator with representative $\delta$, two Jacquet cells related by conjugation by $\delta$ with a measure-preserving identification, the two continued Jacquet functionals $\Lambda$ on the induction of $u\tau$ and $\Lambda'$ on the induction from $Q$, both for $\omega$, and the exceptional equation $\Lambda\circ T=\Lambda'\circ\varepsilon$. Here $\varepsilon$ is the left translation map `ε.left τ` of the conjugator. `outerJacquetTest`, applied with the equivalence $E^{-1}$, produces a section $f$ with

$$0\ne\Lambda(I_P(E^{-1})f)=\Lambda'(\varepsilon\,\rho(\delta)f).$$

When $P\le H$ it also gives the two crossed vanishing identities $\Lambda(I_P(E^{-1})\rho(\delta)f)=0$ and $\Lambda'(\varepsilon f)=0$. Put $L=\Lambda\circ I_P(E^{-1})$, a Whittaker functional on the induction of $\tau$, and let $S'$ be `u.selfMap τ T E`. The section $S'y$ is $Ty$ followed pointwise by $E$, so applying $I_P(E^{-1})$ returns $Ty$. The exceptional equation then gives $L(S'y)=\Lambda'(\varepsilon y)$. Hence

$$L(f)\ne 0,\qquad L(f)=L(S'\rho(\delta)f),$$

and, if $P\le H$, $L(\rho(\delta)f)=0$ and $L(S'f)=0$.

`fixInModel` transfers the section and the functional to the table. The maps `toD` and `fromD` leave the underlying functions unchanged and intertwine the induced right translations $(\rho(\delta)f)(x)=f(x\delta)$. The left translation $(\varepsilon f)(x)=f(\delta^{-1}x)$ in the test above takes sections to the induction from $Q$. If the parabolic of the table lies in $H$, so does the parabolic $Z.D$ of the realization, and the two vanishing identities pass to the table.

## Determining the action (`whittakerCoordinates`, `fixFromTest`)

`Outer.pullback` shows that precomposition with $\rho(\delta)$ maps Whittaker functionals to Whittaker functionals, because $\delta$ preserves the Whittaker datum. Let $b$ be the condition $P\le H$, so that the dimension of the Whittaker space is at most $2$ if $b$ holds and at most $1$ otherwise.

- If $b$ fails, the linear map $\mathbb C\to$ (Whittaker functionals), $a\mapsto aL$, is injective since $L(f)\ne0$. By the dimension bound it is surjective.
- If $b$ holds, the map $(a,d)\mapsto aL+d\,(L\circ\rho(\delta))$ from $\mathbb C^2$ is injective. Evaluate at $f$ and at $\rho(\delta)f$, using $\rho(\delta)^2=1$ and $L(\rho(\delta)f)=0$: the matrix is diagonal with entries $L(f)\ne0$. By the bound two it is surjective.

So every Whittaker functional is $aL+d\,(L\circ\rho(\delta))$, with $d=0$ when $b$ fails. Apply this to the Whittaker functional $L\circ S\circ\rho(\delta)$. When $b$ holds, evaluating at $\rho(\delta)f$ and using $L(S f)=0$ gives $d\,L(f)=0$, so $d=0$. Evaluating at $f$ and using $L(f)=L(S\rho(\delta)f)$ gives $a=1$. Thus $L(S\rho(\delta)y)=L(y)$ for all $y$. Write an arbitrary functional as $\ell=pL+q\,(L\circ\rho(\delta))$. Since $S$ commutes with $\rho(\delta)$,

$$\ell(S\rho(\delta)x)=p\,L(S\rho(\delta)x)+q\,L(S\rho(\delta)\rho(\delta)x)=p\,L(x)+q\,L(\rho(\delta)x)=\ell(x).$$

No assumption on the scalar of the paired self-map is used. In the two-dimensional case the translated section supplies the second test.
