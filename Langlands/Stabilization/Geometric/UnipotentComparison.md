# Unipotent coefficients and the other semisimple parts

`CoefficientFamilies.UnipotentComparison` combines the two unipotent
conclusions used at the end of Arthur, *A stable trace formula III. Proof
of the main theorems*, §9, pp. 130–131. At the specified set of places $S$
write $C$ for the coefficient families with distribution basis $D$. The
assertions are
$$
 a^{G,\mathcal E}_{\rm ell}(\alpha)=a^G_{\rm ell}(\alpha)
 \quad(\alpha\in\Gamma^{\mathcal E}_{\rm unip}),\qquad
 b^G_{\rm ell}(\beta)=0
 \quad(\beta\in\Delta^{\mathcal E}_{\rm unip}\setminus\Delta_{\rm unip},
       \ G\text{ quasi-split}).
$$
The indices here are the intersections with the unipotent parts in
`UnipotentCoefficients`. These conclusions have no test functions or
auxiliary places in their formulation.

## Descent inputs

`InvariantDescent` and `StableDescent` express the coefficient hypotheses
used in the proof of Lemma 2.1 of STF III, §2, pp. 16–18, specialized to
$V=S$ and restricted to the admissible target indices where the identities
are used. They concern the actual indexed products of `EmptyUnramifiedProduct`
with the empty unit, and a `CentralJordan` giving the central part of the
Jordan decomposition. Denote the translated indices by $z\alpha,z\beta$.

* On each side the extended elliptic set must contain the unipotent index
  whenever it contains its central translate.
* For admissible extended elliptic indices outside the central images,
  the inputs from STF II, Proposition 2.1, equate the endoscopic elliptic
  coefficient to the ordinary elliptic coefficient extended by zero and,
  on the quasi-split side outside the stable basis, annihilate the residual
  coefficient.
* For a unipotent index in the extended elliptic range and an admissible
  central translate, the inputs from the central case of STF II,
  Corollary 2.2, identify the difference of elliptic coefficients there
  with the difference of unipotent coefficients at the original index.
  Both ordinary terms have the indicator of $\Gamma_{\rm ell}$. On the
  quasi-split side the translated elliptic residual coefficient agrees
  with the unipotent one when the translated index is outside the stable
  basis.

These are explicit hypotheses about the coefficients, as in
`EllipticUnipotentReduction`. The module does not prove STF II descent.
The remaining inputs are `EllipticInputs` for support and preservation
of the kernel of stable orbital evaluation by the central translates in
the quasi-split case. No additional induction assumption of STF III
(1.2)–(1.5) enters the implication.

## Proof of the implication

With $V=S$ the only bounded unramified class is `emptyClass`. Each of
`aUnipS_emptyUnit`, `aEndUnipS_emptyUnit` and `bUnipS_emptyUnit` uses its
own index as a witness that this class belongs to the relevant summation
set. The singleton sum has orbital factor one, and the product returns
the input index. Thus the three coefficients of (2.1)–(2.3) reduce to
$a_{\rm ell},a^{\mathcal E}_{\rm ell},b_{\rm ell}$ on their respective
ranges. The analogous elliptic identities are in `EmptyUnramifiedProduct`.
Off $D.\Gamma_{\rm ell}$ the ordinary coefficient vanishes by
`EllipticInputs`, which also handles the indicators in descent.

`UnipotentComparison.ellipticComparison` splits each admissible index by
whether it belongs to the central image. In the noncentral case it applies
Proposition 2.1 in the stated form. On a central image Corollary 2.2
reduces the ordinary difference to the unipotent difference, hence zero.
For the residual coefficient suppose $z\beta$ is outside the stable basis.
If $\beta$ were stable, then on every stably null test $f$ its evaluation
on the stably null translate $f_z$ would vanish. By `endoscopic_translateE`
this would make $z\beta$ stable. Thus the unipotent vanishing applies to
$\beta$ and the central descent identity gives the required zero. Together
these are `EllipticComparison`, the two assertions of STF I §7, Global
Theorem 1, on the admissible indices.

The implication uses no finite place. For a purely archimedean $S$ the
unipotent comparison must still be supplied at that $S$.
