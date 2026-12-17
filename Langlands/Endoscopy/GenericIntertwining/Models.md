# Weyl operators on normalized induced models

Let $P=MN$ in a locally compact nonarchimedean group $G$. `Parabolic`
records the semidirect decomposition and closedness of $N$. These hypotheses
suffice for the construction, even without algebraic parabolicity.
`D.ind π` is right translation on `D.sections π`, the smooth functions $f$
with $f(pg)=\delta_P(p)^{1/2}\pi(m(p))f(g)$. The positive half modulus
comes from conjugation on $N$. The function space is the one in
`Langlands.Endoscopy.InductionTransport`.

For another such decomposition $P'=M'N'$, `Lift D E` supplies an element
$\tilde w$ conjugating $M$ onto $M'$. `w.act π` is $m'\mapsto
\pi(\tilde w^{-1}m'\tilde w)$ on the same vector space. One must separately
specify the representative attached to the pinning. AGIKMS use the
Langlands–Shelstad representative of $w_T$ in the connected case and the
representative of $w_T\epsilon^{-1}$ multiplied on the right by $\epsilon$
in the determinant-minus-one case for the full even orthogonal group.

The Weyl operator has type $R:I_P(\pi)\to I_{P'}(w\pi)$. When $P'=P$,
`w.selfMap π R e` sends $f$ to $g\mapsto e((Rf)(g))$ for an intertwining
isomorphism $e:w\pi\to\pi$. In §1.10, $e$ includes the pairing with the
extension at the chosen lift, exactly once. `Lift.selfMap_preserves` uses
associativity to combine $\Omega(w\pi)R=\Omega(\pi)$ with
$\Omega(\pi) I_P(e)=\Omega(w\pi)$. Both equations are hypotheses. The
construction neither selects the extension nor imposes analytic normalization
on the input $R$.

The exceptional right hand side in Theorem 1.8.1(1) uses a different map.
`Conjugator` also requires conjugation of the parabolic and the radical.
Transport of the half modulus and the semidirect projection then gives
`Conjugator.left`, an equivariant equivalence to the conjugate model,
with $(L(\epsilon)f)(g)=f(\epsilon^{-1}g)$. This evaluation and those for
`map` and `selfMap` follow by unfolding the induced maps.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7 pp. 23–25, Theorem 1.8.1 p. 27 and §1.10 p. 30. The abstraction to
semidirect decompositions and the composition lemma isolate the algebra of
these formulas.
