# Ambient root tests in the reference tori

`DiagramReferenceRegular L C ν gamma` expresses the two root conditions
of the [ambient regularity test](DiagramAmbientRegular.md) using the
original tori $T$ and $U$ of a reference diagram and the quotient
$\xi:T\to U$ over the separable closure. The base field is a
nonarchimedean local field of characteristic zero. The conditions use
neither a differential nor a choice of inverse in the Lie algebra.

The signs and the root description are those of Waldspurger,
*Endoscopie tordue*, manuscript pp. 27–28 and §3.8, p. 36. The
application is to the regularity of $\bar Y$ in *À propos du lemme
fondamental pondéré tordu*, §5.3, p. 151.

For each absolute root $\alpha$ of the original ambient group,
`OrbitCharacter` requires the pairing with each cocharacter of $T$
to be the sum over one complete twist orbit of $\alpha$. Put
$c_\alpha=-1$ if the restricted root is twice a restricted root,
and $c_\alpha=1$ otherwise.

* The roots of the barred ambient group are precisely the restrictions
  for which the orbit character takes value $c_\alpha$ at $\nu$.
* For every $u\in U$ representing $\gamma$ up to geometric conjugacy,
  each character of $U$ pulling back to the orbit character of
  $\alpha$ has value different from $c_\alpha$ at $u$.

The second condition tests the larger ambient root system, even when
the diagram for matching is taken in a Levi. These are explicit
root hypotheses. The definition does not deduce them from the
commutativity of a centralizer in the Levi.

## Change of torus

`DiagramReferenceRegular.regular` proves that these tests at the
torus lift `Q.coordinate.ν` and at `gamma` suffice for
`DiagramUnramifiedAlignment.Regular` for every differential with
the prescribed projection. The proof transports `R.endoChar` to
$U$ by the diagram's endoscopic torus isomorphism. Pairing with
cocharacters gives the reference coordinates by `R.pairB`. The
pullback of the resulting norm character along $\xi$ has the
required orbit sum, and perfectness of the torus pairing gives
uniqueness. Evaluating at $\nu$ uses the equality of quotient
points `Q.coordinate.image`. For the second test, the conjugation
square on tori turns a representative of $\gamma$ in the diagram
torus into a representative in $U$. If the chart is conjugation
by $x$ and the original conjugator is $r$, the new conjugator is
$rx^{-1}$. Evaluation of a pulled back character preserves the
tested value.
