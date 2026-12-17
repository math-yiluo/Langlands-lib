# Ordinary factors based at a rational Kostant value

`KostantNormalizationStatement` combines the [Weyl transition
formula](KostantCorrection.md) with [ordinary class
variation](OrdinaryVariation.md) for a quasi-split Lie orbit. It gives
an absolute character identity including the base class.

## Split coordinates

Let $K$ be a separable closure of the nonarchimedean local field $F$,
with group $\Gamma$. Let $B$ act on $X$ compatibly with $\Gamma$, and
suppose that the Galois orbit maps on $B$ are locally constant. The
stabilizer of $Y\in X^\Gamma$ is identified by an equivariant group
isomorphism $e$ with $T(K)$ for an $F$-torus $T$.

Take a split pinning $p$ of the affine group $G/K$ in
`Ngo.GoodCharacteristic`, and a regular Cartan point $z$ with vector
$H$. A `KostantChart` $D$ identifies $B$ with $G(K)$ by a group
isomorphism and $X$ with the Lie algebra by a bijection intertwining
the given action with the adjoint action. Descent preserves the two
unipotent subgroups $U^\pm$. For $Z=D.\mathrm{lie}^{-1}(H)$, each
$\sigma Z$ must correspond to a regular Cartan point with the same
values on Weyl-invariant polynomials as $z$. Assume `IsKostantValue`
for $H$ and $D.\mathrm{lie}(Y)$.

## The correction and the class

The statement asserts existence of [aligned root maps](KostantPinning.md)
for the principal expansion. For every such choice $r$ it gives a locally
constant cocycle $m$ in $B$ and a single $C\in B$ with
$$
 CZ=Y,\qquad m_\sigma=C^{-1}\sigma(C).
$$
`IsPinnedCorrection` says that for each $\sigma$ there is a unique $w$
such that $D.\mathrm{lie}(\sigma Z)=w^{-1}H$, that $w$ admits a
reduced simple expression $L$, and that for every such expression
$$
 D.\mathrm{group}(m_\sigma)=r.\mathrm{correction}(z,w,L).
$$
Thus the formula uses the inversion set and simple lifts of Waldspurger
E §§1.5 and 6.5. The geometric inputs are separation of regular Weyl
orbits by invariants, freeness there, and the transition formula applied
to $C$ and $\sigma(C)$. Kottwitz Lemma 4.3 gives the characteristic
zero model for the lift.

For **any** $a$ carrying $Z$ to $Y$, the ordinary class for $g=a^{-1}$
is exactly $1$. Indeed $a C^{-1}$ belongs to the stabilizer, so the
base cocycle is a coboundary. For a transporter $b$ from $Y$ to a
rational point and $ag=b^{-1}$, the unique class $\delta$ specified by
`HasOrdinaryClass` is $e_*[b^{-1}\sigma(b)]$. Consequently, for any
cup-normalized `IsTorusClassMap` $d$ and fixed dual point $\kappa$,
$$
 \kappa\bigl((d\delta)^{-1}\bigr)
   =\operatorname{transporterWeight}(d,\kappa^{-1},b).
$$
Here the left side evaluates the restriction to torsion as a complex
number. This compares the inverse in E §8.4(1) with the positive
evaluation of Halleck-Dubé Definition 16.1 in the same coordinates.
The statement assumes a rational base point and chart. Identifying
the class map with a particular Frobenius convention is a separate
step.

## Sources

* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §1.5 pp. 8–9, §6.5 pp. 57–58 and §8.4(1) p. 69, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Kottwitz, `kottwitz-transfer-lie-1999-pdf`, Lemma 4.3 p. 135 and (5.1) p. 137, SHA-256 `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* Halleck-Dubé, `halleck-dube-2611-26750-v1`, Definition 16.1 and Proposition 16.3 pp. 149–151, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
* Ngô, `ngo-2010-fundamental-lemma-published`, §§1.1–1.2 pp. 8–9, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
