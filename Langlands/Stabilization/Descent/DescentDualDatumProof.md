# The torus coboundary and the global datum

`descentDualDatum` proves `DescentDualDatumStatement`. Given the norm
equations on the simply connected resolution, it constructs a single
element of the ambient dual group that conjugates both the twisted
element and the full Weil extension to those of the pinned datum. It
also proves triviality of the dual centre and of both outer groups.

This is the dual step at the end of the lemma in Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.2,
pp. 381–382. The maximal datum occurs in the equality case in vol. 2,
VII.9.7, pp. 931–932. Here `PinnedLift` supplies simple connectedness of
the quasi-split group, the dual torus embedding, the pinned element and
preconnectedness of its centralizer in the dual group. The geometric
deduction of `Norms` is separate.

## From the resolution to a coboundary

Choose a geometric root datum for the given endoscopic torus. Write
$Y$ for its cocharacter lattice, $\theta_*$ for `T.twistX` and $m_i$
for the period of an absolute root $i$. By `Geom.orbitOf` and
`Geom.corootSum_r`, the map from the resolution sends the corresponding
coroot sum to
\[
  N_i=\sum_{k=0}^{m_i-1}\theta_*^k(\alpha_i^\vee).
\]
Each root thus contributes one orbit sum with its own period. The
pullback identity in `Represents` and the hypothesis `Norms` give
$z(N_i)=1$ for every $i$.

The regular cocharacter of `RootOrbit.Twist` determines the stable base
`signBase`. The private construction `diagram` uses the character
action and the inverse cocharacter action, as required by the transpose
condition on a root datum automorphism. Since `diagramTwist` inverts
the latter action, it acts on $Y$ by $\theta_*$. The resulting
`DiagramParameter.orbitSum` is exactly $N_i$ by `Twist.coroot_pow`.

Apply `DiagramParameter.norm_iff` to $z$ and the trivial character on
the simple roots. It gives characters $a,t$ on $Y$ with $a$ trivial
on the coroot lattice and
\[
  z(y)=a(y)\,t(y)/t(\theta_* y).
\]
Simple connectedness persists over the algebraic closure, where
`splitSimplyConnectedCorootSpan` identifies the integral coroot lattice
with all of $Y$. Thus $a=1$. Precomposition by $\theta_*$ is precisely
`T.dualTwist`, giving $z=t/\mathrm{dualTwist}(t)$.

## The dual centre and the Weil extension

The Galois and Weil models have the same dual group. Its central elements
belong to the image of $j$ because `IsDualEmbedding` makes this torus
self-centralizing in the dual group. For a central element $j(b)$ and a
geometric coroot $y$ of the root datum supplied by that embedding, take
the corresponding injective root parametrization $u$. At parameter one,
\[
  u(1)=j(b)u(1)j(b)^{-1}=u(b(y)).
\]
Hence $b(y)=1$. Applying integral coroot generation to this root datum
gives $b=1$, proving `trivial_center`.

For any datum with preconnected dual centralizer, `extension_and_outer`
identifies its dual group with that entire centralizer using the identity
component condition. The central cocycle is trivial, so the conjugation
law implies that every element of the extension commutes in its matrix
coordinate with the twisted element. Conversely, divide an ambient
commuting element over $w$ on the right by the datum's section at $w$.
The result lies over the identity and still commutes, hence belongs to
the datum's dual group. Multiplying back proves `FullExtension`.
An automorphism fixes the twisted element up to a central factor, which
is again trivial. It therefore belongs to the datum's dual group, and
`dual_le_outKernel` makes its outer class trivial.

## The specified equivalence

Write $p$ for `M.lift` and $s_D$ for the original twisted element.
By `Represents` and `MatrixTwist.conjugates`,
\[
  x s_D x^{-1}=j(z)p
    =j(t)j(\mathrm{dualTwist}(t))^{-1}p=j(t)p j(t)^{-1}.
\]
Consequently $q=j(t)^{-1}x$ belongs to the dual group and sends $s_D$
to $p$. The continuous map $g\mapsto q^{-1}gq$ carries the pinned
centralizer onto the centralizer of $s_D$, giving preconnectedness there
too. Applying `extension_and_outer` to both data yields triviality of
both outer groups. Conjugation by $(q,1)$ preserves the ambient L-group
and transports the commutation condition, so the two descriptions by
`FullExtension` give equality of the conjugated extension and the pinned
extension. This proves `IsEquivalence` with central factor one.

## Sources

- `moeglin-waldspurger-2016-twisted-stabilization-1`, III.6.2, pp. 381–382,
  SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
- `moeglin-waldspurger-2016-twisted-stabilization-2`, VII.9.7, pp. 931–932,
  SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
