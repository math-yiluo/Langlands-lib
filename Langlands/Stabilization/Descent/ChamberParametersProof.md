# Normalizing a Weyl cocycle

`chamberParameters` proves `ChamberParametersStatement` for a field
with supplied `Coordinates` and `Chambers`. It follows the chamber
adjustment of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.1.1 (1)–(4), pp. 749–750. A `Pair` satisfies
the fixing condition (1). By `Chambers.based`, `Normalized` adds
preservation of the positive system as in (2).

## Equality of classes

`Related` combines Weyl conjugation with a pointwise correction on
the left at the target, as in (4)(iii). It is an equivalence relation.
Inverting a transporter conjugates the inverse left correction into
the new centralizer.
Composing two transporters multiplies the second correction by the
conjugate of the first. Hence `Related p` descends to a predicate on
the quotient. Applying it to equal classes proves the converse to
quotient soundness.

## Normalization

For $w m=n$, `Chambers.adjust` gives a unique $a\in W(n)$ such that
$aw$ sends the positive set at $m$ onto the one at $n$. Since $a$
fixes $n$, `correct n w` $=aw$ is the unique element of $W(n)w$
carrying both the parameter and its positive set. Such transports
compose, and applying $\sigma$ to a transport gives one from $\sigma m$
to $\sigma n$ by compatibility of the actions. Write
$v_\sigma$ for the corrected element at $\mu$ for $\omega_\sigma$. The product
$v_\sigma\,\sigma(v_\tau)$ carries $\sigma\tau\mu$ to $\mu$. Its
quotient on the right by $\omega_{\sigma\tau}$ is

$$
(v_\sigma\omega_\sigma^{-1})\,
\omega_\sigma\,\sigma(v_\tau\omega_\tau^{-1})\,\omega_\sigma^{-1}.
$$

The first factor belongs to $W(\mu)$ by `correct_mem`. The Galois
translate of $v_\tau\omega_\tau^{-1}$ belongs to $W(\sigma\mu)$ by
`Chambers.equivariant`. Conjugating by $\omega_\sigma$ puts it in
$W(\mu)$ by `Coordinates.conjugate` and (1). Thus the product
$v_\sigma\,\sigma(v_\tau)$ lies in $W(\mu)\omega_{\sigma\tau}$, and
uniqueness gives the cocycle law. Local constancy follows
by composing the original cocycle with the correction function at the
fixed target. This constructs `normalize`. Pointwise uniqueness gives
(3) for fixed $\mu$ and fixed cosets $W(\mu)\omega_\sigma$.

## Normalized fibres

The identity transporter gives equality of classes before and after
normalization, so quotient induction gives nonemptiness of every
fibre. Representatives of one class can still differ by Weyl conjugacy.

If every Weyl element fixes $\mu$, the transporter description forces
every pair in the fibre to have parameter $\mu$. If also $W(\mu)$ is
the whole ambient Weyl group, all cosets agree. Hence the fibre is a
singleton by (3). Since $\omega_\sigma(\sigma\mu)=\mu=\omega_\sigma(\mu)$
and $\omega_\sigma$ acts by a permutation, $\sigma\mu=\mu$.
Thus the identity itself
carries each Galois translate back, and uniqueness gives the trivial
cocycle as in VII.9.7, p. 931. The geometric verification of these
hypotheses for the exceptional parameter lies outside this calculation.

The cited volume is `moeglin-waldspurger-2016-twisted-stabilization-2`
(SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
