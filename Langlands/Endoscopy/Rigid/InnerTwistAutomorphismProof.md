# Automorphisms of rigid inner twists

`Langlands.Endoscopy.Rigid.rigidInnerTwistAutomorphism` proves
`RigidInnerTwistAutomorphismStatement` in every universe `u`. For an automorphism
$(f,g)$ of a rigid inner twist $(\psi,z)\colon G\to G'$, the point $\psi(g)$ is
fixed by $\operatorname{Gal}(K/F)$ and $f$ acts on $G'(K)$ by conjugation by
that point. Here $F$ has characteristic zero and $K$ is a separable closure of
$F$. The Library identifies $G'(F)$ with the fixed points in $G'(K)$.

This is the formulation on points of T. Kaletha, *Rigid inner forms of real
and p-adic groups*, Ann. of Math. **184** (2016), §5.1, p. 591, Fact 5.1 and
the preceding diagram (`kaletha-rigid-inner-forms-2016`, PDF p. 34). We write
$\psi$ for the group isomorphism `isoPoints t.iso` and $z(w)$ for the cocycle
value `t.cocycle.val.val w`.

## Rationality of the conjugating point

For each $\sigma\in\operatorname{Gal}(K/F)$, choose $w\in W$ above $\sigma$
using `W.surjective_proj`. Since the source and target of the automorphism
are the same twist, `e.cocycle_eq w` gives
$$
z(w)=g z(w)\sigma(g^{-1}),\qquad z(w)\sigma(g)=g z(w).
$$
The second equality follows by multiplying the first on the right by
$\sigma(g)$. Applying `t.twist` to $\sigma(g)$ cancels the inverse Galois
action inside $\psi$ and gives
$$
\psi^{-1}\bigl(\sigma(\psi(g))\bigr)
  = z(w)\sigma(g)z(w)^{-1} = g.
$$
Injectivity of $\psi^{-1}$ now gives $\sigma(\psi(g))=\psi(g)$.

## Action of the automorphism

For $y\in G'(K)$, use surjectivity of $\psi$ to write $y=\psi(x)$.
The commuting square `e.comm x` and preservation of products and inverses
by $\psi$ give
$$
f(y)=\psi(gxg^{-1})=\psi(g)y\psi(g)^{-1}.
$$
