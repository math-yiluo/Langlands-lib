# Twisted mass and the projection to classes

`transporterMass` proves `TransporterMassStatement`. It compares the two
counts obtained by retaining the fibre groupoid or passing to its set of
isomorphism classes before forming Frobenius twists. The conventions for
labels and character weights come from Ngô, *Le lemme fondamental pour
les algèbres de Lie*, §§8.1.2–4, pp. 136–137.

## Inverting transporters

Write $T_p$ for translation and $b_x:T_1x\to x$ for the unit comparison.
Given a transporter $(p,f):x\to y$ with $f:T_px\to y$, set $q=p^{-1}$.
The first part of the composite with an arrow of label $q$ is
$$
a:T_1x\xrightarrow{\sim}T_{qp}x\xrightarrow{\sim}T_qT_px
  \xrightarrow{T_q(f)}T_qy.
$$
The first map transports along $qp=1$ and the second is the composition
comparison of the pseudofunctor. Every fibre arrow is invertible, so the
arrow of label $q$ with inner map $b_x\circ a^{-1}$ gives the identity
when applied after $(p,f)$. Lean checks both components of this equality
with `Pseudofunctor.Grothendieck.Hom.ext`.

`WeakAction.isGroupoidTransporter` applies the construction twice. If
$g\circ f'=1$ and $k\circ g=1$ for transporter arrows, associativity
gives $f'=k$, so $g$ is a two-sided inverse of $f'$.

## Projection and fixed structures

The projection $\pi$ sends $x$ to $c(x)$ and $(p,f)$ to $p$. Indeed,
$p\cdot c(x)=c(T_px)=c(y)$ since $f$ is an isomorphism. Conversely,
this class equality supplies an isomorphism $T_px\simeq y$, proving
fullness. Surjectivity of $c$ gives essential surjectivity of $\pi$.

An arrow over the identity at $c(x)$ has label $1$. The proof maps
$k\in\operatorname{Aut}(x)$ in the fibre to $(1,k\circ b_x)$ in the
kernel of $\pi$. For $(1,f)$ take $k=f\circ b_x^{-1}$. This proves
surjectivity from a finite set and hence finiteness of the kernel.

Let $F$ denote Frobenius on the transporter and $G$ the functor
`actionFrobenius` on the action groupoid. The comparison
$G\pi\simeq\pi F$ uses the arrow labelled $1$ at each object, since
$c(Fx)=\tau(c(x))$. Naturality on an arrow labelled $p$ reduces to
$1\sigma(p)=\sigma(p)1$.

The second part of [`coarseTwists`](CoarseTwistsProof.md) now transfers finiteness
from the twist groupoid to `IsoAlgebra F` and gives equality of masses
for pulled-back weights. A structure arrow $Fx\to x$ labelled $p$
induces a twist with label $p\cdot 1=p$ under `IsoAlgebra.mapOfNatIso`
followed by `readTwist`. Thus the pullback of `twistWeight` is exactly
`WeakAction.weight` for every invariant character with values in the
units of a characteristic-zero field.
