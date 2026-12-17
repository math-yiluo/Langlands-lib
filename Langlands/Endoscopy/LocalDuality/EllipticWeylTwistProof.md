# Proof of the existence of elliptic Weyl twists

`Langlands.Endoscopy.LocalDuality.EllipticWeylTwistProof.ellipticWeylTwist` proves
`EllipticWeylTwistStatement` from `Langlands.Endoscopy.LocalDuality.EllipticWeylTwist`.

Fix a nonarchimedean local field $F$ with separable closure $K$ and write
$\Gamma=\operatorname{Gal}(K/F)$ with its Krull topology. Let $P$ be a reduced root
datum with finitely many roots that separate the coweights $N$. Let
$\rho:\Gamma\to\operatorname{Aut}(P)$ be a homomorphism with open kernel, and let
$W$ be the Weyl group. Give $\operatorname{Aut}(P)$ the discrete topology, so
that $\rho$ is continuous (`continuous_of_isOpen_ker`). The proof is
characteristic free.

The paired page of the statement sketches a route through twisted Coxeter
elements. The Lean proof follows the same outline, with the base-preserving
reduction and a cocycle through an unramified quotient. It replaces the twisted
Coxeter element by the elementary descent of
`Langlands.LinearAlgebra.RootDatumEllipticDescent`.

## Inputs

- `Langlands.GroupScheme.SplitExistence.nonempty_base_int` gives a base $b$ of $P$.
- `Langlands.Ngo.finite_weylGroup` states that $W$ is finite.
- `RootDatumEllipticDescent.conj_mem_weylGroup` states that $W$ is normal in
  $\operatorname{Aut}(P)$.
- The residue degree $d=$ `Langlands.Weil.Local.SepClosed.localResidueDegree F K`
  is a continuous homomorphism from $\Gamma$ to the profinite integers
  $\widehat{\mathbb Z}$ (`Langlands.Weil.ProfiniteIntegers`). It is surjective
  (`localResidueDegree_surjective`) and open (`localResidueDegree_isOpenMap`).
  Let $\varphi\in\Gamma$ satisfy $d(\varphi)=$ `frobenius (ofAdd 1)`, the image of
  $1\in\mathbb Z$. Let $I=\ker d$.
- The integers are dense in $\widehat{\mathbb Z}$
  (`ProfiniteGrp.ProfiniteCompletion.denseRange`).
- `frobenius m` equals $d(\varphi)^m$ for every integer $m$. Since $d$ is open,
  the set $D=\{\sigma : d(\sigma)\in d(\varphi)^{\mathbb Z}\}$ is dense in
  $\Gamma$.

## The based action and the choice of Frobenius

Let $\rho'=$ `basedProj b` $\circ\rho$. Its values are base-preserving
automorphisms, and $\rho'(\sigma)\rho(\sigma)^{-1}\in W$. It is continuous
because $\operatorname{Aut}(P)$ is discrete. Let $H=\rho'(I)$ and
$g=\rho'(\varphi)$. Since $I$ is normal, conjugation by $g^{\pm1}$ preserves $H$.
The descent theorem `exists_weyl_commute_fixed_eq_zero` applies to $H$ and $g$.
It gives $w_0\in W$ commuting with $H$ such that $a=w_0g$ fixes no nonzero
$H$-fixed coweight.

The image of $\rho'$ is compact in a discrete space, hence finite, so $g$ has
finite order. In $\operatorname{Aut}(P)/W$ the classes of $a$ and $g$ agree.
Hence $g^{-n}a^n\in W$ for all $n\in\mathbb Z$. In particular
$a^{\operatorname{ord}(g)}$ lies in the finite group $W$, so $a$ has finite
order too.

## Homomorphisms from the profinite integers

The private construction `liftFinite` extends a homomorphism from $\mathbb Z$ to a
finite group continuously to $\widehat{\mathbb Z}$. It factors through the finite
quotient of $\mathbb Z$ by its kernel and sends `frobenius n` to the value at $n$.
The construction repeats the private one in
`Langlands.Galois.FiniteField.ComparisonProof`. Applied to $n\mapsto a^n$ and
$n\mapsto g^n$ in the finite groups $\langle a\rangle$ and $\langle g\rangle$,
it gives continuous homomorphisms $u_a,u_g:\widehat{\mathbb Z}\to
\operatorname{Aut}(P)$ with $u_a(d\varphi)=a$ and $u_g(d\varphi)=g$. The
element $u_g(x)^{-1}u_a(x)$ lies in $W$ for every $x$. The set of such $x$ is
closed, being the preimage of a set under a continuous map to a discrete space,
and it contains the dense image of $\mathbb Z$.

## The twisted action

Define
$$\pi(\sigma)=\rho'(\sigma)\,u_g(d\sigma)^{-1}\,u_a(d\sigma).$$
This map is continuous. If $d\sigma=d(\varphi)^m$, then
$\pi(\sigma)=\rho'(\sigma)g^{-m}a^m$.

To prove $\pi(\sigma\tau)=\pi(\sigma)\pi(\tau)$ on $D\times D$, take
$d\sigma=d(\varphi)^m$ and $d\tau=d(\varphi)^n$. Write
$\rho'(\tau)=h\,g^n$, where $h=\rho'(\tau\varphi^{-n})\in H$. The identity then
reduces to
$$a^m h a^{-m}=g^m h g^{-m}.$$
This is `zpow_mul_conj`. It is proved by induction on $m\in\mathbb Z$ from the
facts that $w_0$ commutes with $H$ and that $g^{\pm1}$ normalizes $H$. Both sides
of the multiplicativity identity are continuous maps
$\Gamma\times\Gamma\to\operatorname{Aut}(P)$ into a Hausdorff space, and they
agree on the dense set $D\times D$, so they agree everywhere
(`Continuous.ext_on`).

## The Weyl cocycle

Set $w(\sigma)=\pi(\sigma)\rho(\sigma)^{-1}$. It factors as
$$w(\sigma)=\bigl(\rho'(\sigma)\rho(\sigma)^{-1}\bigr)\cdot
\rho(\sigma)\bigl(u_g(d\sigma)^{-1}u_a(d\sigma)\bigr)\rho(\sigma)^{-1}.$$
This lies in $W$ by `basedProj_mul_inv_mem`, the previous section and normality
of $W$. The map $w$ is continuous into the discrete group $W$, hence locally
constant. Since $w(\sigma)\rho(\sigma)=\pi(\sigma)$, the cocycle identity of the
statement is the multiplicativity of $\pi$.

## No nonzero fixed coweight

For $\iota\in I$ we have $d\iota=1$, so $\pi(\iota)=\rho'(\iota)$. Moreover
$\pi(\varphi)=g\,g^{-1}a=a$. Let $\nu$ be fixed by every $w(\sigma)\rho(\sigma)$.
Then $\nu$ is fixed by every element of $H$ and by $a$, so $\nu=0$ by the choice
of $w_0$.
