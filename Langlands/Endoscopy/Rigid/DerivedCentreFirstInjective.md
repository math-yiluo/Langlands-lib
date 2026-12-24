# Injectivity of $H^1(u\to W, Z\to G)\to H^1(\Gamma,\bar G)$ over a $p$-adic field

This module proves the injectivity part of Kaletha's Corollary 3.8 (*Rigid
inner forms of real and $p$-adic groups*, Ann. of Math. 2016, §3.2), stated in
the Library as [`DerivedCentreRigidificationStatement`](CorollaryStatement.md),
for the first map: when $F$ is a non-archimedean local field of characteristic
$0$ and $G$ has a split maximal torus, the map
$H^1(u\to W, Z\to G)\to H^1(\Gamma,\bar G)$ (`schemeToQuotient`) is injective,
where $Z = Z(G_{\mathrm{der}})$ and $\bar G = G/Z$. The setting and notation
are those of [`DerivedCentreFirstMap`](DerivedCentreFirstMap.md).

## Route

Kaletha computes the kernel of the first map through Kottwitz's description of
$\ker(H^1(\Gamma,G)\to H^1(\Gamma,G_{\mathrm{ad}}))$ and Kneser's theorem, and
obtains the other fibres by twisting. The Lean proof instead compares two
classes directly and applies Kneser's theorem to an inner twist of the simply
connected cover $C$ of $G_{\mathrm{der}}$:

1. If $z_1, z_2$ have the same image in $H^1(\Gamma,\bar G)$, then after
   conjugating $z_1$ by a lift $g$ of the trivializing element of $\bar G(K)$
   the quotient $e(w) = z_2(w)^{-1}g^{-1}z_1(w)\,w(g)$ is a rigid cocycle with
   values in $Z(K)$ (`exists_rigidCocycle_quotient`).
2. Since $G$ has a split maximal torus, $e$ has trivial class
   (`derivedCentre_rigid_trivial_of_conj`, which rests on Kaletha's
   Proposition 3.5): $e(w) = t\,w(t)^{-1}$ for some $t\in G(K)$, and
   $\sigma\mapsto t\,\sigma(t)^{-1}$ takes values in $Z(K)$, hence in the centre.
3. Multiplying a rigid cocycle by a central coboundary $\sigma\mapsto
   t^{-1}\sigma(t)$ does not change its class (`derivedCentre_central_twist`);
   so $z_2$ is cohomologous to $g^{-1}z_1\,w(g)$.

## Group algebra

- `conj_mul_central`, `conj_central_right`: moving a central element $c$
  through a twisted conjugate $x^{-1}Xm(x)$.
- `twist_conj_eq`: let $P : C\to B$ be equivariant, $z = k^{-1}P(y)\,m(k)\,c$
  with $c$ central, and $s^{-1}m(s) = h^{-1}y\,m(h)\,y^{-1}$ with
  $P(s^{-1}m(s))$ central. For $t = P(s)\,c_0$ and $g = k^{-1}P(h)\,k\,c_0$
  ($c_0$ central), $z\cdot t^{-1}m(t) = g^{-1}z\,m(g)$.

## Group schemes over $F$

- `comap_center_eq_of_isSimplyConnectedCover`: for a simply connected cover
  $\pi : C\to D$, the centre of $C$ is the preimage of the centre of $D$. The
  kernel of $\pi$ is a closed central flat subgroup of the reductive group $C$
  and $\pi$ is flat, surjective and locally of finite presentation, so
  `relativeCentralQuotient` applies.
- `mem_center_affinePoints`: a $K$-point of the scheme-theoretic centre of $H$
  lies in the centre of the group $H(K)$.
- `isSimplyConnected_of_localGroupIso`: simple connectedness transfers along an
  isomorphism of base changes to $K$ (`isSimplyConnected_fieldExtension_iff`).
- `exists_twisted_coboundary` (Kneser's theorem in twisted form): let $C$ be
  simply connected over a $p$-adic field, $y$ a rigid cocycle of
  $[Z_C\to C]$ for a central $Z_C$, and $b$ a locally constant Galois cocycle of
  $C(K)$ with central values. Then there is $h\in C(K)$ with
  $b(\sigma) = h^{-1}y(w)\,\sigma(h)\,y(w)^{-1}$ for every $w$ over $\sigma$.
  The inner twist $C'$ of $C$ by $y$ (`exists_rigidInnerTwist_of_cocycle`) is
  simply connected, with $\psi : C(K)\cong C'(K)$ satisfying
  $\psi(y(w)\,\sigma(g)\,y(w)^{-1}) = \sigma(\psi(g))$; since $b$ has central
  values, $\psi\circ b$ is a locally constant cocycle of $C'(K)$, which is a
  coboundary by Kneser's theorem (`LocalDuality.simplyConnectedH1`).

## The key step

`derivedCentre_central_twist`: over a $p$-adic field, with
$ad : G\to G_{\mathrm{ad}}$ an adjoint quotient, a rigid cocycle $z$ of
$[Z\to G]$ and $t\in G(K)$ with $t^{-1}\sigma(t)$ in the scheme-theoretic centre
of $G$ for all $\sigma$, there is $g\in G(K)$ with
$z(w)\,t^{-1}w(t) = g^{-1}z(w)\,w(g)$ for all $w$. The proof:

- $\pi : C\to D$ is the simply connected cover of the semisimple derived
  subgroup (`simplyConnectedCoverExistence`, `derivedSubgroupSemisimple`),
  $z_c : Z_C\to C$ the finite centre of $C$, and $P = d\circ\pi$ on $K$-points.
  The composite $p = ad\circ d\circ\pi : C\to G_{\mathrm{ad}}$ is surjective on
  $K$-points (every $g\in G(K)$ is a central element times a point of $D(K)$,
  and $\pi$ is surjective on $K$-points as $K$ is algebraically closed) with
  kernel $Z_C(K)$ (by `comap_center_eq_of_isSimplyConnectedCover` and the
  description of the centre of $G$ as the kernel of $ad$).
- The class of $ad\circ z$ has the locally constant representative
  $\sigma\mapsto ad(z(s(\sigma)))$ for a continuous section $s$ of
  $W\to\Gamma$. Kaletha's Proposition 3.6 for $[Z_C\to C]$ and $p$
  (`quotientMapStatement`) gives a rigid cocycle $y$ of $[Z_C\to C]$ and
  $k\in G(K)$ with $z(w) = k^{-1}P(y(w))\,w(k)\,c(w)$, $c(w)$ central.
- Write $t = P(s_0)\,c_1$ with $c_1$ central. Then $b(\sigma) =
  s_0^{-1}\sigma(s_0)$ is a locally constant cocycle with values in $Z_C(K)$,
  so `exists_twisted_coboundary` gives $h$, and `twist_conj_eq` shows that
  $g = k^{-1}P(h)\,k\,c_1$ works.

## The theorem

`derivedCentre_first_injective`: over a non-archimedean local field $F$ (with
$K$ algebraically closed), for $G$ with a split maximal torus, $q\circ a$ an
adjoint quotient, $q$ surjective on $K$-points with kernel $Z(K)$, the map
`schemeToQuotient W (zd ≫ d) q _` is injective, by steps 1–3 above.
