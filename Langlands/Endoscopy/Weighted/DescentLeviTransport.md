# Transport of a stable Lie class of a centralizer into the Levi

`Langlands.Endoscopy.Weighted.DescentLeviTransportStatement` compares two
descriptions of the rational Lie vectors that parametrize the matching locus
at one element $y\in Y_\eta$ in W4 §5.4, p. 152 (Waldspurger, *À propos du
lemme fondamental pondéré tordu*). On the one hand the connected centralizer
$M_{y\eta y^{-1}}$ is a closed subgroup of the Levi $M$, defined over $F$, and
the parameters at $y$ form the rational points of one geometric class in its
Lie algebra. On the other hand they are the rational vectors $Z$ of the Lie
algebra of $M$ with $y^{-1}\cdot Z\in N\cdot Z_0$, where
$N=M_\eta(\bar F)$, which is the form `transportedClass` of
`Langlands.Endoscopy.Weighted.DescentParametrization`. The statement says that
the differential of the inclusion matches the two sets, matches the rational
conjugation actions, and carries a set of representatives $\Xi[y]$ of the
$M_{y\eta y^{-1}}(F)$-classes to a set of representatives of the classes of
the rational points of $yNy^{-1}$. The file states the result and does not
prove it.

## Setting

$F$ is a field of characteristic zero and $K$ an algebraic closure of $F$
(`IsAlgClosure F K`), with $\Gamma=\mathrm{Aut}_F(K)$ (`K ≃ₐ[F] K`). $H$ and
$M$ are affine group schemes of finite type over $F$ with affine total spaces,
and $f:H\to M$ is a homomorphism.

- Geometric points: $M(K)$ is `GeometricLie.Points K M`, the group
  `M.affinePoints (CommAlgCat.of F K)`; $\Gamma$ acts on it through the
  coefficients (`GaloisPoint.coefficientAction`), and
  $j=$ `GaloisPoint.extend F K M` $:M(F)\to M(K)$ is the extension of rational
  points. The map $H(A)\to M(A)$ induced by $f$ is
  `H.affinePointsTarget f A`.
- Lie algebras: $\mathrm{Lie}(H)(F)$ is `Additive (lieKernel H F)` and
  $\mathrm{Lie}(M)(K)$ is `Additive (lieKernel M K)`. The scoped instances of
  `Langlands.Endoscopy.Weighted.GeometricLie` let $M(K)$ act on
  $\mathrm{Lie}(M)(K)$ by the adjoint representation and $\Gamma$ act through
  the coefficients. $H(F)$ acts on $\mathrm{Lie}(H)(F)$ by `adjoint H F`.
- `leviLieTransport K f Y` is
  $\Phi(Y)=df_F(Y)\in\mathrm{Lie}(M)(F)$, extended to $\mathrm{Lie}(M)(K)$:
  `lieKernelMapLinear M (Algebra.ofId F K) (Lie.targetMapLinear f F Y)`.
- $\iota:\mathrm{Lie}(H)(F)\to\mathrm{Lie}(H)(K)$ is
  `lieKernelMapLinear H (Algebra.ofId F K)`, and
  $df_K:\mathrm{Lie}(H)(K)\to\mathrm{Lie}(M)(K)$ is
  `Lie.targetMapLinear f K`; $H(K)$ acts on $\mathrm{Lie}(H)(K)$ by
  `adjoint H K`.
- `transportedClass Γ O y` is the set of $\Gamma$-fixed $Z$ with
  $y^{-1}\cdot Z\in O$, and `rationalConjugate j N y` is $j(M(F))\cap yNy^{-1}$
  (both from `Langlands.Endoscopy.Weighted.DescentParametrization`).

## Statement

Let $N\le M(K)$ be a subgroup, $y\in M(K)$, $Z_0\in\mathrm{Lie}(M)(K)$,
$W\subseteq\mathrm{Lie}(H)(K)$, and $V,S\subseteq\mathrm{Lie}(H)(F)$. Write $O=\{n\cdot Z_0 : n\in N\}$ and
$C=$ `transportedClass Γ O y`. Assume:

1. $f$ is a closed subgroup (`IsClosedSubgroup f`);
2. the image of $H(K)$ in $M(K)$ is $yNy^{-1}$;
3. a rational $Y$ lies in $V$ exactly when $\mathrm{Ad}(g)\,\iota(Y)\in W$
   for some $g\in H(K)$;
4. $W$ is nonempty;
5. $y^{-1}\cdot df_K(w)\in O$ for every $w\in W$;
6. $S\subseteq V$ meets every $H(F)$-orbit in $V$, and two members of $S$
   conjugate under $H(F)$ are equal.

Then:

1. $\Phi$ is a bijection from $V$ onto $C$;
2. $\Phi(\mathrm{Ad}(r)Y)=j(f(r))\cdot\Phi(Y)$ for $r\in H(F)$;
3. `rationalConjugate j N y` $=j(f(H(F)))$;
4. $\Phi(S)\subseteq C$, every $Z\in C$ is conjugate to a member of
   $\Phi(S)$ by an element of `rationalConjugate j N y`, and two members of
   $\Phi(S)$ conjugate by such an element are equal.

The last conclusion is the condition on the representatives in the
parametrization of the matching locus: $\Phi(\Xi[y])$ represents the classes
of the rational points of $yNy^{-1}$ in $C$.

## Source

W4 §5.4, p. 152 defines, for $y\in Y_\eta$, the group
$M_{y\eta y^{-1}}=yM_\eta y^{-1}$, defined over $F$, and the set $\Xi[y]$ of
representatives of the $M_{y\eta y^{-1}}(F)$-conjugacy classes in the rational
points of $y\cdot\mathcal O$, following the lemma of §3.8 of Waldspurger,
*L'endoscopie tordue n'est pas si tordue* (pp. 35–38). In the application
$H=M_{y\eta y^{-1}}$, $f$ its inclusion in $M$, $N=M_\eta(K)$, and $V$ is the
rational locus of the toral class attached to $y$ by the diagram of §3.8.
The statement itself is an instance of Galois descent for the closed subgroup
$H$: hypothesis 5 fixes which geometric class of $\mathrm{Lie}(H)$ corresponds
to $y\cdot O$, and the conclusions follow from the injectivity of $df$ and of
$H(K)\to M(K)$ and from the descent of Galois-fixed points and Lie vectors.

## Design notes

- The geometric class is given by the set $W$ of geometric vectors rather
  than by a member of $V$, because the rational locus $V$ may be empty; then
  conclusion 1 says that $C$ is empty too. The shape of hypothesis 3 is that
  of `stableToralClass` (`Langlands.Endoscopy.Weighted.StableToralClass`),
  with $W$ the set of images of the toral vectors with prescribed character
  values. With $W=\{\iota(Y_0)\}$ for a rational $Y_0$, hypotheses 3–5 say
  that $V$ is the rational locus of the geometric class of $Y_0$ and that
  $y^{-1}\cdot\Phi(Y_0)\in O$.
- Since $df_K$ is injective and the image of $H(K)$ is $yNy^{-1}$,
  hypotheses 2 and 5 force all members of $W$ into one $H(K)$-orbit.
- The algebraic closure enters only through `IsAlgClosure F K` with
  `CharZero F`, which makes $K/F$ Galois.
- The orbit $O=N\cdot Z_0$ is written out as the set
  `{Z | ∃ n ∈ N, n • Z₀ = Z}`.
