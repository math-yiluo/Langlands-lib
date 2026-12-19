# Direction of the height of a unipotent point in an adjacent chamber

This file proves elementary inputs for the direction half of the
positivity of negative Iwasawa heights (Arthur, *The characters of discrete
series as orbital integrals*, Invent. Math. 32 (1976), Lemma 3.6;
Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3). For chambers \(S\), \(S'\) of \(\mathfrak a\) adjacent along
\(v\) and \(n\) in the unipotent group of \(S'\), the height
\(H_S(n)\in\mathfrak a\) is a multiple of \(v\). In the argument this file
serves, that is shown by pairing \(H_S(n)\) with characters of centralizers of
cocharacters in the common wall. The statements below are the parts of that
argument that need no group theory; the last one,
`RootRealization.exists_neg_eq_smul_of_rootWeights`, assembles them into
the direction and the sign of \(-H_S(n)\) from hypotheses about sums of
roots.

## Characters that kill the height

`TwistedHeightData` (in `Langlands.Endoscopy.Weighted.TwistedHeight`)
records an Iwasawa decomposition \(g = u\,m\,k\) for each chamber, with
\(u\in N(P)\), \(m\) in the Levi factor \(M(F)\) and \(k\) in the compact
group \(K = U.K\). The height of \(g\) in \(P\) is the height of \(m\).
`height_pair` gives \(\exp\langle\chi, H_P(umk)\rangle = |\chi(m)|\).

- `TwistedHeightData.pair_height_eq_zero_of_hom`: take a group \(H\), a
  homomorphism `incl : H →* G(F)` and a real character
  `wt : H →* ℝ`. Assume every point of \(N(S)\) and every point of
  \(N(S')\) is the image of a point where `wt` is \(1\). Assume `wt` is
  \(1\) at every point whose image lies in \(K\). Finally assume that for
  each \(m\in M(F)\) the point \(m\) of \(G(F)\) is the image of a point
  where `wt` equals \(|\chi(m)|\). Then
  \(\langle\chi, H_S(n)\rangle = 0\) for every \(n\in N(S')\). The proof
  writes \(n = u\,m\,k\) with \(u\in N(S)\). It lifts \(u\), \(m\) and \(n\)
  to \(H\) and lifts \(k\) as \((\tilde u\tilde m)^{-1}\tilde n\). Then
  `wt` of the lift of \(m\) is \(1\), and `height_pair` gives
  \(\exp\langle\chi,H_S(n)\rangle = 1\). The intended case is \(H = P(F)\)
  for a parabolic subgroup \(P\) that contains both unipotent groups, with
  `wt` the absolute value of a character of \(P\).
- `TwistedHeightData.pair_height_nonpos`: if \(|\chi(m)|\le 1\), then
  \(\langle\chi, H_S(u\,m\,k)\rangle\le 0\). This follows from
  `height_pair` and \(\exp x\le 1\iff x\le 0\).

## A quadratic form built from the roots

- `exists_eq_smul_of_rootForm`: let \(R\) be a finite set of vectors with
  positive weights \(m_\beta\), and put
  \(B(y,z)=\sum_{\beta\in R} m_\beta\langle\beta,y\rangle\langle\beta,z\rangle\).
  Let \(x, v\) lie in a subspace \(\mathfrak a\), with \(v\ne 0\). Assume
  \(B(\mu,x)=B(\mu,v)=0\) for every \(\mu\in\mathfrak a\) orthogonal to
  \(v\). Assume also that every \(z\in\mathfrak a\) orthogonal to all of
  \(R\) is orthogonal to \(x\) and to \(v\). Then \(x = t\,v\) for some real
  \(t\). Proof: put \(t=\langle v,x\rangle/\langle v,v\rangle\) and
  \(y = x - t v\). Then \(y\perp v\), so
  \(B(y,y) = B(y,x) - t\,B(y,v) = 0\). Every term of \(B(y,y)\) is
  nonnegative, so \(y\) is orthogonal to all of \(R\). Therefore
  \(\langle y,y\rangle = \langle y,x\rangle - t\langle y,v\rangle = 0\).

In the application the weights are the dimensions of the root spaces. The
linear form \(B(\mu,\cdot)\) is the logarithm of the absolute value of the
determinant character of the centralizer of \(\mu\) on the
\(\mu\)-graded pieces of the Lie algebra.

## Linear forms vanishing on a wall

- `eq_zero_of_int_kernel`: let `V : Λ →+ E` be a family of vectors indexed
  by an additive group, and let \(\varphi\) be a linear form that takes
  integer values on it. A linear form \(g\) that vanishes on the members of
  the family lying in \(\ker\varphi\) also vanishes on
  \(\ker\varphi\cap\operatorname{span}V\). If \(\varphi\circ V\ne 0\), pick
  \(y_0\) with \(\varphi(V y_0) = z_0\ne 0\). For each \(y\), the lattice
  element \(z_0 y - \varphi(V y)\,y_0\) lies in the kernel. Hence
  \(g - (g(Vy_0)/z_0)\,\varphi\) vanishes on the family, and so on its span.
- `sum_mul_eq_zero_of_fibres`: let \(W\) be a finite family on which a
  real function `val` takes integer values, and let \(c\) be real numbers
  whose sum over each fibre \(\{\beta : \mathrm{val}\,\beta = k\}\),
  \(k\in\mathbb Z\), is zero. Then \(\sum_{\beta\in W} p(\mathrm{val}\,\beta)\,c_\beta = 0\)
  for every function \(p:\mathbb R\to\mathbb R\). The proof regroups the sum
  by the fibres of \(\lfloor\mathrm{val}\rfloor\).
- `inner_restrictedRoot_of_isLeviSpace`: let \(\mathfrak a\) be a Levi
  space of \(R\) (an intersection of root hyperplanes, `IsLeviSpace`), and
  let \(d\) be orthogonal to every root of \(R\) that vanishes on
  \(\mathfrak a\). Then \(\langle d, \alpha_{\mathfrak a}\rangle =
  \langle d,\alpha\rangle\) for every vector \(\alpha\), where
  \(\alpha_{\mathfrak a}\) is the orthogonal projection of \(\alpha\) onto
  \(\mathfrak a\) (`restrictedRoot`). Proof: write
  \(\mathfrak a = \bigcap_{\beta\in R_0}\beta^\perp\). The orthogonal
  complement of the span \(W\) of \(R_0\) lies in \(\mathfrak a\), so
  \(\mathfrak a^\perp\subseteq W^{\perp\perp} = W\), and \(d\perp W\). Since
  \(\alpha-\alpha_{\mathfrak a}\in\mathfrak a^\perp\), the claim follows.
- `RootRealization.eq_zero_of_closedWall`: let \(S\), \(S'\) be chambers
  of the subtorus space \(\mathfrak a\) (`Rr.subtorusSpace f`) adjacent
  along \(v\). Let \(g\) be a linear form that vanishes at
  \(x_q = {}\)`Rr.vector (q ≫ f)` for every cocharacter \(q\) of \(A\) in the
  closed common wall: \(\langle v, x_q\rangle = 0\), and every root
  \(\alpha\in R\) whose restriction to \(\mathfrak a\) is not a multiple of
  \(v\) satisfies \(\langle\alpha,x_q\rangle\ge 0\) if \(\alpha\in S\) and
  \(\langle\alpha,x_q\rangle\le 0\) if \(\alpha\notin S\). Then \(g\)
  vanishes on \(\mathfrak a\cap v^\perp\). Proof: `exists_wall_cocharacter` gives a
  cocharacter \(\ell\) orthogonal to \(v\) at which every root whose
  restriction is not a multiple of \(v\) has its sign on \(S\); on both
  chambers these roots have the same membership. Roots whose restriction is
  a multiple of \(v\) vanish on \(v^\perp\). So for every cocharacter \(q\)
  orthogonal to \(v\) and every large enough \(N\), the vector of
  \(N\ell + q\) lies in the closed common wall, and \(g(q) = g(N\ell+q) -
  N\,g(\ell) = 0\). The restriction \(v\) of a root \(\alpha_0\in S\)
  pairs integrally with cocharacter vectors (`exists_int_inner_vector`), and
  the cocharacter vectors span \(\mathfrak a\). So
  `eq_zero_of_int_kernel` with \(\varphi = \langle\alpha_0,\cdot\rangle\)
  finishes the proof.

## Direction and sign from sums of roots

- `RootRealization.exists_neg_eq_smul_of_rootWeights`: let \(S\), \(S'\)
  be chambers of \(\mathfrak a\) adjacent along \(v\). Let \(W\) be a finite
  set of vectors with weights \(m_\beta>0\), such that every root of \(R\)
  lies in \(W\) or is orthogonal to \(\mathfrak a\), and every member of
  \(W\) is a root or is orthogonal to \(\mathfrak a\). Let
  \(H\in\mathfrak a\). Assume:
  1. for every cocharacter \(q\) in the closed common wall (as in
     `eq_zero_of_closedWall`) and every integer \(k\),
     \(\sum_{\langle\beta,x_q\rangle = k} m_\beta\langle\beta,H\rangle = 0\)
     and \(\sum_{\langle\beta,x_q\rangle = k} m_\beta\langle\beta,v\rangle = 0\);
  2. for every regular cocharacter \(q\) whose positive roots are \(S\),
     \(\sum_{\langle\beta,x_q\rangle > 0} m_\beta\langle\beta,H\rangle\le 0\);
  3. \(H\) is orthogonal to every vector of \(\mathfrak a\) orthogonal to
     all roots of \(R\).

  Then \(-H = r\,v\) for some \(r\ge 0\).

  Proof. Members of \(W\) pair integrally with cocharacter vectors. By
  `sum_mul_eq_zero_of_fibres` (with \(p\) the identity), hypothesis 1 gives
  \(B(x_q,H) = B(x_q,v) = 0\) for wall cocharacters \(q\), where
  \(B(y,z) = \sum_{\beta\in W} m_\beta\langle\beta,y\rangle\langle\beta,z\rangle\).
  By `eq_zero_of_closedWall` the same holds for every
  \(\mu\in\mathfrak a\cap v^\perp\). Hypothesis 3, and the fact that \(v\)
  is the restriction of a root \(\alpha_0\in S\), give the remaining
  hypotheses of `exists_eq_smul_of_rootForm`, so \(H = t\,v\).

  For the sign, take the wall cocharacter \(\ell\) of
  `exists_wall_cocharacter` and a regular cocharacter \(\tau\) of \(S\)
  (`exists_regular_cocharacter`). The members \(\beta\) of \(W\) with
  \(\langle\beta,x_\ell\rangle>0\) also have \(\langle\beta,x_\tau\rangle>0\),
  and by hypothesis 1 and `sum_mul_eq_zero_of_fibres` (with \(p\) the
  indicator of \((0,\infty)\)) their weighted pairings with \(H\) sum to
  \(0\). The remaining members \(\beta\) with \(\langle\beta,x_\tau\rangle>0\)
  vanish at \(x_\ell\), so their restrictions are positive multiples of
  \(v\) and \(m_\beta\langle\beta,v\rangle>0\). Hypothesis 2 at \(\tau\)
  then reads \(t\sum_\beta m_\beta\langle\beta,v\rangle\le 0\) with a
  positive sum, so \(t\le 0\) and \(r=-t\).

In the application \(H = H_S(n)\) for \(n\in N(S')\), \(W\) is the set of
relative roots with \(m_\beta\) the dimension of the root space, the fibre
sums of hypothesis 1 restrict to determinant characters of the centralizer of
\(x_q\) on graded pieces of the Lie algebra, and the sum in hypothesis 2 is
\(\log|\delta(m)|\) for the determinant \(\delta\) of the adjoint action on
the Lie algebra of the unipotent radical of the parabolic subgroup of
\(\tau\).
