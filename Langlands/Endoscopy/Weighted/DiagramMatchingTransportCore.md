# The group-theoretic core of compatible Galois transport

The module `Langlands.Endoscopy.Weighted.DiagramMatchingTransportCore` proves
the argument behind `DiagramMatchingTransportStatement` (module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransport`) for abstract groups.
The scheme-theoretic inputs appear as hypotheses. The module
`Langlands.Endoscopy.Weighted.DiagramMatchingTransportReduction` supplies them
for a reference diagram.

## Setting

The groups are \(G\), \(H\), the cover \(C\), and commutative \(T\), \(U\).
A topological group \(\Gamma\) acts on all of them by
`MulDistribMulAction`. The homomorphisms are \(v:C\to G\), \(i:T\to G\),
\(j:U\to H\) and \(q:T\to U\), and \(R\le C\) is a subgroup.
\(B\) is a twisted space over \(G\), and \(\delta_0\) is a point of it with
\(\theta=\) `B.ad δ₀`. Conjugation in the twisted space is
`B.conj x p` \(=x^{-1}px\). The fixed-group Weyl elements
`diagramFixedWeyl R v i` are the automorphisms \(w\) of \(T\) with
\(i(w x)=v(n)\,i(x)\,v(n)^{-1}\) for some \(n\in C\) normalizing \(R\).

## Elementary lemmas

- `diagramFixedWeyl_mul_mem`, `diagramFixedWeyl_inv_mem`: the fixed-group
  Weyl elements form a group. Products and inverses of the normalizers
  realize them.
- `diagramFixedWeyl_apply_of_mem_center`: if \(i\) is injective and
  \(i(t)\) is central, then every \(w\) fixes \(t\).
- `diagramFixedWeyl_eq_of_quotient`: suppose \(w\mapsto q\circ w\) respects
  the fibres of \(q\), and a fixed-group Weyl element with
  \(q(w a)=q(a)\) is trivial. If \(i(t)\) is central and
  \(q(w_1 s)=q(w_2 s)=q(t a)\), then \(w_1=w_2\). Indeed
  \(u=w_2w_1^{-1}\) fixes \(t\), and \(q(u(t a))=q(t a)\), so
  \(q(u a)=q(a)\).
- Twisted spaces (section `Twisted`): left translations are injective
  (`matchingCore_left_injective`). Left translation by a central element
  commutes with conjugation (`matchingCore_conj_left`) and keeps the
  centralizer (`matchingCore_centralizer_left`). Commutativity of a
  centralizer is invariant under conjugating the point
  (`matchingCore_isMulCommutative_of_conj`).
- Galois actions (section `Action`): \(\sigma\mapsto g\,\sigma(g)^{-1}\) is
  a cocycle (`matchingCore_cocycle`). The transported maps
  \(y\mapsto \operatorname{Ad}(g\,\sigma(g)^{-1})(\sigma y)\) compose as an
  action (`matchingCore_transport_mul`). Two small identities follow:
  `matchingCore_conj_smul` and `matchingCore_smul_injective`.
- `matchingCore_normalizes`: suppose \(j\) is equivariant, \(j(c)\) is
  central, the centralizer of \(j(\alpha)\) lies in \(j(U)\), and
  \(\operatorname{Ad}(y)(\sigma\, j(\alpha))=j(c)\,j(\alpha)\). Then
  \(\operatorname{Ad}(y)\) maps \(j(U)\) onto itself. The map
  \(x\mapsto \operatorname{Ad}(y)(\sigma x)\) preserves commuting with
  \(j(\alpha)\), so it sends \(j(U)\) into \(j(U)\). For the reverse
  inclusion, apply it to \(\sigma^{-1}\) of an element of \(j(U)\).
- `matchingCore_conj_rational`: write \(\delta=g^{-1}(i(a)\delta_0)g\), so
  that the chart coordinate of \(\delta\) is
  \(x_0=g^{-1}\,i(a)\,\theta(g)\) (`TwistedSpace.conj_chart_eq_iff`). If
  \(\sigma x_0=i(z_\sigma)x_0\) with \(i(z_\sigma)\) central, then
  conjugation by \(g\,\sigma(g)^{-1}\) sends \(i(z_\sigma a)\delta_0\) to
  \(i(\sigma a)\delta_0\).
- `matchingCore_conj_rationalH`: write \(\gamma=h^{-1}j(q a)h\). If
  \(\sigma\gamma=j(q z_\sigma)\gamma\) with \(j(q z_\sigma)\) central, then
  \(\operatorname{Ad}(h\,\sigma(h)^{-1})(\sigma\, j(q a))=
  j(q z_\sigma)\,j(q a)\).
- `matchingCore_centralizer_le`: assume the centralizer of \(j(U)\) lies in
  \(j(U)\) and the centralizer of \(\gamma\) is commutative. Then the
  centralizer of \(j(q a)\) lies in \(j(U)\). Conjugating by \(h\) carries
  it to the centralizer of \(\gamma\), which contains \(h^{-1}j(U)h\), so
  its elements commute with \(j(U)\).

## The main theorem `matchingTransport_core`

The hypotheses are:

- the Galois equivariance of \(v,i,j,\theta\), and \(\theta\circ v=v\);
- \(i\) and \(j\) are injective, and the centralizer of \(j(U)\) lies in
  \(j(U)\);
- the orbit maps \(\sigma\mapsto\sigma x\) on \(G\) and \(H\) are locally
  constant;
- density: every closed subgroup of \(\Gamma\) containing the subgroup
  \(I\) and the element \(\varphi\) is \(\Gamma\);
- inertia: \(q\) commutes with every \(\tau\in I\);
- `DiagramWeylComparison φ R v i j q`;
- the three clauses of regular Weyl transport, as in
  `DiagramRegularWeylStatement`: \(v^{-1}(i(T))=R\); fixed-group Weyl
  elements respect the fibres of \(q\); and, for a regular point \(i(b)\delta_0\)
  with commutative centralizer, the centralizer lies in \(i(T)\), every
  transporter to \(i(b')\delta_0\) acts by a Weyl element \(w\) with
  \(q(w b')=q(b)\), and such a \(w\) is unique;
- realization, as in `DiagramWeylRealizationStatement`: a locally constant
  family \(n_\sigma\) of normalizers of \(R\) satisfying the cocycle law
  modulo \(R\) is \(c\,\sigma(c)^{-1}\) modulo \(R\);
- the central cocycle \(z\) with \(i(z_\sigma)\) and \(j(q z_\sigma)\)
  central, and the data and rationality conditions of the target.

The conclusion is: there is \(c\in C\) such that for every \(\sigma\) one
automorphism \(w_\sigma\) of \(T\) satisfies all three of the following.

1. \(i(w_\sigma x)=\operatorname{Ad}(g\,\sigma(g)^{-1})(i x)\).
2. \(i(w_\sigma x)=\operatorname{Ad}(v(c)\,\sigma(v(c))^{-1})(i x)\).
3. \(j(q(w_\sigma(\sigma x)))=
   \operatorname{Ad}(h\,\sigma(h)^{-1})(\sigma\, j(q x))\).

The proof proceeds in these steps.

1. *Weyl elements of the transporters.* The centralizer of
   \(i(a)\delta_0\) is commutative, by
   `matchingCore_isMulCommutative_of_conj`. The same holds for each central
   translate \(i(z_\sigma a)\delta_0\). By `matchingCore_conj_rational`,
   \(g\,\sigma(g)^{-1}\) is a transporter from \(i(z_\sigma a)\delta_0\) to
   \(i(\sigma a)\delta_0\). Regular Weyl transport then gives
   \(w_\sigma\in W\) with property (1) and
   \(q(w_\sigma(\sigma a))=q(z_\sigma a)\). By injectivity of \(i\),
   \(w_1=1\) and
   \(w_{\sigma\tau}(\sigma\tau x)=w_\sigma(\sigma\, w_\tau(\tau x))\).
2. *Normalizers.* Let \(N(y)\) be a choice (`Classical.epsilon`) of
   \(n\in C\) normalizing \(R\) with \(\operatorname{Ad}(v n)=
   \operatorname{Ad}(y)\) on \(i(T)\), and put
   \(n_\sigma=N(g\,\sigma(g)^{-1})\). It is locally constant because
   \(\sigma\mapsto\sigma g\) is.
3. *Cocycle law modulo \(R\).* The element
   \(m=n_{\sigma\tau}^{-1}n_\sigma\,\sigma(n_\tau)\) satisfies
   \(\operatorname{Ad}(v m)=1\) on \(i(T)\). Since \(\theta(v m)=v m\),
   \(v(m)\) centralizes \(i(a)\delta_0\), hence lies in \(i(T)\). Then
   \(m\in v^{-1}(i(T))=R\).
4. *Realization.* Realization gives \(c\) with
   \(n_\sigma^{-1}c\,\sigma(c)^{-1}\in R\). The field `torus` of
   `DiagramWeylComparison` puts \(v(R)\) in \(i(T)\). So
   \(v(c)\,\sigma(v c)^{-1}=v(n_\sigma)\,i(t)\), which gives (2) because
   \(T\) is commutative.
5. *The endoscopic side.* By `matchingCore_centralizer_le`,
   `matchingCore_conj_rationalH` and `matchingCore_normalizes`,
   \(h\,\sigma(h)^{-1}\) normalizes \(j(U)\). The set \(S\) of those
   \(\sigma\) for which (3) holds is a subgroup, because
   \(A_\sigma(y)=\operatorname{Ad}(h\,\sigma(h)^{-1})(\sigma y)\) is an
   action and step 1 gives the analogous law for \(w\). It is closed.
   Indeed, \(\sigma\mapsto w_\sigma(\sigma x)\) is locally constant
   (`IsLocallyConstant.desc` through the injective \(i\)), and the
   equalizer of two locally constant maps is closed (with the discrete
   topology on \(H\)).
6. *Inertia and Frobenius lie in \(S\).* Let \(w'\) be a fixed-group Weyl
   element with \(A_\sigma(j(q x))=j(q(w'(\sigma x)))\). Evaluating at \(a\)
   gives \(q(w'(\sigma a))=q(z_\sigma a)\), so `diagramFixedWeyl_eq_of_quotient`
   forces \(w'=w_\sigma\) and \(\sigma\in S\). For \(\tau\in I\), \(w'\) is
   the lift of \(\operatorname{Ad}(h\,\tau(h)^{-1})\) given by the field
   `lift`, since \(q\) commutes with \(\tau\). For \(\varphi\), \(w'\) is
   that lift composed with the Weyl element of the field `frobenius`.
7. By density, \(S=\Gamma\), and \(c\) and \(w_\sigma\) give the conclusion.
