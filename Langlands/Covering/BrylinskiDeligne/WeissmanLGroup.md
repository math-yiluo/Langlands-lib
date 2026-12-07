# Weissman's L-group over \(F^\times/F^{\times n}\): the double-twisted coordinate Hopf algebra

The module `Langlands.Covering.BrylinskiDeligne.WeissmanLGroup` builds the coordinate algebra of
Weissman's L-group of the degree-\(n\) cover attached to a Weyl-invariant quadratic form \(Q\)
over a \(p\)-adic field \(F\), in the central, finite-quotient form of the module
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. It is the central double twist of the
coordinate Hopf algebra \(\mathcal{O}(G^\vee)\) of the dual group over the finite group
\(E = F^\times/F^{\times n}\), with Weissman's twisting datum from
`Langlands.Covering.BrylinskiDeligne.WeissmanTwistData`. Given proofs of the three axiom
statements of the central double twist, the module also gives its Hopf algebra structure and
its relative spectrum, a group scheme over \(k\). All declarations are in the namespace
`Langlands.Covering.BrylinskiDeligne`.

## Conventions

`G` is a group scheme over a field with a split pinning `P` and an affine structure map, `Q` a
Weyl-invariant quadratic form, \(n \neq 0\) (`[NeZero n]`), and \(k\) a field in the same
universe. The module uses the following declarations of the module
`Langlands.Covering.BrylinskiDeligne.DualGroup`: the dual group `dualGroup Q n k` over \(k\),
its centre `dualCentre Q n k` \(= D(Y_{Q,n}/Y^{sc}_{Q,n})\), the embedding
`dualCentreHom Q n k` of the centre and its centrality `isCentral_dualCentreHom`. Write
\(M\) = `weissmanCentreLattice Q n` \(= Y_{Q,n}/Y^{sc}_{Q,n}\). The underlying scheme of the dual
group is affine, because its structure morphism is affine (`isAffine_of_isAffineHom`, used as a
local instance). So its coordinate Hopf algebra `AffineCoordinates.hopfAlgebra (dualGroup Q n k)`
is defined.

## The grading by the centre

- `dualCentreCoordinateMap Q n k : AffineCoordinates.hopfAlgebra (dualGroup Q n k) ⟶
  Diagonalizable.hopfAlgebra (CommRingCat.of k) M` is the coordinate map
  \(r : \mathcal{O}(G^\vee) \to k[M]\) of the embedding of the centre: it is
  `AffineCoordinates.diagonalizablePullback (dualCentreHom Q n k)`, a morphism of commutative
  Hopf algebras over \(k\).
- `isCentral_dualCentreCoordinateMap` states that \(r\) (its underlying bialgebra map) is
  central in the sense of `GroupAlgebraComodule.IsCentral`:
  \(\operatorname{swap} \circ (\mathrm{id} \otimes r) \circ \Delta = (r \otimes \mathrm{id}) \circ
  \Delta\). So \(r\) satisfies the hypothesis under which the axiom statements of the central
  double twist are formulated.

## The finite group \(E\)

Let `F : PadicField p` carry the topology, valuative relation and local-field structure of
`F.canonicalTopologicalData` (local instances).

- `finite_unitsModPow F n` proves that \(E = F^\times/F^{\times n}\) (`UnitsModPow F.Carrier n`)
  is finite.
- `unitsModPowFintype F n` and `unitsModPowDecidableEq F n` are the chosen `Fintype` structure
  (`Fintype.ofFinite`) and decidable equality (`Classical.decEq`) on \(E\). They are
  definitions, not global instances; the declarations below use them as local instances, and so
  their statements depend on these choices.

## The coordinate algebra, the Hopf algebra and the group scheme

Fix in addition, with \(G\) over `F.Carrier`, the hypothesis `hζ` that \(F\) contains a
primitive \(n\)-th root of unity, a character `χ : rootsOfUnity n F.Carrier →* kˣ` and a
bisector `D : Bisector Q.form` of `Q` that is fair (`hfair : D.IsFair P`).

- `WeissmanLGroupCoordinates F Q n hζ k χ D hfair` is the type
  `DoubleTwist r (weissmanTwistDatum F Q n hζ χ D hfair)`: the functions
  \(E \to \mathcal{O}(G^\vee)\) with the commutative \(k\)-algebra structure of the central double
  twist. Let \(h : E \times E \to k^\times\) be the Hilbert pairing followed by `χ`
  (`unitsHilbertPairing`), \(q : M \to \mathbb{Z}/n\) the class of \(Q\) and
  \(c : M \times M \to \mathbb{Z}/2\) the class of the bisector (`weissmanQuadraticClass`,
  `weissmanBisectorClass`). The product is twisted in each fibre \(e\) by
  \(\tau_e(a, b) = h(e, e)^{c(a, b)}\), and the comultiplication of the double twist by
  \(\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m)}\) (`weissmanTwistDatum_τ`, `weissmanTwistDatum_σ`).
- `weissmanLGroupHopfAlgebra F Q n hζ k χ D hfair h₁ h₂ h₃` is the `HopfAlgebra k` structure
  `DoubleTwist.hopfAlgebra` on this algebra. Its arguments `h₁`, `h₂`, `h₃` are proofs of
  `DoubleTwistCoalgebraStatement`, `DoubleTwistBialgebraStatement` and
  `DoubleTwistAntipodeStatement` (all universe parameters equal to `u`); they are applied to
  \(k\), \(M\), \(\mathcal{O}(G^\vee)\), \(E\), \(r\) with `isCentral_dualCentreCoordinateMap`
  and Weissman's twisting datum. The module `GroupAlgebraDoubleTwist` states these three axiom
  statements, and this module takes their proofs as arguments: the Hopf algebra, its object in
  `CommHopfAlgCat` and the group scheme below are functions of such proofs. The Library proves
  the three statements, for all universe parameters, as `doubleTwistCoalgebraStatement`
  (`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistCoalgebra`), `doubleTwistBialgebra`
  (`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistBialgebra`) and
  `doubleTwistAntipodeStatement` (`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwistAntipode`);
  this module does not import these modules, and a module that does can pass these proofs, at
  universe `u`, to `weissmanLGroupHopfAlgebra`, `weissmanLGroupHopf` and `weissmanLGroup`.
- `weissmanLGroupHopf F Q n hζ k χ D hfair h₁ h₂ h₃` is this commutative Hopf algebra as an
  object of `CommHopfAlgCat (CommRingCat.of k)`.
- `weissmanLGroup F Q n hζ k χ D hfair h₁ h₂ h₃ : GroupScheme (Spec (CommRingCat.of k))` is its
  relative spectrum, the image of the object above under Mathlib's functor `hopfSpec`: Weissman's
  L-group over \(E\), as a group scheme over \(k\).

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014),
§3 (pp. 103–113), works over a local field \(F \neq \mathbb{C}\) with \(n\) dividing the number
of roots of unity of \(F\) (p. 103). The commutative Hopf algebra
\(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde G^\vee)\) over \(\mathbb{Z}\), where
\(\Gamma_F = \operatorname{Gal}(\bar F/F)\) and \(\tilde G^\vee\) is the dual group over
\(\mathbb{Z}\), is twisted twice, with \(h(\gamma_1, \gamma_2) =
\operatorname{Hilb}_n(\operatorname{rec}(\gamma_1), \operatorname{rec}(\gamma_2))\) (p. 104):

- Construction 3.7 (p. 107) uses the auxiliary function
  \(\sigma(y; \gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\) to define the
  \((1,2)\)-cocycle \(\tau\) with
  \(\tau(1^\diamond_y)(\gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\) for
  \(y \in Y_{Q,n}\), which twists the comultiplication (written \(\Delta_\tau\));
- Construction 3.11 (p. 108) defines the symmetric \((2,1)\)-cocycle \(\chi\) with
  \(\chi(1^\diamond_{y_1}, 1^\diamond_{y_2})(\gamma) = h(\gamma, \gamma)^{C(y_1, y_2)}\) for a
  fair bisector \(C\) of \(Q\), which twists the multiplication.

Construction 3.15 (pp. 111–112) shows that the pair \((\tau, \chi)\) is compatible and that
\(\chi\) is involutive, and Theorem 3.16 (p. 112) states that the double twist
\(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi} \mathcal{O}(\tilde G^\vee)\) is a commutative Hopf
algebra over \(\mathbb{Z}\). Weissman defines the L-group \({}^L\tilde G^\vee\) as its spectrum,
a group scheme over \(\mathbb{Z}\) (p. 112).

The coefficients \(\sigma_m\) and \(\tau_e\) of the twisting datum used here are the central,
finite-quotient forms of Weissman's comultiplication twist \(\tau\) and multiplication twist
\(\chi\), respectively: the module's \(\sigma\) has the formula of Weissman's auxiliary function
\(\sigma\), and the module's \(\tau\) has the formula of his \(\chi\) (see the Markdown of
`WeissmanTwistData`). Below, \(\tau\) and \(\chi\) without indices denote Weissman's cocycles,
and the module's character argument is written `χ`.
`weissmanLGroup` is the following variant of his construction.

- **The finite quotient \(E\) instead of the Galois group.** The function \(h\) depends on
  \(\gamma_1, \gamma_2\) only through the images of \(\operatorname{rec}(\gamma_1),
  \operatorname{rec}(\gamma_2)\) in \(F^\times/F^{\times n}\), since the Hilbert symbol of order
  \(n\) is trivial on \(n\)-th powers. So both twists factor through the finite quotient
  \(E = F^\times/F^{\times n}\) of \(\Gamma_F\), and here the Galois variables are replaced by
  elements of \(E\): the algebra of functions \(E \to \mathcal{O}(G^\vee)\) takes the place of
  \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde G^\vee)\). This factorization is a
  mathematical remark; the module does not formalize it.
- **Central weights.** Weissman's twists are toral, indexed by the weights \(Y_{Q,n}\) of the
  maximal torus of the dual group. Here they are applied through the coordinate map \(r\) of the
  centre and are indexed by the central weights \(M = Y_{Q,n}/Y^{sc}_{Q,n}\). Weissman's forms
  descend to \(M\): since \(Q(\tilde\alpha_i^\vee) \in n\mathbb{Z}\), the auxiliary function
  \(\sigma\) defining \(\tau\) is trivial on the modified coroots (proof of Construction 3.7,
  p. 107). For \(n\) even, \(C(\tilde\alpha_i^\vee, y) = 0\) for all \(y\): when
  \(Q(\alpha_i^\vee)\) is odd because \(n_i\) is even, and when \(Q(\alpha_i^\vee)\) is even by
  fairness of \(C\) (proof of Construction 3.15, p. 111). For \(n\) odd,
  \(h(\gamma, \gamma) = 1\) (p. 109). The module
  `WeissmanTwistData` proves the descent of \(Q \bmod n\) and of the bisector modulo \(2\) and
  explains its conventions (it uses \(c = 0\) for \(n\) odd). That the central double twist
  agrees with Weissman's toral one is not formalized.
- **A field \(k\) with a character `χ` instead of \(\mathbb{Z}\).** Weissman's twists take
  values in \(\{\pm 1\} \subset \mathbb{Z}\). Here the Hilbert pairing takes values in
  \(\mu_n(F)\) and is followed by the character `χ : rootsOfUnity n F.Carrier →* kˣ` (not
  Weissman's cocycle \(\chi\)). For \(n\) even and `χ (-1) = -1`, the values are the images of
  Weissman's signs in \(k\). For \(n\) odd, \(-1 \notin \mu_n(F)\) and both twists are trivial:
  for the multiplication twist this holds by construction, for the comultiplication twist it is
  a mathematical remark explained, but not formalized, in the Markdown of `WeissmanTwistData`.
  The base is a field because the dual group `dualGroup Q n k` of the Library is defined over
  fields. The hypothesis `hζ` corresponds to Weissman's assumption that \(n\) divides the number
  of roots of unity of \(F\).
- **The Hopf axioms are arguments.** In place of Theorem 3.16, the module takes proofs of the
  three axiom statements of the central double twist as arguments and does not prove them; the
  Library's proofs of these statements are named above.

The following are not part of this module: the pull-back of the L-group over \(E\) to the
Galois group \(\Gamma_F\) or to the Weil group of \(F\); the Hopf algebra homomorphisms
\(\mathcal{O}(\Gamma_F) \to \mathcal{O}(\Gamma_F) \otimes_{\tau,\chi}
\mathcal{O}(\tilde G^\vee) \to \mathcal{O}(\tilde G^\vee)\) and the corresponding maps
\(\tilde G^\vee \to {}^L\tilde G^\vee \to \Gamma_F\) of Theorem 3.16 (p. 112), and
Proposition 3.17 (pp. 112–113: the first map is a closed embedding identifying
\(\tilde G^\vee\) with the kernel of the second, which is faithfully flat), as well as their
analogues \(G^\vee \to {}^L G_E \to E\) over \(E\); and the comparison with the L-group
extension of the module `Langlands.Covering.BrylinskiDeligne.LocalLGroup`, which follows
Gan–Gao.

## Proofs

- `isCentral_dualCentreCoordinateMap` is `AffineCoordinates.isCentral_diagonalizablePullback`
  applied to `isCentral_dualCentreHom`.
- `finite_unitsModPow` obtains `CharZero F.Carrier` from the injectivity of
  `algebraMap (Padic p) F.Carrier` (`charZero_of_injective_algebraMap`), so that \(n \neq 0\) in
  \(F\) (`Nat.cast_ne_zero.2 (NeZero.ne n)`). It then applies the Library's
  `Local.finite_quotient_range_powMonoidHom`, which states that \(K^\times/K^{\times n}\) is
  finite for a nonarchimedean local field \(K\) in which \(n\) is invertible.
- The remaining declarations are definitions.
