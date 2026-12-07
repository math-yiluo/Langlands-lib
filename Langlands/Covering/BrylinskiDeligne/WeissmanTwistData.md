# The twisting data of Weissman's L-group of a Brylinski–Deligne cover

The module `Langlands.Covering.BrylinskiDeligne.WeissmanTwistData` constructs, for a
Brylinski–Deligne cover of a split group over a \(p\)-adic field, the twisting datum
`DoubleTwistDatum` of the central double twist
(`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`) given by Weissman's two twists.
The weights are the characters \(M = Y_{Q,n}/Y^{sc}_{Q,n}\) of the centre of the dual group, the
finite group is \(E = F^\times/F^{\times n}\), and the twists are
\[
\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m)}, \qquad \tau_e(a, b) = \varepsilon(e)^{c(a, b)},
\]
built with `DoubleTwistDatum.ofForms` from `Langlands.RingTheory.Coalgebra.DoubleTwistDatumOfForms`.
Here \(q\) is the class of \(Q\) modulo \(n\); \(c\) is the class of a fair bisector modulo \(2\)
when \(n\) is even and \(0\) when \(n\) is odd; \(h = \iota \circ H\), where \(H\) is the
\(n\)-th Hilbert symbol on \(E\), with values in \(\mu_n(F)\), and \(\iota\) is a character of
\(\mu_n(F)\) with values in \(k^\times\); and \(\varepsilon(e) = h(e, e)\). The module proves every
property needed for these data. The lattice declarations are in the namespace
`Langlands.Covering.Dual`, the others in `Langlands.Covering.BrylinskiDeligne`.

## Conventions

For a root datum `P` with cocharacter lattice \(Y\) (with `[Finite ι] [P.IsReduced]
[Module.Finite ℤ Y]` where needed), an integral quadratic form \(Q\) on \(Y\) invariant under the
coreflections (`hQ`) and \(n > 0\) (`hn`), the Library defines

- the congruence lattice \(Y_{Q,n}\) = `congruenceLattice Q.polarBilin n` =
  \(\{y \in Y : B_Q(y, Y) \subseteq n\mathbb{Z}\}\), with \(B_Q(x, y) = Q(x + y) - Q(x) - Q(y)\);
- the modified coroots \(n_\alpha \alpha^\vee\) (`modifiedCoroot`), with
  \(n_\alpha = n / \gcd(n, Q(\alpha^\vee))\) (`corootScale`), and their span
  \(Y^{sc}_{Q,n}\) = `scaledCorootSpan P Q n hn hQ`, the root span of the dual modified root datum;
- the quotient \(M = Y_{Q,n}/Y^{sc}_{Q,n}\) = `modifiedDualCentreLattice P Q n hn hQ` with the
  quotient map `modifiedDualCentreQuotient`. In the pinned setting, `dualCentre Q n k` is the
  diagonalizable group \(D(M)\) over a field \(k\), and `isSchemeTheoreticCenter_dualCentreHom`
  states that it is the scheme-theoretic centre of the dual group `dualGroup Q n k`.

For a split pinning `P` of a group `G` over a field and a Weyl-invariant quadratic form `Q`, a
bisector `D : Bisector Q.form` is an integral bilinear form with \(D(y, y) = Q(y)\), and
`D.IsFair P` (the Library's `Bisector.IsFair`) says that \(D(\alpha^\vee, y)\) and
\(D(y, \alpha^\vee)\) are even for every simple coroot \(\alpha^\vee\) with \(Q(\alpha^\vee)\)
even and every \(y \in Y\). For \(k \in \mathbb{Z}/m\), `k.val` is its representative in
\(\{0, \dots, m - 1\}\).

## The class of the quadratic form

- `Dual.congruenceQuadraticClass Q n : Y_{Q,n} →+ ZMod n` sends \(y\) to \(Q(y) \bmod n\)
  (`congruenceQuadraticClass_apply`). It is additive because
  \(Q(a + b) = Q(a) + Q(b) + B_Q(a, b)\) and \(n \mid B_Q(a, b)\) for \(a \in Y_{Q,n}\).
- `Dual.scaledCorootSpan_le_ker_congruenceQuadraticClass`: it vanishes on \(Y^{sc}_{Q,n}\),
  since \(Q(n_\alpha \alpha^\vee) = n_\alpha \cdot n_\alpha Q(\alpha^\vee)\) and
  \(n \mid n_\alpha Q(\alpha^\vee)\).
- `Dual.modifiedDualCentreQuadraticClass P Q n hn hQ : M →+ ZMod n` is the induced map \(q\),
  with \(q(\bar y) = Q(y) \bmod n\) (`modifiedDualCentreQuadraticClass_mk`, a simp lemma).

## The class of a bisector

- `Dual.congruenceBisectorClass Q n D` is the \(\mathbb{Z}\)-bilinear map
  \(Y_{Q,n} \times Y_{Q,n} \to \mathbb{Z}/2\), \((a, b) \mapsto D(a, b) \bmod 2\), for any
  bilinear form \(D\) on \(Y\) (`congruenceBisectorClass_apply`).
- `Dual.modifiedDualCentreBisectorClass P Q n hn hQ D hD : M →+ M →+ ZMod 2` is the induced
  biadditive map on \(M\), given a proof `hD` that \(D(\lambda, y)\) and \(D(y, \lambda)\) are
  even for all \(\lambda \in Y^{sc}_{Q,n}\), \(y \in Y\); its value on classes is
  \(D(a, b) \bmod 2\) (`modifiedDualCentreBisectorClass_mk`, a simp lemma).

In the pinned setting, `weissmanCentreLattice Q n` abbreviates \(M\) for the pinned root datum,
and:

- `even_bisector_of_mem_modifiedCorootLattice`: if \(n\) is even and \(D\) is fair, then
  \(D(\lambda, y)\) and \(D(y, \lambda)\) are even for every \(\lambda\) in the modified coroot
  lattice `modifiedCorootLattice Q n` (that is, \(Y^{sc}_{Q,n}\)) and every \(y \in Y\).
- `bisector_intCast_symm`: if \(n\) is even, \(D(a, b) \equiv D(b, a) \pmod 2\) for
  \(a, b \in Y_{Q,n}\).
- `weissmanBisectorClass Q n D hfair : M →+ M →+ ZMod 2` is the class \(c\) of \(D\) modulo
  \(2\) on \(M\) when \(n\) is even (`weissmanBisectorClass_mk`), and \(0\) when \(n\) is odd
  (`weissmanBisectorClass_of_not_even`); `weissmanBisectorClass_symm` states \(c(a, b) = c(b, a)\)
  for all \(n\).
- `weissmanQuadraticClass Q n` abbreviates \(q\) on \(M\).

## The Hilbert pairing

Let `F : PadicField p`, with the topology, valuative relation and local-field structure of
`F.canonicalTopologicalData`; let \(n \neq 0\) with a primitive \(n\)-th root of unity in \(F\)
(`hζ`), \(k\) a commutative ring and `ι : rootsOfUnity n F.Carrier →* kˣ`.

- `unitsHilbertPairing F n hζ ι : UnitsModPow F.Carrier n →* UnitsModPow F.Carrier n →* kˣ` is
  \(h = \iota \circ H\), where
  \(H\) = `KTheory.pairingOnUnitPowerQuotient n (KTheory.hilbertNormResiduePairing hζ)` is the
  \(n\)-th Hilbert symbol `KTheory.hilbertNormResidue hζ` (arithmetic normalization) induced on
  \(F^\times/F^{\times n}\), with values in \(\mu_n(F)\); on classes of units,
  \(h(a, b) = \iota((a, b)_n)\) (`unitsHilbertPairing_mk`). For \(k = \mathbb{C}\)
  it is the pairing `complexHilbertPairing` of `Langlands.Covering.BrylinskiDeligne.LocalLGroup`
  (`unitsHilbertPairing_eq_complexHilbertPairing`, by `rfl`).
- `unitsHilbertPairing_mul_swap`: \(h(e_1, e_2)\,h(e_2, e_1) = 1\);
  `unitsHilbertPairing_pow`: \(h(e_1, e_2)^n = 1\).
- `unitsHilbertSign F n hζ ι : UnitsModPow F.Carrier n →* kˣ` is the diagonal
  \(\varepsilon(e) = h(e, e)\) (`unitsHilbertSign_apply`), a homomorphism because \(h\) is skew;
  `unitsHilbertSign_sq`: \(\varepsilon(e)^2 = 1\); `unitsHilbertSign_eq_one_of_not_even`:
  \(\varepsilon = 1\) when \(n\) is odd.

## The twisting datum

For a split pinning `P` of `G` over `F.Carrier`, a Weyl-invariant quadratic form `Q`, \(n\),
`hζ`, `ι` as above and a fair bisector `D` (`hfair : D.IsFair P`),
`weissmanTwistDatum F Q n hζ ι D hfair : DoubleTwistDatum k (weissmanCentreLattice Q n)
(UnitsModPow F.Carrier n)` is `DoubleTwistDatum.ofForms` applied to \(h\), \(q\), \(\varepsilon\)
and \(c\). By `weissmanTwistDatum_σ` and `weissmanTwistDatum_τ`,
\[
\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m).\mathrm{val}}, \qquad
\tau_e(a, b) = h(e, e)^{c(a, b).\mathrm{val}}.
\]
For \(n\) odd, \(c = 0\) and \(\varepsilon = 1\), so \(\tau = 1\).

## Relation to the literature

The source is M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew.
Math. 696 (2014), 89–141, §3 (source ID `weissman-2014-split-metaplectic-groups`; page numbers
below are printed pages). Weissman writes \(\tilde Y = \{y \in Y : B(y, y') \in n\mathbb{Z}
\text{ for all } y' \in Y\}\) (p. 94), which is \(Y_{Q,n}\), and \(\Gamma_F = \mathrm{Gal}(\bar
F/F)\) (p. 103). His pairing is \(h(\gamma_1, \gamma_2) = \mathrm{Hilb}_n(\mathrm{rec}(\gamma_1),
\mathrm{rec}(\gamma_2)) \in \mu_n(F)\) on \(\Gamma_F \times \Gamma_F\) (p. 104); in this section
\(h\) without further comment denotes Weissman's pairing, which takes values in \(\mu_n(F)\) like
the module's \(H\) and unlike \(h = \iota \circ H\). Here
\(\mathrm{Hilb}_n = \mathrm{Hilb}^{\#\mu(F)/n}\) is a power of the full Hilbert symbol (p. 103)
and \(\mathrm{rec}\) is the reciprocity map normalized so that a geometric Frobenius maps to a
uniformizer; he identifies the \(2\)-torsion of \(\mu_n(F)\) with a subgroup of
\(\mathbb{Z}^\times = \{\pm 1\}\) in the unique way (p. 104), so its image is \(\{1\}\) for \(n\)
odd and \(\{\pm 1\}\) for \(n\) even. A fair bisector is a bilinear \(C : Y \times Y \to \mathbb{Z}/2\) with
\(C(y, y) \equiv Q(y)\) and \(C(\alpha_i^\vee, y) = C(y, \alpha_i^\vee) = 0\) whenever
\(Q(\alpha_i^\vee)\) is even (p. 103). He twists the Hopf algebra
\(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde{\mathbf{G}}^\vee)\) twice:

- the comultiplication, by a \((1,2)\)-cocycle \(\tau\) (§3.2, written \(\Delta_\tau\)). In
  Construction 3.7 (p. 107) the auxiliary function \(\sigma(y; \gamma_1, \gamma_2) =
  h(\gamma_1, \gamma_2)^{Q(y)}\), for \(y \in \tilde Y\) and \(\gamma_1, \gamma_2 \in \Gamma_F\),
  takes values in \(\{\pm 1\}\) through that identification and defines the linear map \(\tau\) by
  \(\tau(1^\diamond_y)(\gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\);
- the multiplication, by the symmetric \((2,1)\)-cocycle \(\chi\) of Construction 3.11 (§3.3,
  p. 108), \(\chi(1^\diamond_{y_1}, 1^\diamond_{y_2})(\gamma) = h(\gamma, \gamma)^{C(y_1, y_2)}\)
  for \(y_1, y_2 \in \tilde Y\) and \(\gamma \in \Gamma_F\), with \(C\) a fair bisector of \(Q\).

The coefficients \(\sigma_m\) and \(\tau_e\) of `DoubleTwistDatum` give the central
finite-quotient forms of Weissman's coalgebra twist \(\tau\) and algebra twist \(\chi\),
respectively: the module's \(\sigma\) has the formula of Weissman's auxiliary function \(\sigma\),
and the module's \(\tau\) has the formula of his \(\chi\).

The class of a fair bisector `D` modulo \(2\) is a fair bisector in Weissman's sense, since
\(D(y, y) = Q(y)\) and `Bisector.IsFair` asks for the same evenness. `weissmanTwistDatum` gives
Weissman's formulas with the following changes.

- The twists are indexed by the central weights \(M = Y_{Q,n}/Y^{sc}_{Q,n}\) instead of
  \(Y_{Q,n}\). This is possible because \(Q \bmod n\) vanishes on \(Y^{sc}_{Q,n}\)
  (`scaledCorootSpan_le_ker_congruenceQuadraticClass`) and, for \(n\) even, \(D \bmod 2\) vanishes
  on \(Y^{sc}_{Q,n} \times Y\) and \(Y \times Y^{sc}_{Q,n}\)
  (`even_bisector_of_mem_modifiedCorootLattice`); both are proved here.
- For \(n\) odd the module uses \(c = 0\) instead of the class of \(D\). This does not change
  \(\tau\), because \(\varepsilon = 1\) for \(n\) odd (`unitsHilbertSign_eq_one_of_not_even`).
- The Galois variables are replaced by elements of \(E = F^\times/F^{\times n}\).
  Mathematically (this is not formalized here), Weissman's \(h\) factors through
  \(\Gamma_F \to \Gamma_F^{ab} \to F^\times/F^{\times n}\), since \(\mathrm{Hilb}_n\) is trivial on
  \(n\)-th powers; the induced \(\mu_n(F)\)-valued pairing on \(E\) plays the role of the module's
  \(H\), with the normalization compared below.
- Weissman's twists take values in \(\{\pm 1\} \subset \mathbb{Z}\): he reads the field-side
  values as signs through the identification of the \(2\)-torsion of \(\mu_n(F)\) with a
  subgroup of \(\mathbb{Z}^\times\) (p. 104). Here the sign property belongs to the
  field-side pairing \(H\) on \(E\), with values in \(\mu_n(F)\), and the twists are formed with
  \(h = \iota \circ H\) for an arbitrary character \(\iota : \mu_n(F) \to k^\times\).
  Mathematically (this is not formalized here), \(H(e_1, e_2)^{Q(y)}\) and \(H(e, e)\) are killed
  by squaring in \(\mu_n(F)\), since \(2Q(y) = B_Q(y, y) \in n\mathbb{Z}\) for \(y \in Y_{Q,n}\),
  \(H^n = 1\), and \(H(e, e)^2 = 1\) because \(H\) is skew; so they lie in the \(2\)-torsion of
  \(\mu_n(F)\), which is \(\{\pm 1\}\) for \(n\) even and \(\{1\}\) for \(n\) odd. Since \(H^n = 1\), \(H(e_1, e_2)^{Q(y)} = H(e_1, e_2)^{q(\bar y).
  \mathrm{val}}\). Applying \(\iota\) gives the units \(h(e_1, e_2)^{q(\bar y).\mathrm{val}}\) and
  \(\varepsilon(e) = h(e, e)\) of \(k\); they square to \(1\) in \(k^\times\) but need not be
  \(\pm 1\) in \(k\) (for instance when \(k = \mathbb{Z} \times \mathbb{Z}\) and
  \(\iota(-1) = (-1, 1)\)). For \(n\) even and \(\iota(-1) = -1\), they are the images of
  Weissman's signs under \(\mathbb{Z} \to k\).
- The normalization comparison concerns the field-side values \(H(e_1, e_2)^{Q(y)}\) and
  \(H(e, e)\): since they square to \(1\), they do not change when \(H\) is replaced by its
  inverse. The usual conventions for the \(n\)-th Hilbert symbol differ by such an inversion
  (arithmetic or geometric reciprocity) or by interchanging the arguments, which is again an
  inversion because the symbol is skew. Weissman's \(\mathrm{Hilb}_n = \mathrm{Hilb}^{\#\mu(F)/n}\)
  is the \(n\)-th Hilbert symbol for one of these conventions, so the arithmetic normalization of
  the Library's symbol and the normalization of Weissman's \(h\) give the same values of
  \(H(e_1, e_2)^{Q(y)}\) and \(H(e, e)\), hence the same twists after applying \(\iota\).

The spectrum of the resulting double twist and its comparison with Weissman's L-group are not
part of this module.

## Proofs

- `congruenceQuadraticClass`: the additivity rewrites \(Q(a + b)\) through the polar form
  (`QuadraticMap.polarBilin_apply_apply`, `QuadraticMap.polar`, `ring`). It then removes the
  polar term with `ZMod.intCast_zmod_eq_zero_iff_dvd`, using the defining divisibility of
  \(Y_{Q,n}\).
- `scaledCorootSpan_le_ker_congruenceQuadraticClass`: `Submodule.span_le` reduces to the
  modified coroots (`dualModifiedRootDatum_root`, `coe_modifiedCoroot`). Then
  `QuadraticMap.map_smul` and `degree_dvd_mul_coroot_value_iff` (with \(k = n_\alpha\)) give the
  divisibility.
- The maps on \(M\) are `Submodule.liftQ` and Mathlib's `LinearMap.liftQ₂`. For the bisector
  class, the kernel conditions turn `hD` into the vanishing of the classes modulo \(2\). The
  `_mk` lemmas hold by `rfl`.
- `even_bisector_of_mem_modifiedCorootLattice` rewrites the lattice as the span of the simple
  modified coroots (`modifiedCorootLattice_eq_span_simple`) and uses `Submodule.span_induction`.
  For a simple coroot, \(D(n_\alpha \alpha^\vee, y) = n_\alpha D(\alpha^\vee, y)\). If
  \(n_\alpha\) is odd, then \(n = n_\alpha \gcd(n, Q(\alpha^\vee))\) (`Int.ediv_mul_cancel`)
  forces the gcd, hence \(Q(\alpha^\vee)\), to be even, and fairness applies. Zero, sums and
  integer multiples preserve evenness.
- `bisector_intCast_symm`: `Bisector.polarization_eq` gives \(D(a, b) + D(b, a) = B_Q(a, b)\),
  which is divisible by \(n\) and hence by \(2\). `ZMod.intCast_eq_intCast_iff_dvd_sub`
  concludes.
- `weissmanBisectorClass_symm` lifts \(a\) and \(b\) to \(Y_{Q,n}\)
  (`modifiedDualCentreQuotient_surjective`) and applies `bisector_intCast_symm` when \(n\) is
  even; for \(n\) odd both sides are \(0\).
- `unitsHilbertPairing_mul_swap` reduces to classes of units (`QuotientGroup.induction_on`) and
  applies `KTheory.hilbertNormResidue_mul_swap`. `unitsHilbertPairing_pow` uses that the
  pairing's values in `rootsOfUnity n F.Carrier` have \(n\)-th power \(1\) (`mem_rootsOfUnity`).
- `unitsHilbertSign` is multiplicative because \(h(ab, ab) = h(a, a)\,h(b, b)\,(h(a, b)\,h(b, a))\);
  `unitsHilbertSign_sq` is `unitsHilbertPairing_mul_swap` with \(e_1 = e_2\).
  `unitsHilbertSign_eq_one_of_not_even` writes \(n = 2m + 1\) and combines
  \(\varepsilon(e)^n = 1\) with \(\varepsilon(e)^2 = 1\).
- `weissmanTwistDatum` passes these facts to `DoubleTwistDatum.ofForms`; its symmetry hypothesis
  follows from `weissmanBisectorClass_symm`. `weissmanTwistDatum_σ` and `weissmanTwistDatum_τ`
  hold by `rfl`.
