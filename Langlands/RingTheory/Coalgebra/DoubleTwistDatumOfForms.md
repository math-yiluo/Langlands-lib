# Twisting data for the central double twist from pairings and forms

The module `Langlands.RingTheory.Coalgebra.DoubleTwistDatumOfForms` gives two constructors
of the twisting data `DoubleTwistDatum R M E` of the central double twist, which is defined in
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. The first takes twists that are
multiplicative in the "other" variable, so that the compatibility condition holds factor by
factor. The second takes a bimultiplicative pairing, a sign character and two forms. It is
modelled on the twists of Weissman's L-group of a split metaplectic group. All declarations
are in the namespace `Langlands.RingTheory.GroupAlgebraComodule`. The module imports
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` and `Mathlib.Data.ZMod.Basic`.

## Conventions

\(R\) is a commutative ring, \(M\) an additive monoid and \(E\) a group. Recall that
`DoubleTwistDatum R M E` consists of the following data:

- functions `σ : M → E → E → Rˣ`, written \(\sigma_m(e_1, e_2)\), and
  `τ : E → M → M → Rˣ`, written \(\tau_e(a, b)\);
- each \(\sigma_m\) is a normalized 2-cocycle on \(E\);
- each \(\tau_e\), viewed in \(R\), is a symmetric normalized 2-cocycle on \(M\)
  (`IsSymmetricCocycle`, from `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist`);
- \(\tau_1 = 1\) (field `τ_one`);
- for all \(a, b \in M\) and \(e_1, e_2 \in E\) (field `compat`):

\[
\sigma_{a+b}(e_1, e_2)\,\tau_{e_1 e_2}(a, b)
  = \sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\,\tau_{e_1}(a, b)\,\tau_{e_2}(a, b).
\]

For \(k \in \mathbb{Z}/n\), `k.val` is its representative in \(\{0, \dots, n-1\}\)
(`ZMod.val`).

## Twists multiplicative in the other variable

`DoubleTwistDatum.ofMultiplicative σ τ σ_one_left σ_one_right σ_cocycle
isSymmetricCocycle_τ σ_add τ_mul` is the twisting datum with the given `σ` and `τ`. Its
hypotheses are:

- `σ_one_left`, `σ_one_right`, `σ_cocycle`: each \(\sigma_m\) is a normalized 2-cocycle on
  \(E\). This means \(\sigma_m(1, e) = \sigma_m(e, 1) = 1\) and
  \(\sigma_m(e_1, e_2)\,\sigma_m(e_1 e_2, e_3) = \sigma_m(e_2, e_3)\,\sigma_m(e_1, e_2 e_3)\).
- `isSymmetricCocycle_τ`: each \(\tau_e\), viewed in \(R\), is a symmetric normalized
  2-cocycle on \(M\).
- `σ_add`: \(\sigma_{a+b}(e_1, e_2) = \sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\).
- `τ_mul`: \(\tau_{e_1 e_2}(a, b) = \tau_{e_1}(a, b)\,\tau_{e_2}(a, b)\).

The two remaining fields are derived. The identity \(\tau_1 = 1\) comes from `τ_mul` with
\(e_1 = e_2 = 1\), by cancellation in the group \(R^\times\). The field `compat` comes from
`σ_add` and `τ_mul`: they turn its left side into its right side, up to the order of the
factors in the commutative group \(R^\times\). The simp lemmas
`DoubleTwistDatum.ofMultiplicative_σ` and `DoubleTwistDatum.ofMultiplicative_τ` state that
the two functions of the datum are `σ` and `τ`.

## Twists from a pairing, a sign character and two forms

`pow_val_add_of_pow_eq_one` takes \(n \neq 0\) (`[NeZero n]`) and an element \(u\) of a
monoid with \(u^n = 1\). It states that
\(u^{(k+l).\mathrm{val}} = u^{k.\mathrm{val}}\,u^{l.\mathrm{val}}\) for
\(k, l \in \mathbb{Z}/n\). So \(k \mapsto u^{k.\mathrm{val}}\) turns addition in
\(\mathbb{Z}/n\) into multiplication.

For \(n \neq 0\), `DoubleTwistDatum.ofForms h h_mul_left h_mul_right h_pow q ε ε_sq c hc`
takes the following data:

- `h : E → E → Rˣ`, multiplicative in each variable, with \(h(e_1, e_2)^n = 1\) (`h_pow`).
  The two multiplicativity hypotheses are `h_mul_left`,
  \(h(e_1 e_2, e_3) = h(e_1, e_3)\,h(e_2, e_3)\), and `h_mul_right`,
  \(h(e_1, e_2 e_3) = h(e_1, e_2)\,h(e_1, e_3)\).
- An additive homomorphism `q : M →+ ZMod n`.
- A group homomorphism `ε : E →* Rˣ` with \(\varepsilon(e)^2 = 1\) (`ε_sq`).
- A biadditive map `c : M →+ M →+ ZMod 2`, written \(c(a, b)\), such that
  \(\varepsilon(e)^{c(a,b).\mathrm{val}} = \varepsilon(e)^{c(b,a).\mathrm{val}}\) for all
  \(e, a, b\) (`hc`). This holds when \(c\) is symmetric, and also when \(\varepsilon = 1\).

The result is the twisting datum built by `ofMultiplicative` from
\[
\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m).\mathrm{val}}, \qquad
\tau_e(a, b) = \varepsilon(e)^{c(a, b).\mathrm{val}}.
\]
The hypotheses of `ofMultiplicative` are obtained as follows:

- \(\sigma_m\) is a normalized 2-cocycle because \(h\) is bimultiplicative, which also
  gives \(h(1, e) = h(e, 1) = 1\).
- \(\sigma\) is additive in \(m\) because \(q\) is additive and \(h^n = 1\)
  (`pow_val_add_of_pow_eq_one`).
- \(\tau_e\) is a normalized 2-cocycle because \(c\) is biadditive and
  \(\varepsilon(e)^2 = 1\). It is symmetric by `hc`.
- \(\tau\) is multiplicative in \(e\) because \(\varepsilon\) is a homomorphism.

The simp lemmas `DoubleTwistDatum.ofForms_σ` and `DoubleTwistDatum.ofForms_τ` evaluate the
two functions by the displayed formulas.

## Relation to the literature

This section follows M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine
angew. Math. 696 (2014), 89–141, §3. Page numbers are those of the journal.

Weissman builds the L-group of a split metaplectic group over a local field \(F\) as the
spectrum (p. 112) of a double twist \(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi}
\mathcal{O}(\tilde G^\vee)\) (§3.4, p. 109), where \(\Gamma_F = \operatorname{Gal}(\bar F/F)\).
The letters in that notation are as follows:

- \(\tau\) is a \((1,2)\)-cocycle and twists the comultiplication.
- \(\chi\) is a \((2,1)\)-cocycle and twists the multiplication.

Both twists come from the function \(h : \Gamma_F \times \Gamma_F \to \mu_n(F)\),
\(h(\gamma_1, \gamma_2) = \mathrm{Hilb}_n(\mathrm{rec}(\gamma_1), \mathrm{rec}(\gamma_2))\).
Here \(\mathrm{Hilb}_n\) is the Hilbert symbol of order \(n\), a power of the full Hilbert
symbol (§3.1.1, p. 103), and \(\mathrm{rec}\) is the reciprocity map of local class field
theory (§3.1.2, p. 104).

The two constructions are:

- **Construction 3.7 (p. 107).** \(Q : Y \to \mathbb{Z}\) is the Weyl-invariant quadratic
  form of the cover. On the lattice
  \(\tilde Y = \{y \in Y : B(y, y') \in n\mathbb{Z} \text{ for all } y' \in Y\}\)
  (Construction 1.3, p. 94), the function
  \(\sigma(y; \gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\)
  defines the \((1,2)\)-cocycle \(\tau(1^\diamond_y)(\gamma_1, \gamma_2) = \sigma(y;
  \gamma_1, \gamma_2)\).
- **Construction 3.11 (p. 108).** \(C : Y \times Y \to \mathbb{Z}/2\mathbb{Z}\) is a fair
  bisector of \(Q\), which is a bilinear form. The \((2,1)\)-cocycle is
  \(\chi(1^\diamond_{y_1}, 1^\diamond_{y_2})(\gamma) = h(\gamma, \gamma)^{C(y_1, y_2)}\),
  and its proof writes \(\eta(\gamma) = h(\gamma, \gamma) \in \{\pm 1\}\).

In `DoubleTwistDatum`, the function `σ` plays the role of Weissman's function \(\sigma\),
and `τ` plays the role of his multiplication twist \(\chi\). Weissman's own letter
\(\tau\) is the comultiplication twist built from \(\sigma\).

`DoubleTwistDatum.ofForms` abstracts these formulas:

- \(h\) stands for the Hilbert symbol pairing on a finite quotient \(E\) of \(\Gamma_F\)
  through which it factors. For instance, \(E\) can be \(F^\times / F^{\times n}\), reached
  through reciprocity.
- \(q\) stands for \(Q\) reduced modulo \(n\). Since \(h^n = 1\), only \(Q(y)\) modulo
  \(n\) matters. This reduction is additive on \(\tilde Y\) because
  \(Q(y_1 + y_2) = Q(y_1) + Q(y_2) + B(y_1, y_2)\) with \(B(y_1, y_2) \in n\mathbb{Z}\).
- \(\varepsilon(e)\) stands for the sign \(h(e, e)\), which is Weissman's \(\eta\).
- \(c\) stands for the bisector \(C\).

The hypothesis `hc` abstracts Weissman's proof of symmetry (p. 109). Either \(n\) is odd and
\(h(\gamma, \gamma) = 1\), or \(n\) is even and \(C\) is symmetric on \(\tilde Y\). In
Weissman the values \(h(\gamma_1, \gamma_2)^{Q(y)}\) and \(h(\gamma, \gamma)\) lie in
\(\{\pm 1\} \subset \mathbb{Z}^\times\). `ofForms` instead takes \(h\) with values in
\(R^\times\). So taking for \(h\) the Hilbert symbol itself requires a ring \(R\) into
whose units \(\mu_n(F)\) maps.

The constructor `DoubleTwistDatum.ofMultiplicative` is an elementary consequence of the
definition of `DoubleTwistDatum`: it is not quoted from the paper. The observation behind
it is that the compatibility holds factor by factor when \(\sigma\) is additive in the weight
and \(\tau\) is multiplicative in \(e\). Weissman's verification of (Com2) for his twists
(Construction 3.15, pp. 111–112) is a computation of this shape. It uses
\(Q(u + v) \equiv Q(u) + Q(v) \bmod n\) on \(\tilde Y\), and
\(h(\gamma_1\gamma_2, \gamma_1\gamma_2) = h(\gamma_1, \gamma_1)\,h(\gamma_2, \gamma_2)\) by
skew-symmetry of the Hilbert symbol. The second identity is why \(\varepsilon\) is a
homomorphism in the abstract version.

Weissman's twists are toral maps on \(\mathcal{O}(\tilde G^\vee)\) (Definition 1.5, p. 96).
Such a map vanishes on the elements of Lusztig's canonical basis other than the
\(1^\diamond_y\), \(y \in \tilde Y\), so it is given by its values on the \(1^\diamond_y\).
Those values are functions on \(\Gamma_F \times \Gamma_F\) or on \(\Gamma_F\). The
following are not part of this module:

- the reduction of those twists to central weights \(M\) and to a finite group \(E\);
- the choice of \(h\), \(q\), \(\varepsilon\) and \(c\) for a Brylinski–Deligne cover.

## Proofs

- In `ofMultiplicative`, `τ_one` rewrites `τ_mul 1 1 a b` by `one_mul` and cancels with
  `mul_left_cancel`. `compat` rewrites by `σ_add` and `τ_mul` and closes by `ac_rfl`.
  `ofMultiplicative_σ` and `ofMultiplicative_τ` hold by `rfl`.
- `pow_val_add_of_pow_eq_one` rewrites by `ZMod.val_add`, then `pow_eq_pow_mod` (using
  \(u^n = 1\)) and `pow_add`.
- In `ofForms`, \(h(1, e) = 1\) and \(h(e, 1) = 1\) are obtained by cancellation from
  `h_mul_left 1 1 e` and `h_mul_right e 1 1`. This gives the normalization of
  \(\sigma_m\).
- The cocycle identity of \(\sigma_m\) follows from `h_mul_left`, `h_mul_right` and
  `mul_pow`, by commutativity in \(R^\times\).
- The normalization of \(\tau_e\) is `simp`, since \(c(0, b) = c(a, 0) = 0\).
- The cocycle identity of \(\tau_e\) rewrites \(c\) by `map_add` and
  `AddMonoidHom.add_apply`. It then splits the powers with `pow_val_add_of_pow_eq_one`
  (for \(\varepsilon(e)^2 = 1\)) and closes by `ring` in \(R\). Symmetry is `hc`.
- Additivity of \(\sigma\) in \(m\) is `map_add` with `pow_val_add_of_pow_eq_one` (for
  \(h(e_1, e_2)^n = 1\)). Multiplicativity of \(\tau\) in \(e\) is `map_mul` with
  `mul_pow`.
- `ofForms_σ` and `ofForms_τ` hold by `rfl`.
