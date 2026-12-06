# The central double twist of a Hopf algebra over a finite group

The module `Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist` defines, for a
commutative Hopf algebra \(H\) graded by a central character group \(M\) and a finite
group \(E\), the "double twist" of the Hopf algebra of functions \(E \to H\): the product
is twisted fibrewise by symmetric 2-cocycles \(\tau_e\) on \(M\), and the
comultiplication by 2-cocycles \(\sigma_m\) on \(E\). It defines the twisted product (with
the resulting commutative \(R\)-algebra), comultiplication, counit and antipode, states as
propositions that they satisfy the coalgebra, bialgebra and antipode axioms, builds the
Mathlib structures `Coalgebra`, `Bialgebra` and `HopfAlgebra` from proofs of these
propositions, and defines three Prop-valued statements asserting that the axioms hold
whenever the grading is central. It proves the basic formulas for the maps on single
fibres; the axioms and the three statements are stated, not proved, in this module. All
declarations are in the namespace `Langlands.RingTheory.GroupAlgebraComodule`.

The construction is the special case of Weissman's double twist in which both twists
depend only on the weights of a central grading of \(H\) and the functions on the Galois
group factor through a finite quotient \(E\) (see "Relation to the literature").

## Conventions

\(R\) is a commutative ring, \(M\) an additive commutative group, \(H\) a commutative
\(R\)-Hopf algebra (`[CommRing H] [HopfAlgebra R H]`) and \(r : H \to R[M]\) a bialgebra
homomorphism to the group algebra `AddMonoidAlgebra R M` (`H →ₐc[R] AddMonoidAlgebra R M`).
As in `Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`, the coaction
`coaction r` \(= (r \otimes \mathrm{id}) \circ \Delta_H\) makes \(H\) an \(M\)-graded
algebra; \(H_m\) is `weightSubmodule (coaction r).toLinearMap m` and \(x_m\) the component
of weight \(m\) of \(x \in H\). `IsCentral r` (defined there) says that the coactions
\((r \otimes \mathrm{id}) \circ \Delta_H\) and \((\mathrm{id} \otimes r) \circ \Delta_H\)
agree up to the swap of tensor factors; geometrically, the diagonalizable group
\(D(M) \to \operatorname{Spec} H\) is central. \(E\) is a group (`[Group E]`), finite with
decidable equality where the sums over \(E\) require it.

## Weight scaling

- `weightScale ζ c : V →ₗ[R] V`, for an \(R\)-linear map
  \(\zeta : V \to R[M] \otimes_R V\) and \(c : M \to R\), is
  \(x \mapsto \sum_m c(m)\, x_m\), where \(x_m\) are the coefficients `components ζ x`.
  `weightScale_apply` writes it as a `Finsupp.sum`; `weightScale_of_mem`: on
  \(x \in V_m\) it is multiplication by \(c(m)\).

## Twisting data

`DoubleTwistDatum R M E` (for an additive monoid \(M\) and a group \(E\)) consists of

- `σ : M → E → E → Rˣ`, written \(\sigma_m(e_1, e_2)\), the twist of the
  comultiplication; for each \(m\) a normalized 2-cocycle on \(E\): fields `σ_one_left`
  (\(\sigma_m(1, e) = 1\)), `σ_one_right` (\(\sigma_m(e, 1) = 1\)) and `σ_cocycle`
  \[
  \sigma_m(e_1, e_2)\,\sigma_m(e_1 e_2, e_3) = \sigma_m(e_2, e_3)\,\sigma_m(e_1, e_2 e_3);
  \]
- `τ : E → M → M → Rˣ`, written \(\tau_e(a, b)\), the twist of the multiplication; for each
  \(e\) the function \((a, b) \mapsto \tau_e(a, b)\), viewed in \(R\), is a symmetric
  normalized 2-cocycle on \(M\) (field `isSymmetricCocycle_τ`, with `IsSymmetricCocycle`
  from `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist`), and
  \(\tau_1(a, b) = 1\) (field `τ_one`);
- the compatibility (field `compat`): for all \(a, b \in M\) and \(e_1, e_2 \in E\),
  \[
  \sigma_{a+b}(e_1, e_2)\,\tau_{e_1 e_2}(a, b)
    = \sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\,\tau_{e_1}(a, b)\,\tau_{e_2}(a, b).
  \]

`DoubleTwistDatum.antipodeScalar D m e` (for an additive group \(M\)) is the unit
\(\kappa_m(e) = \bigl(\sigma_m(e^{-1}, e)\,\tau_e(-m, m)\bigr)^{-1}\).

## The double twist as an algebra

- `DoubleTwist r D` is the type of functions \(E \to H\), with the pointwise additive group
  and \(R\)-module structure and the product
  \[
  (F \star G)(e) = \sum_{a, b} \tau_e(a, b)\, F(e)_a\, G(e)_b ,
  \]
  that is, `twistMul (coaction r) τ_e (F e) (G e)` with `twistMul` from
  `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist`, and the unit the constant
  function \(1\). The instances `CommRing (DoubleTwist r D)` and
  `Algebra R (DoubleTwist r D)` hold without further hypotheses: the ring axioms on each
  fibre are those of the twisted product by the symmetric normalized cocycle \(\tau_e\).
  Mathematically, `DoubleTwist r D` is the product over \(e \in E\) of the algebras
  `CocycleTwist (coaction r) τ_e …` of that module; the module does not state this
  identification.
- `evalFibre r D e : DoubleTwist r D →ₗ[R] H` is evaluation \(F \mapsto F(e)\);
  `ofFibre r D e : H →ₗ[R] DoubleTwist r D` (for decidable equality on \(E\)) is
  \(\iota_e\), sending \(x\) to the function equal to \(x\) at \(e\) and \(0\) elsewhere.
- `DoubleTwist.ext`: two elements with the same evaluations are equal.
- `evalFibre_mul`: \((F \star G)(e) = \)`twistMul (coaction r) τ_e (F e) (G e)`;
  `evalFibre_one`: \(1(e) = 1\).
- `evalFibre_ofFibre`: \(\iota_e(x)(e') = \)`Pi.single e x e'`;
  `evalFibre_ofFibre_same`: \(\iota_e(x)(e) = x\); `evalFibre_ofFibre_of_ne`:
  \(\iota_e(x)(e') = 0\) for \(e \ne e'\).
- `sum_ofFibre_evalFibre` (\(E\) finite): \(\sum_e \iota_e(F(e)) = F\);
  `one_eq_sum_ofFibre`: \(1 = \sum_e \iota_e(1)\).
- `ofFibre_mul_ofFibre_same`: \(\iota_e(x) \star \iota_e(y) =
  \iota_e(\)`twistMul (coaction r) τ_e x y`\()\); `ofFibre_mul_ofFibre_of_ne`:
  \(\iota_e(x) \star \iota_{e'}(y) = 0\) for \(e \ne e'\).

## Comultiplication, counit and antipode

For finite \(E\):

- `doubleTwistComul r D` is the \(R\)-linear map
  \[
  \Delta(F) = \sum_{e_1, e_2 \in E} (\iota_{e_1} \otimes \iota_{e_2})\,
    \Delta_H\Bigl(\sum_m \sigma_m(e_1, e_2)\, F(e_1 e_2)_m\Bigr)
  \]
  to `DoubleTwist r D ⊗[R] DoubleTwist r D`.
- `doubleTwistCounit r D` is \(\varepsilon(F) = \varepsilon_H(F(1))\) (it needs neither
  finiteness nor decidable equality of \(E\)).
- `doubleTwistAntipode r D` is
  \[
  S(F)(e) = S_H\Bigl(\sum_m \kappa_m(e)\, F(e^{-1})_m\Bigr)
    = \sum_m \kappa_m(e)\, S_H\bigl(F(e^{-1})_m\bigr),
  \]
  defined as \(\sum_e \iota_e \circ S_H \circ\) `weightScale` \((\kappa_\cdot(e)) \circ\)
  `evalFibre r D e⁻¹`.
- `doubleTwistCounit_ofFibre`: \(\varepsilon(\iota_e x) = \varepsilon_H(x)\) if
  \(e = 1\) and \(0\) otherwise.
- `doubleTwistComul_ofFibre_of_mem`: for \(x \in H_m\),
  \[
  \Delta(\iota_e x) = \sum_{e_1 \in E} \sigma_m(e_1, e_1^{-1} e)\,
    (\iota_{e_1} \otimes \iota_{e_1^{-1} e})(\Delta_H x).
  \]

## The axioms and the Hopf algebra

- `IsDoubleTwistCoalgebra r D` is the conjunction of the three fields of Mathlib's
  `Coalgebra` for `doubleTwistComul` and `doubleTwistCounit`: `coassoc`
  (\(\mathrm{assoc} \circ (\Delta \otimes \mathrm{id}) \circ \Delta =
  (\mathrm{id} \otimes \Delta) \circ \Delta\)), `rTensor_counit_comp_comul` and
  `lTensor_counit_comp_comul` (the counit laws, stated with `TensorProduct.mk` as in
  `Coalgebra`).
- `IsDoubleTwistBialgebra r D`: `counit_one` (\(\varepsilon(1) = 1\)), `counit_mul`
  (\(\varepsilon(F \star G) = \varepsilon(F)\varepsilon(G)\)), `comul_one`
  (\(\Delta(1) = 1\)) and `comul_mul` (\(\Delta(F \star G) = \Delta(F)\Delta(G)\) in the
  tensor product algebra).
- `IsDoubleTwistAntipode r D`: `mul_antipode_rTensor_comul` and
  `mul_antipode_lTensor_comul`, the two antipode identities
  \(m \circ (S \otimes \mathrm{id}) \circ \Delta = \eta \circ \varepsilon =
  m \circ (\mathrm{id} \otimes S) \circ \Delta\), as in the fields of `HopfAlgebra`.
- `DoubleTwist.coalgebra h₁`, `DoubleTwist.bialgebra h₁ h₂` (through `Bialgebra.mk'`) and
  `DoubleTwist.hopfAlgebra h₁ h₂ h₃` are the Mathlib structures with these maps, built from
  proofs of the three propositions. They are definitions, not instances.
- `DoubleTwistCoalgebraStatement`, `DoubleTwistBialgebraStatement` and
  `DoubleTwistAntipodeStatement` assert, for all \(R, M, H\), finite \(E\) with decidable
  equality, \(r\) with `IsCentral r` and all twisting data \(D\), the propositions
  `IsDoubleTwistCoalgebra r D`, `IsDoubleTwistBialgebra r D` and
  `IsDoubleTwistAntipode r D` respectively. They are statements; the module does not
  prove them.

Sketch of why the axioms hold for central \(r\) (derived for this page, not quoted from a
source; the module contains no proof). Centrality gives \(\Delta_H(H_m) \subseteq H_m \otimes H_m\)
and \(S_H(H_m) \subseteq H_{-m}\), so it suffices to check the identities on
\(\iota_e x\) with \(x \in H_a\). Coassociativity is the cocycle identity of \(\sigma_a\),
the counit laws its normalization. The counit is multiplicative because \(\tau_1 = 1\);
\(\Delta(1) = 1\) because \(\sigma_0 = 1\), which follows from the compatibility with
\(a = b = 0\) and the normalization of \(\tau_e\). Multiplicativity of \(\Delta\) on
\(\iota_e x, \iota_e y\) with \(x \in H_a\), \(y \in H_b\) compares, in the summand
indexed by \(e_1 e_2 = e\), the scalar \(\tau_e(a, b)\,\sigma_{a+b}(e_1, e_2)\) with
\(\sigma_a(e_1, e_2)\,\sigma_b(e_1, e_2)\,\tau_{e_1}(a, b)\,\tau_{e_2}(a, b)\); this is the
compatibility. For the antipode, \(m(S \otimes \mathrm{id})\Delta(\iota_e x)\) vanishes
unless \(e = 1\), and then its value at \(f\) is
\(\sigma_a(f^{-1}, f)\,\kappa_a(f)\,\tau_f(-a, a)\,\varepsilon_H(x) \cdot 1\); the choice
of \(\kappa\) makes this \(\varepsilon_H(x) \cdot 1\). The other identity uses
\(\sigma_a(f, f^{-1}) = \sigma_a(f^{-1}, f)\) (the cocycle identity at
\((f, f^{-1}, f)\)) and the symmetry of \(\tau_f\).

## Relation to the literature

Source: M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew.
Math. 696 (2014), 89–141, §3.1–§3.4, pp. 103–112 (registered as
`weissman-2014-split-metaplectic-groups`; page numbers are the printed ones).

Weissman constructs the L-group of a split metaplectic group as the spectrum of a "double
twist" \(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi} \mathcal{O}(\tilde G^\vee)\) of the
commutative Hopf algebra \(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde G^\vee)\) over
\(\mathbb{Z}\), where \(\Gamma_F = \operatorname{Gal}(\bar F / F)\) is the absolute Galois
group of the local field \(F\) and \(\tilde G^\vee\) the dual group. Here
\(\mathcal{O}(\Gamma_F)\) is the direct limit of the rings of functions
\(\operatorname{Gal}(L/F) \to \mathbb{Z}\) over the finite Galois extensions \(L/F\), with
comultiplication \(\Delta f(\gamma_1, \gamma_2) = f(\gamma_1 \gamma_2)\) and
\(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\Gamma_F) = \mathcal{O}(\Gamma_F \times
\Gamma_F)\) (§3.1.2, pp. 103–104). Both of his twists take values in functions on
\(\Gamma_F\) or \(\Gamma_F \times \Gamma_F\):

- §3.2 (p. 105): a linear map \(\tau : \mathcal{O}(\tilde G^\vee) \to
  \mathcal{O}(\Gamma_F \times \Gamma_F)\) twists the comultiplication to
  \(\Delta_\tau(h \otimes b) = \sum (\Delta h \cdot \tau(b_3)) \otimes (b_1 \otimes
  b_2)\); Definition 3.2 (p. 105) calls \(\tau\) a \((1,2)\)-cocycle when (OT1)–(OT3)
  hold, and Proposition 3.4 (p. 105) says that \(\Delta_\tau\) is then coassociative with
  the same counit. Proposition 3.5 (p. 105) obtains toral \((1,2)\)-cocycles
  \(\tau(1^\circ_y)(\gamma_1, \gamma_2) = \sigma(y; \gamma_1, \gamma_2)\) from a scalar
  function \(\sigma\) on \(\tilde Y \times \Gamma_F \times \Gamma_F\) that is, among
  other conditions, multiplicative in \(y\) and, for each fixed \(y\), a normalized
  2-cocycle in \((\gamma_1, \gamma_2)\). Construction 3.7 (p. 107) takes the auxiliary
  function \(\sigma(y; \gamma_1, \gamma_2) = h(\gamma_1, \gamma_2)^{Q(y)}\); the resulting
  linear twist is his \((1,2)\)-cocycle \(\tau(1^\circ_y)(\gamma_1, \gamma_2) =
  h(\gamma_1, \gamma_2)^{Q(y)}\), and he writes \(\mathcal{O}(\Gamma_F) \otimes_\tau
  \mathcal{O}(\tilde G^\vee)\) for the coalgebra with comultiplication \(\Delta_\tau\).
- §3.3 (pp. 107–109): a linear map \(\chi : \mathcal{O}(\tilde G^\vee) \otimes
  \mathcal{O}(\tilde G^\vee) \to \mathcal{O}(\Gamma_F)\) twists the product to
  \((f \otimes a) \cdot_\chi (h \otimes b) = \sum f h\, \chi(a_1, b_1) \otimes a_2 b_2\)
  (p. 107); Definition 3.9 (p. 108) defines \((2,1)\)-cocycles (TO1)–(TO3) and symmetry,
  Proposition 3.10 (p. 108) says that \(\cdot_\chi\) is then associative with unit
  \(1 \otimes 1\), and commutative for symmetric \(\chi\), and Construction 3.11 (p. 108)
  is his symmetric cocycle
  \(\chi(1^\circ_{y_1}, 1^\circ_{y_2})(\gamma) = h(\gamma, \gamma)^{C(y_1, y_2)}\).
- §3.4 (pp. 109–112): \(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi} \mathcal{O}(\tilde
  G^\vee)\) denotes the result of applying \(\tau\) to the coalgebra and \(\chi\) to the
  algebra structure (p. 109); Definition 3.12 (p. 109) calls the pair \((\tau, \chi)\)
  compatible when (Com1) and (Com2) hold; Definition 3.13 (p. 109) defines
  convolution-invertibility of \(\chi\); Theorem 3.14 (p. 109, proof pp. 110–111) shows
  that a compatible pair gives a bialgebra, and a Hopf algebra when \(\chi\) is
  convolution-invertible, the antipode coming from a construction of Schauenburg that uses
  the convolution-inverse of \(\chi\) (p. 111); Construction 3.15 (pp. 111–112) shows
  that the pair \((\tau, \chi)\) of Constructions 3.7 and 3.11 is compatible; Theorem
  3.16 (p. 112) states that the double twist \(\mathcal{O}(\Gamma_F) \otimes_{\tau,\chi}
  \mathcal{O}(\tilde G^\vee)\) is a commutative Hopf algebra over \(\mathbb{Z}\).

The letters of this module differ from the paper's. The weight coefficients \(\sigma_m\)
and \(\tau_e\) of this module give the central finite-quotient forms of Weissman's
coalgebra twist \(\tau\) and algebra twist \(\chi\), respectively. In the role it plays,
\(\sigma_m(e_1, e_2)\) is closest to Weissman's auxiliary scalar function
\(\sigma(y; \gamma_1, \gamma_2)\) of Proposition 3.5: for each fixed index (a weight
\(m \in M\) here, an element \(y \in \tilde Y\) there) it is a normalized 2-cocycle in the
group variables. The module treats the special case of Weissman's
\(\tau\) and \(\chi\) that

- depend only on central weights: for \(x \in H_m\), \(\tau(x) = \varepsilon_H(x)\,
  \sigma_m\), and for \(x \in H_a\), \(y \in H_b\), \(\chi(x \otimes y) =
  \varepsilon_H(x)\,\varepsilon_H(y)\, \tau_\bullet(a, b)\), where
  \(\tau_\bullet(a, b)\) is the function \(e \mapsto \tau_e(a, b)\) and the grading by
  \(M\) comes from a central \(r : H \to R[M]\);
- factor through a finite quotient \(E\) of \(\Gamma_F\): \(\sigma_m\) is a function on
  \(E \times E\) and \(\tau_\bullet(a, b)\) a function on \(E\), and
  \(\mathcal{O}(E) \otimes H\) is identified with the functions \(E \to H\) by
  \(f \otimes x \mapsto (e \mapsto f(e)\, x)\);
- are taken over an arbitrary commutative base ring \(R\), for an arbitrary commutative
  Hopf algebra \(H\) with a central \(r\), the twists taking values in \(R^\times\).

In this case, because \(\Delta_H(H_m) \subseteq H_m \otimes H_m\) for central \(r\),
(Com1) holds automatically (both sides are \(\tau_\bullet(a, b) \otimes x y\) for
\(x \in H_a\), \(y \in H_b\)), and (Com2) for \(x \in H_a\), \(y \in H_b\), evaluated at
\((e_1, e_2)\), is \(\varepsilon_H(x)\,\varepsilon_H(y)\) times the identity of the field
`compat`; so `compat` gives (Com2). Weissman's twisted comultiplication \(\Delta_\tau\) of
\(F = (e \mapsto f(e)\, x)\) with \(x \in H_m\) becomes
\((e_1, e_2) \mapsto \sigma_m(e_1, e_2)\, f(e_1 e_2)\, \Delta_H(x)\), which is
`doubleTwistComul`; his twisted product \(\cdot_\chi\) becomes the fibrewise product
\(\tau_e(a, b)\, F(e)\, G(e)\) on weights, which is `twistMul` with \(\tau_e\); his counit
\(\varepsilon \otimes \varepsilon_H\) becomes \(F \mapsto \varepsilon_H(F(1))\). These
formulas for maps on \(E \to H\), the fields of `DoubleTwistDatum` as the form the
cocycle and compatibility conditions take in this case, and the explicit antipode with
the scalar \(\kappa_m(e)\) are derived for this module under this specialization; they
are not quoted from the paper, which gives the antipode only through the
convolution-inverse of \(\chi\) and Schauenburg's construction.

The page makes no claim about Weissman's own cocycles of Constructions 3.7, 3.11 and
3.15 (pp. 107–112), which are toral, that is, defined on the basis of
\(\mathcal{O}(\tilde G^\vee)\) through the maximal torus: it does not claim that they
depend only on central weights. The module contains no instance of the construction for
a particular group \(E\).

## Proofs

- `weightScale_apply` unfolds `weightScale` by `simp`; `weightScale_of_mem` uses
  `components_of_mem` and `Finsupp.sum_single_index`.
- The ring axioms of `DoubleTwist r D` hold pointwise by `funext`: associativity, the
  unit laws and commutativity are `twistMul_assoc`, `one_twistMul`, `twistMul_one` and
  `twistMul_comm` of the cocycle-twist module applied in each fibre with the cocycle
  \(\tau_e\); distributivity and the zero laws are the bilinearity of `twistMul`. The
  algebra structure is `Algebra.ofModule` with `LinearMap.map_smul₂` and `map_smul`.
- `evalFibre_mul`, `evalFibre_one` and `evalFibre_ofFibre` hold by definition;
  `DoubleTwist.ext` is `funext`.
- The other fibre lemmas evaluate both sides with `DoubleTwist.ext` and simplify
  `Pi.single` (`Pi.single_eq_same`, `Pi.single_apply`), using `map_sum` for the sums and the
  bilinearity of `twistMul` for the products with a zero factor.
- `doubleTwistCounit_ofFibre` splits on \(e = 1\) and uses `evalFibre_ofFibre_same` or
  `evalFibre_ofFibre_of_ne`.
- `doubleTwistComul_ofFibre_of_mem` keeps, for each \(e_1\), only the summand
  \(e_2 = e_1^{-1} e\) (`Finset.sum_eq_single`; the others vanish by
  `evalFibre_ofFibre_of_ne`) and applies `weightScale_of_mem` and linearity.

The normalization lemmas `DoubleTwistDatum.τ_zero_zero` and `DoubleTwistDatum.σ_zero` give the unit value of the twists at zero. The first uses the normalized cocycle law. The second uses compatibility at zero in both weights.
