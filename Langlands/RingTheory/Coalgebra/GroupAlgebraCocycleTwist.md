# Twisting a comodule algebra over a group algebra by a 2-cocycle

The module `Langlands.RingTheory.Coalgebra.GroupAlgebraCocycleTwist` twists the product of
an algebra \(A\) graded by a comodule structure over the group algebra \(R[M]\) by a
function \(\sigma : M \times M \to R\): the new product of homogeneous elements \(x\) of
weight \(m\) and \(y\) of weight \(m'\) is \(\sigma(m, m')\,xy\). It proves that the new
product is associative and unital when \(\sigma\) is a normalized 2-cocycle, and
commutative when moreover \(\sigma\) is symmetric and \(A\) is commutative, and it builds
the resulting commutative \(R\)-algebra. All declarations are in the namespace
`Langlands.RingTheory.GroupAlgebraComodule` and use the weight decomposition of the
module `Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`, which this module imports.

## Conventions

\(R\) is a commutative ring and \(M\) an additive monoid (`[AddMonoid M]`), except for
`induction_on_weights` and `cocycleMul`, which need no structure on \(M\). \(R[M]\) is
Mathlib's `AddMonoidAlgebra R M` with basis \(e^m\). \(A\) is an \(R\)-algebra and
\(\zeta : A \to R[M] \otimes_R A\) an \(R\)-algebra homomorphism; the comodule hypothesis
`IsComodule ζ.toLinearMap` (coassociativity and the counit law) is assumed where it is
needed and named \(h\zeta\). For \(x \in A\), \(x_m\) denotes its component of weight
\(m\), the value at \(m\) of `components ζ.toLinearMap x`, and \(A_m\) is
`weightSubmodule ζ.toLinearMap m`, the elements \(x\) with \(\zeta(x) = e^m \otimes x\).
For a comodule, \(x = \sum_m x_m\) with \(x_m \in A_m\), \(1 \in A_0\) and
\(A_m A_{m'} \subseteq A_{m+m'}\).

## Induction on weights

- `induction_on_weights`: for a comodule \(V\) over \(R[M]\) (any \(R\)-module,
  `[AddCommMonoid V] [Module R V]`, with a linear coaction satisfying `IsComodule`), a
  property of vectors that holds for \(0\),
  is closed under addition and holds for every vector of a single weight holds for all
  vectors.

## Cocycles

- `IsNormalizedCocycle σ`, for \(\sigma : M \to M \to R\): \(\sigma(0, m) =
  \sigma(m, 0) = 1\) for all \(m\) (fields `zero_left`, `zero_right`), and for all
  \(m_1, m_2, m_3\) (field `cocycle`)
  \[
  \sigma(m_1, m_2)\,\sigma(m_1 + m_2, m_3) = \sigma(m_2, m_3)\,\sigma(m_1, m_2 + m_3).
  \]
  The values are arbitrary elements of \(R\); they need not be units.
- `IsSymmetricCocycle σ` extends `IsNormalizedCocycle σ` by the field `symm`:
  \(\sigma(m, m') = \sigma(m', m)\).
- `IsNormalizedCocycle.of_bimultiplicative`: if \(\sigma(m_1 + m_2, m_3) =
  \sigma(m_1, m_3)\sigma(m_2, m_3)\), \(\sigma(m_1, m_2 + m_3) =
  \sigma(m_1, m_2)\sigma(m_1, m_3)\), \(\sigma(0, m) = 1\) and \(\sigma(m, 0) = 1\) for
  all arguments, then \(\sigma\) is a normalized 2-cocycle. A bicharacter
  \(M \times M \to R^\times\) composed with the inclusion \(R^\times \to R\) satisfies
  these hypotheses. (When the values are units the two normalization hypotheses follow
  from multiplicativity, since \(\sigma(0, m) = \sigma(0, m)^2\). For arbitrary values
  they do not: over \(R = \mathbb{Z} \times \mathbb{Z}\) the constant function with value
  \((1, 0)\) is multiplicative in each variable but not normalized. So the theorem keeps
  them as hypotheses.)
- `isSymmetricCocycle_one`: the constant function \(1\) is a symmetric normalized
  2-cocycle.

## The twisted product

- `cocycleMul A σ : (M →₀ A) →ₗ[R] (M →₀ A) →ₗ[R] A` is the \(R\)-bilinear map
  \((f, g) \mapsto \sum_{m, m'} \sigma(m, m')\, f(m)\, g(m')\) on finitely supported
  functions; `cocycleMul_apply` writes it as a double `Finsupp.sum`.
- `twistMul ζ σ : A →ₗ[R] A →ₗ[R] A` is the twisted product
  \[
  x \star y = \sum_{m, m'} \sigma(m, m')\, x_m\, y_{m'},
  \]
  that is, `cocycleMul A σ` applied to the component functions of \(x\) and \(y\)
  (`twistMul_apply`). It is defined for every \(\sigma\), and it is \(R\)-bilinear by
  construction.
- `twistMul_of_mem`: if \(x \in A_m\) and \(y \in A_{m'}\), then
  \(x \star y = \sigma(m, m')\, xy\); `twistMul_mem`: then \(x \star y \in A_{m+m'}\).
  These two lemmas need no comodule hypothesis.
- `twistMul_one_cocycle`: for a comodule and the constant function \(1\),
  \(x \star y = xy\).
- For a comodule and a normalized 2-cocycle \(\sigma\): `twistMul_assoc`
  (\((x \star y) \star z = x \star (y \star z)\)), `one_twistMul` (\(1 \star x = x\))
  and `twistMul_one` (\(x \star 1 = x\)).
- `twistMul_comm`: for a comodule, a commutative \(A\) and a symmetric \(\sigma\) (the
  hypothesis is the bare identity \(\sigma(m, m') = \sigma(m', m)\)),
  \(x \star y = y \star x\).

## The twisted algebra

Let \(A\) be commutative, \(h\zeta\) : `IsComodule ζ.toLinearMap` and
\(h\sigma\) : `IsSymmetricCocycle σ`.

- `CocycleTwist ζ σ hζ hσ` is a type synonym of \(A\). It carries the additive group and
  \(R\)-module structures of \(A\), the commutative ring structure with product
  `twistMul ζ σ` and the unit and zero of \(A\), and the \(R\)-algebra structure
  `Algebra.ofModule`, so that \(r \cdot (x \star y) = (r \cdot x) \star y =
  x \star (r \cdot y)\). The proofs \(h\zeta\) and \(h\sigma\) are arguments of the type,
  so that a family of cocycles \(\sigma_e\) indexed by a set \(E\) gives the product
  ring \(\prod_{e \in E}\) `CocycleTwist ζ (σ e) hζ (hσ e)`.
- `toCocycleTwist hζ hσ : A ≃ₗ[R] CocycleTwist ζ σ hζ hσ` is the identity map, as an
  \(R\)-linear equivalence. `toCocycleTwist_mul`: it carries `twistMul ζ σ x y` to the
  product of the images of \(x\) and \(y\); `toCocycleTwist_mul_of_mem`: for
  \(x \in A_m\) and \(y \in A_{m'}\) the product of the images is \(\sigma(m, m')\) times
  the image of \(xy\); `toCocycleTwist_one`: it maps \(1\) to \(1\);
  `algebraMap_cocycleTwist`: the algebra map of the twisted algebra is the algebra map of
  \(A\) followed by `toCocycleTwist`.

## Mathematical background

For an abelian group \(M\), an \(R[M]\)-comodule algebra is an \(R\)-algebra with an
action of the diagonalizable group \(D(M)\), equivalently an \(M\)-graded algebra (SGA 3,
Exposé I, 4.7.3 and Corollary 4.7.3.1, Gille–Polo reedition, pp. 30–31, registered as
`sga3-expose-i-demazure-gille-polo-2024`; see the module
`Langlands.RingTheory.Coalgebra.GroupAlgebraComodule`). Twisting the product of a graded
algebra by a 2-cocycle of the grading group is a standard construction; this module
proves its basic properties directly from the definitions.

M. H. Weissman (*Split metaplectic groups and their L-groups*, J. reine angew. Math. 696
(2014), 89–141, registered as `weissman-2014-split-metaplectic-groups`) twists the
algebra structure of the Hopf algebra
\(\mathcal{O}(\Gamma_F) \otimes \mathcal{O}(\tilde{\mathbf{G}}^\vee)\) over
\(\mathbb{Z}\) in §3.3, "The second twist" (pp. 107–109). For a \(\mathbb{Z}\)-linear map
\(\chi : \mathcal{O}(\tilde{\mathbf{G}}^\vee) \otimes \mathcal{O}(\tilde{\mathbf{G}}^\vee)
\to \mathcal{O}(\Gamma_F)\) he defines on p. 107 the product
\[
(f \otimes a^\diamond) \cdot_\chi (h \otimes b^\diamond) =
\sum_{a_1, a_2, b_1, b_2 \in \mathcal{B}} m^a_{a_1, a_2}\, m^b_{b_1, b_2}\,
\bigl(f \cdot h \cdot \chi(a_1^\diamond, b_1^\diamond)\bigr) \otimes a_2^\diamond b_2^\diamond,
\]
where \(\mathcal{B}\) indexes a basis \(a^\diamond\) of
\(\mathcal{O}(\tilde{\mathbf{G}}^\vee)\) and the \(m^a_{a_1, a_2}\) are the structure
constants of its comultiplication. In Definition 3.9 (p. 108) he calls \(\chi\) a
\((2,1)\)-cocycle when it satisfies the conditions (TO1)–(TO3), and symmetric when
\(\chi(a^\diamond, b^\diamond) = \chi(b^\diamond, a^\diamond)\). Proposition 3.10
(p. 108) states that for a \((2,1)\)-cocycle \(\chi\) the product \(\cdot_\chi\) is
associative and unital with unit element \(1 \otimes 1\), and commutative if \(\chi\) is
symmetric; its proof refers to Blattner, Cohen and Montgomery, *Crossed products and
inner actions of Hopf algebras*, Trans. Amer. Math. Soc. 298 (1986), Lemma 4.5 and
Example 4.10, which is not consulted here. (Weissman writes \(\tau\) for the
\((1,2)\)-cocycle of Construction 3.7, p. 107, which twists the coalgebra structure.)

Weissman's basis \(\mathcal{B}\) is Lusztig's canonical basis. Its toral part is
\(\mathcal{B}_{\tilde{\mathbf{T}}} = \{1_y : y \in \tilde Y\}\), and an element
\(b \in \mathcal{B} \cap 1_{y_1} \mathcal{U} 1_{y_2}\) has left weight
\(\overleftarrow{b} = y_1\) and right weight \(\overrightarrow{b} = y_2\) (p. 96). The
map \(\chi\) of Construction 3.11 (pp. 108–109) is toral: as in Definition 1.5 (p. 96),
and as the proofs of (TO1)–(TO3) use, \(\chi(a^\diamond, b^\diamond) = 0\) unless both
\(a\) and \(b\) lie in \(\mathcal{B}_{\tilde{\mathbf{T}}}\), and
\[
\chi(1^\diamond_{y_1}, 1^\diamond_{y_2})(\gamma) = h(\gamma, \gamma)^{C(y_1, y_2)}
\qquad (y_1, y_2 \in \tilde Y,\ \gamma \in \Gamma_F),
\]
where \(C : Y \times Y \to \mathbb{Z}/2\mathbb{Z}\) is a bilinear form (a fair bisector
of \(Q\)). Its proof (pp. 108–109) puts \(\eta(\gamma) = h(\gamma, \gamma) \in
\{\pm 1\}\) and reduces (TO1) to \(\eta^{C(y, 0)} = \eta^{C(0, y)} = 1\) and (TO3) to
\(\eta^{C(v, w)} \eta^{C(u, v + w)} = \eta^{C(u, v)} \eta^{C(u + v, w)}\). For each
\(\gamma\) these are the identities of `IsNormalizedCocycle` for the function
\(\sigma_\gamma(u, v) = \eta(\gamma)^{C(u, v)}\) on \(\tilde Y \times \tilde Y\). For
symmetry he observes (p. 109) that, \(n\) being the degree of the cover, either \(n\) is
odd and \(h(\gamma, \gamma)\) is identically \(1\), or \(n\) is even and
\(C(y_1, y_2) = C(y_2, y_1)\).

For a toral \(\chi\), only the terms with \(a_1 = 1_u\) and \(b_1 = 1_v\) contribute to
\(\cdot_\chi\). On p. 97, \(m^a_{1_u, a_2}\) is \(1\) if \(a_2 = a\) and
\(\overleftarrow{a} = u\), and \(0\) otherwise. The product therefore reduces to
\[
(f \otimes a^\diamond) \cdot_\chi (h \otimes b^\diamond) =
\bigl(f \cdot h \cdot \chi(1^\diamond_{\overleftarrow{a}},
1^\diamond_{\overleftarrow{b}})\bigr) \otimes a^\diamond b^\diamond .
\]
The product keeps the ordinary product \(a^\diamond b^\diamond\). Only the scalar factor
\(\chi(1^\diamond_{\overleftarrow{a}}, 1^\diamond_{\overleftarrow{b}})\) depends on the
two basis elements solely through their left weights. For \(f = h = 1\), evaluating the
coefficient at \(\gamma\) gives
\(\sigma_\gamma(\overleftarrow{a}, \overleftarrow{b})\, a^\diamond b^\diamond\). This is
the formula \(\sigma(u, v)\, x y\) of `twistMul_of_mem` for \(x\) of weight \(u\) and
\(y\) of weight \(v\), in the left-weight grading of
\(A = \mathcal{O}(\tilde{\mathbf{G}}^\vee)\), where \(a^\diamond\) has weight
\(\overleftarrow{a}\). The map corresponding to this grading is
\[
\zeta : A \to \mathbb{Z}[\tilde Y] \otimes A, \qquad a^\diamond \mapsto
e^{\overleftarrow{a}} \otimes a^\diamond .
\]
By the same constants, \(\zeta = (r \otimes \mathrm{id}) \circ \Delta\) for the toral
\(\mathbb{Z}\)-linear map \(r : A \to \mathbb{Z}[\tilde Y] =
\mathcal{O}(\tilde{\mathbf{T}}^\vee)\) with \(r(1^\diamond_y) = e^y\). The map \(\zeta\)
is a coaction, and the weight-\(u\) submodule is spanned by the \(a^\diamond\) with
\(\overleftarrow{a} = u\). The results of this module apply to \(\zeta\) when it is an
algebra homomorphism. This holds when \(r\) is the restriction of functions to the
maximal torus \(\tilde{\mathbf{T}}^\vee\) of \(\tilde{\mathbf{G}}^\vee\) (p. 96), but that
property of Lusztig's construction is not checked here.

The present module treats twists whose scalar factor \(\sigma(m, m')\) depends only on
the weights of homogeneous arguments and takes values in the coefficient ring \(R\)
itself, over an arbitrary commutative ring \(R\).
Weissman's \(\chi\) takes values in the ring \(\mathcal{O}(\Gamma_F)\) of locally
constant functions on the Galois group, not in the coefficient ring. Suppose that the
values \(\chi(1^\diamond_u, 1^\diamond_v)\) are functions on a finite quotient \(E\) of
\(\Gamma_F\). Then \(\mathcal{O}(E) = \mathbb{Z}^E\) is the ring of
\(\mathbb{Z}\)-valued functions on \(E\), and \(\mathcal{O}(E) \otimes A =
\prod_{e \in E} A\). Under this identification the product \(\cdot_\chi\) displayed
above is, in the factor \(e\), the product `twistMul ζ σ_e` with
\(\sigma_e(u, v) = \chi(1^\diamond_u, 1^\diamond_v)(e)\) and \(\zeta\) the left-weight
coaction above. So, when \(\zeta\) is an algebra homomorphism and each \(\sigma_e\) is a
symmetric normalized cocycle, the twisted algebra is the product over \(e \in E\) of the
algebras `CocycleTwist ζ σ_e hζ (hσ e)`. That identification is not part of this module.

The left and right weights of a basis element have the same image in
\(\tilde Y / \mathbb{Z}[\tilde\Delta^\vee]\), since
\(\overrightarrow{b} - \overleftarrow{b} \in \mathbb{Z}[\tilde\Delta^\vee]\) (p. 96).
Comparing the toral twist with a twist by such coarser weights, for instance weights of
the centre of the dual group, requires \(\sigma_\gamma(u, v)\) to depend only on the
classes of \(u\) and \(v\) in the coarser weight group. This comparison is not part of
this module, and neither is the twist of the coalgebra structure. All statements and
proofs of this module are derived from its definitions; none is quoted from a source.

## Proofs

- `induction_on_weights` rewrites the vector as \(\sum_m x_m\) by `sum_components` and
  applies `Finset.sum_induction`, using `components_apply_mem` for the summands.
- `IsNormalizedCocycle.of_bimultiplicative` rewrites both sides of the cocycle identity
  by bimultiplicativity and closes the goal with `ring`.
- `cocycleMul_apply` unfolds `Finsupp.lsum` and `LinearMap.pi` by `simp`;
  `twistMul_apply` is `LinearMap.compl₁₂_apply` followed by `cocycleMul_apply`.
- `twistMul_of_mem` uses `components_of_mem`: the component function of an element of
  weight \(m\) is `Finsupp.single m x`, so both sums have a single term.
  `twistMul_mem` combines it with `mul_mem_weightSubmodule`.
- `twistMul_one_cocycle`, `twistMul_assoc`, `one_twistMul`, `twistMul_one` and
  `twistMul_comm` reduce, by `induction_on_weights` in each argument and bilinearity of
  `twistMul`, to homogeneous arguments; there `twistMul_of_mem` (with `twistMul_mem` for
  the inner products and `one_mem_weightSubmodule` for the unit) turns each identity into
  an identity of scalars times products in \(A\), which is the cocycle identity, the
  normalization, the symmetry of \(\sigma\) or commutativity of \(A\).
- The ring axioms of `CocycleTwist` are `twistMul_assoc`, `one_twistMul`,
  `twistMul_one`, `twistMul_comm` and the bilinearity of `twistMul`
  (`LinearMap.map_add₂`, `LinearMap.map_zero₂`, `map_add`, `map_zero`); the algebra
  structure uses `LinearMap.map_smul₂` and `map_smul`. `toCocycleTwist_mul` and
  `toCocycleTwist_one` hold by definition, and `algebraMap_cocycleTwist` uses
  `Algebra.algebraMap_eq_smul_one` in both algebras.
