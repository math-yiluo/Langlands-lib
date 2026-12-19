# An invariant quadratic form on the cocharacters of a twisted Levi model

This module proves `Langlands.Endoscopy.Weighted.TwistedCocharacterFormStatement`
(stated in `Langlands.Endoscopy.Weighted.CentralizerArrangementInputs`) as the
theorem `Langlands.Endoscopy.Weighted.twistedCocharacterFormStatement`, for all
universes `u` and `v`.

Source of the statement: Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §2.1, p. 120, which fixes a positive definite
quadratic form on \(\mathfrak a_0 = X_*(T)\otimes\mathbb R\) invariant under the
Weyl group and under \(\theta\). The Lean proof below does not follow a route
through a maximal torus and its Weyl group. It builds `Q` directly on all
cocharacters \(\mathbb G_m \to G\), from the weights of a faithful matrix
representation.

## The construction

Fix a field \(k\), a group scheme \(H\) over \(k\) and a matrix representation
`ρ : MatrixRepresentation H n`.

- `laurentAlgebra k` is \(k[T, T^{-1}]\) as a test algebra, and
  `universalAffinePoint k` is the universal point of \(\mathbb G_m\) with values
  in it (`Gm.universalPoint`, the unit \(T\)).
- `weightPolynomial ρ c` is the trace of the matrix
  `ρ.affineMatrix (laurentAlgebra k) (universalAffinePoint k ≫ c)`, that is, the
  trace of \(\rho(c(T)) \in GL_n(k[T, T^{-1}])\). When \(c\) acts diagonally
  with exponents \(e_1, \dots, e_n\), this is \(\sum_i T^{e_i}\)
  (`weightPolynomial_eq_of_diagonal`, using
  `GeneralLinear.CocharacterDiagonal.affinePointsEquiv_diagonalCocharacter`).
- `orbitWeight ρ θ N c` is \(\sum_{j<N}\) `weightPolynomial ρ (c ≫ (θ ^ j).asIso.hom)`
  for an automorphism \(\theta\) of \(H\).
- `sqWeight : LaurentPolynomial k →+ k` sends \(\sum_e a_e T^e\) to
  \(\sum_e e^2 a_e\) (`sqWeight_T`: \(T^e \mapsto e^2\)). `intPart x` is the real
  number \(z\) when \(x\) is the image of an integer \(z\), and \(0\) otherwise.
  In characteristic zero, `intPart_intCast` shows that `intPart (z : k) = z`.

For a twisted Levi model `T`, the proof takes a faithful representation
`ρ : MatrixRepresentation G (Fin N)` with `IsClosedSubgroup ρ` from
`affineLinearEmbeddingStatement`. Its finite-type hypothesis is
`TwistedCocharacterForm.locallyOfFiniteType`: \(G\) is isomorphic, by
`T.ambient.genericIso`, to the generic fibre of its integral model, which is
locally of finite type over \(F\). It then sets

`Q c = intPart (sqWeight (orbitWeight ρ T.pinning.θ (orderOf T.pinning.θ) c))`.

Mathematically, `Q c` is the sum, over \(j < \operatorname{ord}(\theta)\), of
the squares of the weights of \(\theta^j \circ c\) in \(\rho\), counted with
multiplicity. The Lean proof uses this description only for cocharacters of
split tori, through `weightPolynomial_eq_of_diagonal`.

## Invariance under `G(F)`

The trace of a matrix is invariant under conjugation by a unit in any
commutative ring (`Matrix.trace_units_conj`). So `weightPolynomial ρ` is unchanged when
\(c\) is followed by an inner automorphism `(H.innerIso g).hom`
(`weightPolynomial_innerIso`), and when `ρ` is replaced by `ρ.conjugate q`
(`weightPolynomial_conjugate`).

To handle the translates \(c \circ \operatorname{Int}(g) \circ \theta^j\), the
module proves `weightPolynomial_eq_of_conj`. Let \(K/k\) be a field extension,
and let `α β : H ⟶ H'` be morphisms that agree up to pointwise conjugation on the
points of \(H\) over the Laurent test scheme of \(K\). Then `α` and `β` give
every cocharacter the same weight polynomial. The proof extends scalars to
\(K[T, T^{-1}]\) with `LaurentGaloisDescent.extend`, which is injective
(`LaurentGaloisDescent.extend_injective`). It identifies the extended matrix with
the matrix of the base-changed point by `ρ.affineMatrix_naturality` and
`GaloisCocharacterDescent.laurentBaseIso`, and then uses trace invariance. With
\(K = k\) this gives `weightPolynomial_innerIso_comp`, and summing over \(j\)
gives `orbitWeight_innerIso`, the first property of `Q`.

## Invariance under `δ`

The pinning of the twisted Levi model (`PinnedTwistCorrection`) records two
facts: `pinned.groupIso` is the base change of \(\theta\) to the inertia-fixed
field `LocalGalois.Separable.inertiaFixedField F` (`lift`), and it is also the
base change of \(\delta\) followed by conjugation by a rational point of the
pinning torus (`correction`). `exists_conj_of_baseChange` turns this equality of
morphisms after base change into a pointwise conjugation. Every point
\(x\) of \(G\) over a scheme over the inertia-fixed field satisfies
\(\theta \circ x = y\,(\delta \circ x)\,y^{-1}\) for some point \(y\) of \(G\)
(`TwistedCocharacterForm.theta_conj_delta`). By `weightPolynomial_eq_of_conj`
with \(K\) the inertia-fixed field,
`weightPolynomial ρ (c ≫ δ ≫ ψ) = weightPolynomial ρ (c ≫ θ ≫ ψ)` for every
\(\psi\) (`weightPolynomial_delta_comp`). Since \(\theta^{N} = 1\) for
\(N = \operatorname{ord}(\theta)\), the orbit weight is invariant under
\(\theta\) (`orbitWeight_comp`, a reindexing of the sum). Together these give
`orbitWeight_delta`, the second property of `Q`.

## Positivity on split tori

`exists_bilinForm` proves the third property. Let `s : S.toGrp ⟶ H` be a split
torus whose underlying morphism of schemes is a monomorphism, and let \(L > 0\)
(here \(L = \operatorname{ord}(\theta)\), positive by
`T.pinning.finite.orderOf_pos`). For each \(j\),
`MatrixRepresentation.exists_hasTorusCharacterDiagonal` gives a rational point
\(q_j\) of \(GL_N\) and characters \(\chi_{j,1}, \dots, \chi_{j,N}\) of \(S\)
such that `ρ.conjugate (q j)` restricted to \(\theta^j \circ s\) is diagonal
with these characters. Hence, for a cocharacter \(\nu\) of \(S\),

\[ \texttt{orbitWeight}\;\rho\;\theta\;L\;(s \circ \nu) = \sum_{j<L} \sum_i T^{\langle \chi_{j,i}, \nu\rangle}. \]

The form is
\(\beta(x, y) = \sum_{j<L}\sum_i \operatorname{eval}(\chi_{j,i})(x)\,
\operatorname{eval}(\chi_{j,i})(y)\) on `V S` \(= \mathbb R \otimes X_*(S)\).
It is symmetric, and on \(1 \otimes \nu\) it takes the value
\(\sum_{j,i} \langle \chi_{j,i}, \nu\rangle^2\), which is `Q` of the
cocharacter (`sqWeight_T`, `intPart_intCast`; \(F\) has characteristic zero by
`T.charZero`).

For positive definiteness it suffices to look at the \(j = 0\) terms. The map
\(\nu \mapsto (\langle\chi_{0,i}, \nu\rangle)_i\) is injective on
\(X_*(S)\). This is because \(\rho^{q_0} \circ \theta^0 \circ s\) (with \(\rho^{q_0}\) =
`ρ.conjugate (q 0)`) is a monomorphism, since \(\rho\) is
a closed immersion (`IsClosedSubgroup ρ`) and the other factors are
isomorphisms. So cocharacters with the same diagonal image are equal
(`cancel_mono_left`). Tensoring with the flat \(\mathbb Z\)-module \(\mathbb R\)
(`Module.Flat.lTensor_preserves_injective_linearMap`,
`TensorProduct.piScalarRight`) keeps it injective on `V S`. So
\(\sum_i \operatorname{eval}(\chi_{0,i})(x)^2 > 0\) for \(x \neq 0\), and the
remaining terms are non-negative.

## Auxiliary results

- `cancel_mono_left`: a morphism of group schemes whose underlying morphism of
  schemes is a monomorphism can be cancelled on the right.
- `isIso_left`: an isomorphism of group schemes has an isomorphism as its
  underlying morphism of schemes.
