# Integral adjoint position of the Levi-torus cocharacters

Source: Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math.
Ann. 343 (2009), §4.3, p. 142 (the hyperspecial subgroups \(K\subset G(F)\)
and \(K_\eta\subset D(F)\) are in good position with respect to the Levi
subgroups), used there for the sign of the Iwasawa heights in Arthur's
lemma (Arthur, Invent. Math. 32 (1976), Lemma 3.6).

The predicate `Langlands.GroupScheme.Dynamic.AdjointIntegralPosition K ν`
(module `Langlands.GroupScheme.Dynamic.IwasawaDeterminantSignStatement`) asks
for Lie coordinates `cG : Lie.FiniteCoordinates G N` of \(G\) itself in which
every \(k\in K\) acts on \(\mathrm{Lie}\,G\) by a matrix with entries in
\(\mathcal O\), and every weight projector \(E_a\) of the cocharacter
\(\mathrm{Ad}\circ\nu\) of \(\mathrm{GL}_N\) has entries in \(\mathcal O\).
This module proves it for the hyperspecial subgroup of a reductive integral
model and the cocharacters of the split central tori of Levi models, on both
sides of the descent of §4.3. Everything happens over \(\mathcal O\); no
unramified extension is needed.

## Weight projectors on weight vectors (section `Field`)

Over any field \(k\), with coordinates `c : FiniteCoordinates G d` and a
cocharacter \(\nu\) of \(G\):

- `weightProjector_mulVec_of_mem`: if \(X\in\mathrm{Lie}\,G\) has weight
  \(n\) for \(\nu\) (`X ∈ weightSpace ν (Gm.powerHom _ n)`), then
  \(E_a\,c(X)=c(X)\) for \(a=n\) and \(E_a\,c(X)=0\) otherwise.

  Proof: evaluate the weight condition at the universal Laurent point
  \(T\in\mathbb G_m(k[T,T^{-1}])\). By `characterValue_laurent` (through
  `GeneralLinear.cocharacterLaurentUnit_zpow`) the character \(t\mapsto t^n\)
  takes the value \(T^n\) there, and by `affineMatrix_eq_weightMatrix` the
  matrix of \(\mathrm{Ad}\circ\nu\) at \(T\) is the weight matrix
  \(W=\sum_a E_a T^a\) (`GeneralLinear.weightMatrix`). Naturality of the
  coordinates turns the condition into \(W\,c(X)=T^n c(X)\) for a vector of
  constants, and comparing \(T^a\)-coefficients (`laurent_coeff_extract`,
  with the coefficient lemmas `laurent_coeff_sum`,
  `laurent_coeff_mul_algebraMap`, `laurent_coeff_T`) gives the claim, since
  \(E_a\) is the matrix of \(T^a\)-coefficients of \(W\).

`sum_ite_const` collapses a sum over exponents to the term of a given
exponent.

## Generic cocharacters of a reductive model (section `Model`)

`integral_of_preserves`: in coordinates in which the Lie lattice
`hyperspecialLattice M` is exactly the set of vectors with coordinates in
\(\mathcal O\), a matrix carrying the coordinate vector of every lattice
element to that of a lattice element has entries in \(\mathcal O\) (apply it
to the standard basis vectors).

`adjointIntegralPosition_genericCocharacter`: let \(M\) be an integral model of
\(G\) over \(\mathcal O[F]\) with reductive integral group, and
\(\chi:\mathbb G_{m,\mathcal O}\to M\) a cocharacter of the model. Then
`AdjointIntegralPosition M.integralPoints (M.genericCocharacter χ)` holds.

Proof: take the lattice-adapted coordinates of
`IntegralExponential.exists_coordinates`, in which the Lie lattice of \(M\) is
exactly the set of integral coordinate vectors, and use
`integral_of_preserves` twice.

- The adjoint action: an integral point \(g\) maps the Lie lattice into
  itself (`IntegralModel.adjoint_mem_lieLattice`), and its matrix in the
  coordinates is the one of `Lie.adjointRepresentation`
  (`adjointRepresentation_affineAction`).
- The weight projectors: an element \(x\) of the lattice is the image of some
  \(X\) in the Lie algebra of the integral group. Over \(\mathcal O\) this
  \(X\) decomposes into its weight components for \(\chi\)
  (`DynamicRingLie.weightCoeffs`, summing to \(X\) by
  `DynamicRingLie.weightCoeffs_sum`). Each component has weight \(m\) for
  \(\chi\) (`LeviLatticeActual.weightCoeffs_mem'`), so its image in
  \(\mathrm{Lie}\,G\) has weight \(m\) for the generic cocharacter
  (`LeviLatticeActual.lieMap_mem_weightSpace`). By
  `weightProjector_mulVec_of_mem` and `sum_ite_const`, \(E_a x\) is the image
  of the weight-\(a\) component, again a lattice element.

## Lifting central cocharacters (section `Lift`)

`exists_genericCocharacter_eq`: let \(N\) be an integral model of a connected
reductive group \(H\) with connected reductive special fibre, and
\(\varphi\) a morphism of models from \(N\) to a model \(M\) of \(G\) over
\(f:H\to G\). For a split torus \(A\), a central homomorphism
\(\kappa:A\to H\) and a cocharacter \(\nu\) of \(A\), there is a cocharacter
\(\chi\) of the model \(M\) with generic cocharacter
\(f\circ\kappa\circ\nu\).

Proof: \(N\) has a maximal split \(\mathcal O\)-torus \(S\) whose generic fibre
is a maximal split torus of \(H\)
(`IntegralModel.exists_maximalSplitTorus_of_reductive_localField`). The map
\(\kappa\) factors through a split subtorus \(D\) of \(H\)
(`IsSplitTorus.exists_factor_isSplitSubtorus'`), which is central, so it
factors through the generic fibre of \(S\)
(`IsCentralSplitTorus.exists_factor_of_isMaximalSplitTorus`). Since \(S\) is
split, its cocharacters over \(\mathcal O\) and over \(F\) agree
(`IsSplitTorus.cocharacterLattice_baseChange_bijective`); compose the lifted
cocharacter of \(S\) with \(S\to N\to M\).

## The two sides of the descent

`LeviTorus.isCentral_fM_of_torusCentralizer`: for a Levi torus \(A\) of
\(m:M\to G\), the map \(f_M:A\to M\) is central, since \(M\) is the centralizer
of \(A\) in \(G\) (`LeviTorus.centralizer`) embedded by a monomorphism.

`TwistedLeviModel.adjointIntegralPosition`: for a twisted Levi model \(T\)
of \(m:M\to G\), a Levi torus \(V\) of \(m\) and a cocharacter \(\nu\) of
its torus,
`AdjointIntegralPosition T.ambient.integralPoints (groupHom ν ≫ V.fM ≫ m)`.
The lift through the Levi model `T.levi` and the morphism of models
`T.inclusion` gives a cocharacter of `T.ambient`, and
`adjointIntegralPosition_genericCocharacter` applies.
`TwistedLeviModel.adjointIntegralPosition_realization` states the same for
\(\nu\) followed by `V.f` and the realization \(i:A_0\to G\), by
`LeviTorus.inLevi`.

`CentralizerLevi.adjointIntegralPosition`: for a Levi \(L\) of the connected
centralizer \(D\) containing the maximal torus \(T^*\) of the centralizer
model \(C\), a Levi torus \(V\) of \(L\to D\) and a cocharacter \(\nu\) of its
torus,
`AdjointIntegralPosition C.model.integralPoints (groupHom ν ≫ V.fM ≫ L.l ≫ L.p)`.
The image of \(A\) lies in the centralizer of \(T^*\)
(`CentralizerLevi.range_le_torusCentralizer`), which is \(T^*\) itself
(`maximalTorusCentralizer`), so \(A\to D\) factors through \(T^*\) by a map
that is central because \(T^*\) is commutative
(`isCentral_to_commGroupScheme`). The lift through the torus model
`C.torusModel` and `C.torusIntegral` then gives a cocharacter of `C.model`.
`CentralizerLevi.adjointIntegralPosition_realization` is the version read
through the realization \(i_0:A_0\to D\).
