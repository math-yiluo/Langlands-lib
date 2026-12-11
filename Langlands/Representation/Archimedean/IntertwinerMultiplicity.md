# Multiplicities of finite-dimensional representations from irreducible ones

Let \(\pi\) be a representation of a group on a complex space \(E\), and \(K\) a subgroup.
This module shows that if \(\dim\operatorname{Hom}_K(\tau,\pi)\le C\dim\tau\) holds for every
continuous irreducible finite-dimensional representation \(\tau\) of \(K\), then it holds for
every continuous finite-dimensional representation of \(K\), with the same constant \(C\).
The proof is an induction on \(\dim\tau\) along invariant subspaces. It uses no invariant
inner product and no complete reducibility, and \(K\) need not be compact. Neither is any
sign condition on \(C\) needed: for \(\dim\tau=0\) both sides are \(0\).

The Library defines the multiplicity space as `intertwiners π K d τ`
(`Langlands.Representation.Archimedean.SmoothVectors`). It is the space of linear maps
\(T\colon\mathbb C^d\to E\) with \(T(\tau(k)x)=\pi(k)T(x)\), for a matrix representation
\(\tau\colon K\to M_d(\mathbb C)\). Irreducibility of \(\tau\) is
`Representation.IsIrreducible (KFiniteDual.matrixRep τ)`, Mathlib's notion: the lattice of
subrepresentations of \(\mathbb C^d\) has exactly two elements. The hypotheses and
conclusions below match `HasKTypeMultiplicityBound` (`GlobalCharacterStatement`) and
`IsAdmissible`.

## Linear algebra of intertwiner spaces

For a family of linear operators \(\pi(k)\) on \(E\) (indexed by a group \(K\)) and a
representation \(\rho\) of \(K\) on \(V\):

- `homSpace π ρ` is the subspace of linear maps \(T\colon V\to E\) with
  \(T(\rho(k)v)=\pi(k)T(v)\). `intertwiners_eq_homSpace`: `intertwiners π K d τ` is
  definitionally `homSpace` for `KFiniteDual.matrixRep τ`.
- `homSpaceEquiv`: a linear equivalence \(V\cong V'\) that intertwines \(\rho\) and \(\rho'\)
  identifies the two hom spaces.
- `homSpaceRestrict W`: restriction to a subrepresentation \(W\subseteq V\).
  `homSpaceKerToQuotient W` sends a map in its kernel, which vanishes on \(W\), to the induced
  map on \(V/W\) (`Subrepresentation.quotient`). This map is injective
  (`homSpaceKerToQuotient_injective`).
- `finiteDimensional_homSpace_and_finrank_le`, additivity along a subrepresentation. If the
  hom spaces of \(W\) and \(V/W\) are finite-dimensional, so is that of \(V\), and
  \[
    \dim\operatorname{Hom}(V)\le\dim\operatorname{Hom}(W)+\dim\operatorname{Hom}(V/W).
  \]
  This is rank–nullity for the restriction map.

## Continuity

`IsCoeffContinuous ρ` says that every coefficient \(k\mapsto\varphi(\rho(k)v)\) with
\(v\in V\) and \(\varphi\in V^*\) is continuous. A continuous matrix representation has this
property (`isCoeffContinuous_matrixRep`). It passes to subrepresentations
(`IsCoeffContinuous.toRepresentation`) and to quotients (`IsCoeffContinuous.quotient`).
`basisMatrixRep b ρ` is the matrix of \(\rho\) in a basis \(b\). It is continuous when
\(\rho\) has continuous coefficients (`continuous_basisMatrixRep`), and \(b\) intertwines
\(\rho\) with it (`equivFun_apply_basisMatrixRep`).

## Main results

- `homSpace_bound_of_finrank_eq`: a bound \(C n\) for all continuous \(n\times n\) matrix
  representations gives the same bound for every representation of dimension \(n\) with
  continuous coefficients. Proof: choose a basis and apply `homSpaceEquiv`.
- `homSpace_bound_of_irreducible`: if every continuous irreducible matrix representation
  \(\tau\) of degree \(d\) has a finite-dimensional hom space of dimension at most \(C d\),
  then so does every continuous matrix representation. The proof is strong induction on
  \(d\). If \(\tau\) is irreducible, this is the hypothesis. If \(d=0\), the hom space is
  zero. Otherwise there is a subrepresentation \(W\) with \(0<\dim W<d\). By induction,
  `homSpace_bound_of_finrank_eq` applies to \(W\) and to \(V/W\), both of which have
  continuous coefficients. Additivity then gives
  \(C\dim W+C\dim(V/W)=C d\).
- `intertwiners_bound_of_irreducible` restates the previous result for
  `intertwiners π K d τ`, where \(\pi\colon G\to\operatorname{End}(E)\) is a homomorphism
  into continuous operators and \(K\le G\) is a subgroup.

## Use

`Langlands.Representation.RealReductive.InductionFrobenius` restricts a \(K\)-type \(\tau\)
to \(K\cap M\). The restriction is in general reducible, and the module needs a multiplicity
bound for it from the bound for irreducible \(K\cap M\)-types. In Knapp,
*Representation Theory of Semisimple Groups* (1986), Remark (1) after Proposition 8.4,
printed p. 208, this step is the sum over the \(K\cap M\)-constituents of \(\tau\).
