# Proof: class functions separating central translates of the unipotent set

`Langlands.Stabilization.Geometric.centralClassSeparation` proves
[`CentralClassSeparationStatement`](CentralClassSeparation.md). Let \(K\)
be a topological field of characteristic zero, \(G=M_i\) a component of a
multiple group, \(Z\) its centre (`Centre`), \(T\) a common central torus
(`CentralTorus`), and \(z,y\in Z(K)\) with \(y\notin T(K)\,z\) in \(G(K)\).
The lemma comes from the separation of the distributions
\(f\mapsto f_G(z\alpha)\) for different central points \(z\) in James
Arthur, *A stable trace formula III. Proof of the main theorems*, Ann. of
Math. 158 (2003), §9, p. 130 (`arthur-stable-trace-formula-III`). The
Lean proof follows the route sketched in the statement's page, with one
change: the coefficient matrix \(B\) comes from a Fitting idempotent, not
from a power of \(D\) with nonzero trace.

## The representation

The torus \(T\) is central in \(G\), so its range
`SubgroupFunctor.range (T.embed i)` is normal. Conjugating a central point
fixes it (`commute_of_mem_center`). It is closed by `CentralTorus.closed`.
The component is smooth and affine, so `affineNormalSubgroupQuotient` gives
an affine group \(Q\) of finite type and an fppf quotient map
\(q\colon G\to Q\) whose kernel is the range of \(T\).
`affineLinearEmbeddingStatement` gives a representation
\(\rho\colon Q\to GL_N\) that is a closed immersion. The proof takes
\(\sigma=q\gg\rho\).

Since \(\rho\) is a closed immersion, it is a monomorphism, so
`MatrixRepresentation.rationalMatrix_injective` applies.
`MatrixRepresentation.rationalMatrix_restrict` writes \(\sigma(g)\) as
\(\rho(q(g))\). The fibre description
`RelativeRoot.IsFppfQuotient.fibers_iff` of the fppf quotient, applied to
rational points, then gives:
\[
  \sigma(g)=\sigma(h)\iff g^{-1}h=t \text{ for some } t\in T(K).
\]
Two consequences follow:

* \(\sigma(t)=1\) for every rational point \(t\) of \(T\). Compare
  \(t\) with \(1\), using \(t^{-1}\in T(K)\).
* \(\sigma(z)\ne\sigma(y)\), writing \(z,y\) for their images in \(G(K)\).
  Equality would give \(z^{-1}y=t\in T(K)\). Since \(y\) and \(z\)
  commute (`Centre.commute_onPoints`), this means \(y=t\,z\), which the
  hypothesis excludes.

## Central points act semisimply

`Centre.closed` and `Centre.represents` say that the embedding of
\(Z\) is `IsSchemeTheoreticCenter`. So `centerMultiplicativeType` shows that
\(Z\) is of multiplicative type. A closed subgroup of the affine scheme
\(G\) is affine. So `SemisimplePoints.isSemisimple_of_isMultiplicativeType`
applies to the restricted representation \(\tau=\sigma\circ(Z\to G)\) and
to the algebraic-closure point obtained from a rational point \(c\) of
\(Z\).

That matrix is the image of \(\tau(c)=\sigma(c)\) under
\(K\to\bar K\). This uses
`MatrixRepresentation.rationalMatrix_eq_affineMatrix` and
`MatrixRepresentation.affineMatrix_naturality`. Hence \(\sigma(c)\) is
`Lie.IsGeometricallySemisimpleMatrix` for every \(c\in Z(K)\).

Also \(\sigma(c)\) commutes with \(\sigma(x)\) for every
\(x\in G(K)\), by `Centre.commute_onPoints`.

## The coefficient matrix

Put \(D=\sigma(z)-\sigma(y)\).

**\(D\) is not nilpotent** (`not_isNilpotent_sub`). Over \(\bar K\) the
images of \(\sigma(z)\) and \(\sigma(y)\) are commuting semisimple
endomorphisms. Their difference is therefore semisimple
(`Module.End.IsSemisimple.sub_of_commute`; \(\bar K\) is perfect). If
\(D\) were nilpotent, so would be its image, which would then be zero
(`Module.End.eq_zero_of_isNilpotent_isSemisimple`). Since
\(K\to\bar K\) is injective, this would give \(D=0\), contradicting
\(\sigma(z)\ne\sigma(y)\).

**A polynomial multiple with nonzero trace**
(`exists_mem_adjoin_trace_mul_ne_zero`). The subalgebra \(K[D]\) is a
finite-dimensional commutative algebra, hence an Artinian ring. In such a
ring every element \(x\) has a multiple \(xy\) that is idempotent and
satisfies \(x^m(xy)=x^m\) for some \(m\) (`exists_idempotent_multiple`).
The proof uses `IsArtinian.exists_pow_succ_smul_dvd` to get
\(x^m=x^{m+1}w\) and takes \(y=w(xw)^m\).

Apply this to \(x=D\). The idempotent \(e=DB\), with \(B=y\in K[D]\), is
the projection onto the Fitting component on which \(D\) is invertible.
If \(\operatorname{tr}(BD)=\operatorname{tr}(e)\) vanished, then
\(e=0\): in characteristic zero an idempotent with trace zero is zero
(`LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero`, since the trace is
the rank). Then \(D^m=D^m e=0\), contradicting the previous step. So
\(\operatorname{tr}(BD)\ne0\).

As an element of \(K[D]\), \(B\) commutes with every \(\sigma(x)\),
because \(D\) does (`Algebra.commute_of_mem_adjoin_of_forall_mem_commute`).

## The five properties of \(\varphi(x)=\operatorname{tr}(B\,\sigma(x))\)

1. \(\varphi(z)-\varphi(y)=\operatorname{tr}(BD)\ne0\).
2. Class function. Write \(a=\sigma(h)\) and \(c=\sigma(h^{-1})\), so
   \(ca=1\). Cyclicity of the trace and \(Bc=cB\) give
   \(\operatorname{tr}(B\,a\,\sigma(x)\,c)
   =\operatorname{tr}(B\,ca\,\sigma(x))=\operatorname{tr}(B\sigma(x))\).
3. \(T\)-invariance: \(\sigma(tx)=\sigma(t)\sigma(x)=\sigma(x)\).
4. Constancy on central translates of the unipotent set. Let \(u\) be
   unipotent, so `Component.Unipotent` applied to \(\sigma\) makes
   \(\sigma(u)-1\) nilpotent. The matrix \(B\sigma(c)\) commutes with
   \(\sigma(u)-1\), so their product is nilpotent. Its trace is
   nilpotent (`Matrix.isNilpotent_trace_of_isNilpotent`), hence zero in
   \(K\). Expanding gives \(\varphi(cu)=\varphi(c)\).
5. Continuity. \(\varphi(x)=\sum_{a,b}B_{ab}\,\sigma(x)_{ba}\). Each entry
   is continuous for the point topology
   (`MatrixRepresentation.continuous_rationalMatrix_entry`).
   `Component.pointTopology` is this rational-point topology.

The proof does not use that \(T\) is an induced torus. Closedness and
centrality of its embedding suffice.
