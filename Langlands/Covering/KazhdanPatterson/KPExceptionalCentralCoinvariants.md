# Central torus elements modulo the Borel coinvariant relations

The module `KPExceptionalCentralCoinvariants` proves a local statement about genuine smooth
representations of the \(n\)-fold cover \(\widetilde{\mathrm{GL}}_r(F)\) of Kazhdan and
Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984, §I.1–I.2), over a nonarchimedean
local field \(F\) with \(n \ne 0\) in \(F\).

## Statement

Let \(V\) be a genuine smooth representation (`KPGenuineSmoothRep`) and let \(P\) be an
inducing datum of a genuine principal series (`KPPrincipalSeriesCharacter`), with central
character \(\omega\) on the centre \(Z(\widetilde T)\) of the covered diagonal torus
\(\widetilde T\) (`leviPreimage (BlockShape.singletons r) σ`). Suppose the normalized Borel
Jacquet module of \(V\) (`kpNormalizedJacquet` for the singleton block shape) is isomorphic to
the torus representation of \(P\). Then `sub_mem_relations_kpBorelRadical_of_jacquetIso`
states that for every \(z \in Z(\widetilde T)\) and every \(x \in V\),
\[
\pi(z)\,x - \omega(z)\,\delta_B^{1/2}(z)\,x \in V(N),
\]
where \(N\) is the lifted unipotent radical of the Borel subgroup (`kpBorelRadical`),
\(V(N)\) is the span of the vectors \(\pi(u)y - y\) with \(u \in N\) (`Jacquet.relations`),
and \(\delta_B^{1/2}\) is the half modulus `kpBorelHalfModulus`.

In words: the centre of the covered torus acts on \(V\), modulo the coinvariant relations of
\(N\), by the character \(\omega\,\delta_B^{1/2}\). This is the unnormalized form of the fact
that it acts on the normalized Jacquet module \(V_N \otimes \delta_B^{-1/2}\) by \(\omega\).
For the exceptional representations, whose Jacquet module Kazhdan and Patterson determine in
Theorem I.2.9, it gives the transformation of Whittaker coefficients under the centre of the
torus that enters the equivariance in Theorem II.3.1 b) (pp. 130–131).

## Proof

By `torusRepresentation_apply_center`, the centre acts on the torus representation of \(P\)
by \(\omega\). The isomorphism of the hypothesis, mapped into smooth representations, carries
this to the normalized Jacquet module (`apply_eq_smul_of_iso`). The equivalence
`kpNormalizedJacquetCoinvariantEquiv` identifies the normalized Jacquet module with the
\(N\)-coinvariants of \(V\) under the action twisted by the inverse half modulus, so
(`apply_eq_smul_of_equiv`) for the class \([x]\) of \(x\),
\[
\delta_B^{-1/2}(z)\,[\pi(z)x] = \omega(z)\,[x].
\]
Multiplying by \(\delta_B^{1/2}(z)\) (`inverseHalfModulus_eq_inv`) gives
\([\pi(z)x] = \omega(z)\delta_B^{1/2}(z)[x]\), and a vector lies in \(V(N)\) exactly when its
class is zero (`Jacquet.mk_eq_zero`).

## Whittaker coefficients of equivariant images

Let \(E\) be a cover of \(\mathrm{GL}_r(\mathbb A_K)\) with the data of
`KPCoinvariantWhittakerVanishing`, and \(W\varphi\) the Whittaker coefficient
`borelWhittakerCoefficient U ψ φ`. Let \(T\) be a linear map from \(V\) to continuous functions on
\(E\) left invariant under the lift \(s\) of the rational points, with
\(T(\pi(g)x) = R(j(g))T(x)\) for a homomorphism \(j\) from the local cover to \(E\) and right
translation \(R\). Then `exists_finset_borelWhittakerCoefficient_mul_center` states: for every
\(z\) in the centre of the covered torus and every \(x \in V\), there is a finite subset \(A\) of
`kpBorelRadical` such that
\[
W(Tx)(g\,j(z)) = \omega(z)\,\delta_B^{1/2}(z)\,W(Tx)(g)
\]
at every point \(g\) at which \(W(R(j(a))\varphi)(g) = W\varphi(g)\) for all \(a \in A\) and all
continuous \(\varphi\) left invariant under \(s\).

The proof applies `exists_finset_borelWhittakerCoefficient_eq_zero` to the relation
\(\pi(z)x - \omega(z)\delta_B^{1/2}(z)x\) of the first part, expands \(T\) of it with the
equivariance of \(T\) and the linearity of \(W\), and rewrites \(W(R(j(z))Tx)(g)\) as
\(W(Tx)(g\,j(z))\) (`borelWhittakerCoefficient_mul_right`).

In the application to Theorem II.3.1 b), \(T\) is one of the maps from the exceptional
representation into the span of the residues \(\theta f\), and the condition at \(g\) holds when
\(g\) conjugates the finitely many unipotent elements \(j(a)\) into the kernel of \(\psi\).
