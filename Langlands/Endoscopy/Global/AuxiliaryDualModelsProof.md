# Extending a matrix dual model to inner forms and completions

`Langlands.Endoscopy.Global.auxiliaryDualModels` proves
`AuxiliaryDualModelsStatement`. The proof works from the definition of
`DualModel` in `Langlands.Stabilization.Elliptic.DualModel`. It uses the
inner identifications from a frame and the scalar extension isomorphism
from each component localization. Once a model is supplied, the argument
does not need the quasi-split hypothesis.

## Transporting a dual torus embedding

Fix a choice of maximal torus \(A\) in the source group. Write \(j\) for
its dual embedding and \(X_A\) for its geometric cocharacter lattice.
`SelfComparison` is the instance of `DualModel.compare` with both tori
equal to \(A\). For an isomorphism \(e:X_A\to X_B\), `pull` sends a
complex character \(z\) of \(X_B\) to \(z\circ e\). Use
\(j_B(z)=j(z\circ e)\). The range and centralizer stay the same and the
diagonal weights are transported by \(e\). The polynomial one-parameter
subgroups witnessing `IsDualRoot` are unchanged. Evaluating their weight
identities after precomposition, in both directions, shows that the dual
roots are transported by \(e\) (`root_pull`). Thus transport of the actual
reduced root datum with this coroot map gives the root requirement for
\(j_B\).

For two such equivalences \(e:X_A\to X_B\) and \(d:X_A\to X_C\), let
\(q:B\to C\) be a geometric isomorphism and let \(p\) be an automorphism
of \(A\) satisfying \(d p_* = q_* e\). By surjectivity of pullback along
\(d\), the comparison of the two matrix embeddings through \(q\) is
equivalent to that of \(j\) with itself through \(p\) (`compare_pull`).
This also supplies corrections to the Galois lifts. Suppose the action of
\(\sigma^{-1}\) on \(X_B\), expressed in the coordinates of \(X_A\), is
the restricted action followed by \(p_*\) for a geometrically normalizing
\(p\). Self-comparison supplies a matrix \(x\) in the dual group that
implements pullback by \(p\). Multiplying the original lift of the
restricted \(\sigma\) on the right by \(x\) realizes the required action
on \(j_B\) (`embedding_pull`).

## Inner identifications

`extend_inner` uses the torus matchings of
`Langlands.Stabilization.Singular.InnerFundamentalProof`. For every target
torus \(B\), choose a matching \(t_B:A\to B\) over the algebraic closure.
The matching supplies a conjugate of the geometric group isomorphism
compatible with \(t_B\), so `IsRootDatumOf.torusTransport` transports the
root datum. A Galois translate of a matching is again a matching. The
difference between the two matchings gives the normalizing automorphism
needed for the Galois correction.

For two target tori use \(p=t_C^{-1}q t_B\). Composing the conjugacies
of the inclusions and transporting back through the ambient isomorphism
shows that a conjugation inducing \(q\) gives one inducing \(p\). Inverse
matchings prove the converse (`comparison_iff`). This proves the full
comparison condition starting from self-comparison at \(A\).

For the global family choose a frame in its prescribed class.
`frameIdentification` uses the inverse of the projected frame cochain
because `Frame.inner` expresses the discrepancy in the opposite direction
from `InnerIdentification.inner`. The geometric inner twist theorem then
allows `extend_inner` for every index. Updating the resulting dependent
function at the designated index with the original model gives exact
equality there, including every chosen embedding.

## Localization

Use the scalar extension of \(A\) inside the specified local component.
`local_model` compares the towers through the global closure and the local
field by their canonical isomorphisms with direct extension to the local
closure. The squares for the inclusion commute by `towerIsoOf_square` and
the component isomorphism. The two cocharacter formulas in
`Langlands.GroupScheme.Torus.CocharacterFieldTransport` and
`ClosureMap.fieldEmbedding_res` give equivariance for the specified
restriction map. The normalizing correction can therefore be the identity.

The torus already splits over the global closure. Extend its root datum by
`IsRootDatumOf.baseChange` and then transport it through the comparison
square. Both maps preserve reducedness. Every automorphism of the extended
split torus lifts uniquely to the smaller closure (`unique_lift`), since
base change identifies cocharacters and these determine morphisms out of
split tori. The normalizer comparison descends by
`exists_isNormalizingPoint_baseChange_mapIso` for the maximal split torus,
with uniqueness identifying the induced automorphism. The other direction
uses base change of a normalizing point. Transport along the square and
`compare_pull` now yield self-comparison for the local embedding.

The Weil pullback is closed by continuity of restriction. Composing the
original section with restriction gives its continuous section. Equality
of the dual subgroups preserves algebraicity and reductivity. Finally
`extend_inner` applied to the identity inner identification extends the
local embedding and its self-comparison to all local choices.
