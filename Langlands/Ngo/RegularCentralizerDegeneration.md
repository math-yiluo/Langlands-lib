# Degeneration to the positive principal nilpotent

The module `Langlands.Ngo.RegularCentralizerDegeneration` proves
`toral_add_principalPlus_regular`. Let \(k\) be algebraically closed, let
\(p\) be a split pinning of \(G\) with `GoodCharacteristic k p.base`, and
let \(b\) be a scheme action representing the adjoint action
(`Lie.RepresentsAdjoint G b`). Write \(e\) for `principalPlus p`, the sum
of the pinned simple root vectors. If \(t\) lies in `principalGrade p 0`,
then the point \(t+e\) of the Lie algebra lies in the regular open
`lieRegular p b`.

The proof of the normal form for regular elements in
`Langlands.Ngo.RegularCentralizerNormalFormProof` uses this result. There
\(t\) has degree zero and \(e\) has degree one for the principal grading.

## The regular open

By `Chevalley.dominance`, some conjugate of a toral vector over an extension
field is a generic point of the Lie algebra. By
`rank_le_stabilizerDimension_of_dominance`, the dimension of the stabilizer
fibre at every point of the Lie algebra scheme is then at least the rank.
Here the rank is that of the character lattice of the pinned torus. This
lower bound gives two consequences. The locus `lieRegularSet p b`, where
the stabilizer dimension equals the rank, is open
(`isOpen_lieRegularSet_of_rank_le`). So it coincides with `lieRegular p b`
(`lieRegular_eq_of_isOpen`). That open is invariant under the action
(`invariant_lieRegular_of_isOpen`). The principal nilpotent \(e\) belongs to
it by `principalPlus_mem_lieRegular`.

## The deformation

Let \(U\) be the preimage of `lieRegular p b` under the line
`LieLine.family e t`, \(c\mapsto e+ct\). By `LieLine.parameter_family`, the
point `parameter c` lies in \(U\) exactly when \(e+ct\) lies in the regular
open. So \(U\) contains the point at \(c=0\). The field \(k\) is infinite,
being algebraically closed. Hence `LieLine.dense` gives a nonzero scalar
\(c\) such that \(e+ct\) is regular.

Apply `principalToralInvariants` with \(n=1\) and \(v=e\), which lies in
`principalGrade p 1` (`principalPlus_mem_principalGrade`). It gives
\(g\in G(k)\) with \(\operatorname{Ad}(g)\,t=t\) and
\(\operatorname{Ad}(g)\,e=c^{-1}e\). Hence
\[
 c\,\operatorname{Ad}(g)(t+e)=e+ct .
\]
The stabilizer dimension at \(e+ct\) is the rank (`lieRegular_subset`). By
`stabilizerDimension_smul`, multiplying a vector by the nonzero scalar
\(c\) does not change the stabilizer dimension. So the stabilizer dimension
at \(\operatorname{Ad}(g)(t+e)\) is the rank, and this point lies in
`lieRegularSet p b`, which is the regular open.

Since \(b\) represents the adjoint action, \(\operatorname{Ad}(g)(t+e)\)
is the translate of \(t+e\) by \(g\) under \(b\). Invariance of the regular
open gives that \(t+e\) lies in it. The Lean proof shows this at the unique
point of \(\operatorname{Spec}k\), which is every point of the range of the
corresponding morphism.

## Provenance

The result is an auxiliary step for
`RegularCentralizerNormalFormStatement`. That statement formulates the
Jordan reduction in the proof of Proposition 2.3.1 of Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §2.3, p. 32 (`ngo-2010-fundamental-lemma-published`). Ngô does not
state the regularity of \(t+e\) separately. The argument above, through the
principal grading and the openness of the regular locus, is the one
implemented in Lean.
