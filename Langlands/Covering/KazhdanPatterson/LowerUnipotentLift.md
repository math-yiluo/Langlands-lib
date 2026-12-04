# The canonical lift of the lower-unipotent subgroup

`slLowerUnipotent n F` is the subgroup of lower unitriangular matrices of
\(\mathrm{SL}_n(F)\), the preimage of `GeneralLinear.lowerUnipotent` under the inclusion into
\(\mathrm{GL}_n(F)\). `mem_slLowerUnipotent_iff` and `mem_slUpperUnipotent_iff` describe the two
unipotent subgroups by their entries, `transvection_mem_slUpperUnipotent` and
`transvection_mem_slLowerUnipotent` place the root elements in them, and `upperRootHom` and
`lowerRootHom` are the root subgroups as homomorphisms from the additive group of \(F\).

**Setting.** \(q\colon W\to\mathrm{SL}_{r+1}(F)\) is a surjective homomorphism whose kernel is
central and killed by a natural number \(e\) with \(e\neq0\) in \(F\). The Library's canonical
splitting `splitUpperHom` over the upper-unipotent subgroup is then defined
(`slUpperUnipotentSplitting`), and `splitUpperHom_projects'` records that it is a section.

**The lower lift.** `weylMatrix_revPerm_conj_mem_upper` shows that conjugation by the Weyl matrix
of the order-reversing permutation \(w_0\) carries lower unitriangular matrices to upper ones.
`longWeylLift` is a chosen preimage \(\tilde w_0\) of that Weyl matrix, and
`lowerToUpperUnipotent` is conjugation by \(w_0\). The lower lift is
\[
s^-(a)=\tilde w_0^{-1}\,s^+(w_0\,a\,w_0^{-1})\,\tilde w_0
\]
(`splitLowerHom`), a homomorphism and a section (`splitLowerHom_projects`).

**Equivariance.** `splitUpperHom_mul_eq_mul`: if \(a\,q(g)=q(g)\,b\) for upper unitriangular
\(a,b\) and \(g\in W\), then \(s^+(a)\,g=g\,s^+(b)\). This is the Library lemma
`unipotentLift_mul_eq_mul`: the \(e\)-th roots of \(a\) and \(b\) in the upper-unipotent group
satisfy the same relation, the two resulting elements \(s^+(a_0)\) and \(g\,s^+(b_0)\,g^{-1}\)
have the same image under \(q\), and elements with the same image have the same \(e\)-th power
because the kernel of \(q\) is central of exponent dividing \(e\).
`splitLowerHom_mul_eq_mul` is the same statement for \(s^-\), reduced to the upper case by
conjugating with \(\tilde w_0\). Two preimages of the Weyl matrix differ by a central element, so
\(s^-\) does not depend on the choice of \(\tilde w_0\).

**Root values.** `splitUpperHom_upperRootHom` and `splitLowerHom_lowerRootHom` show that on a
root group the two lifts are the canonical root lifts `transvectionPowerLift`. Both follow from
the Library lemma `transvectionPowerLift_eq_of_hom`: a homomorphic lift of a root group equals
the canonical power lift.
