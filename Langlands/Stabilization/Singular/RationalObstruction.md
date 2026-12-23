# Rationality of the adelic orbit

This is the obstruction criterion of R. E. Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), Theorem 6.6, pp. 382–384, together with its
orbit invariance as in §§6.5–6.7. The reference element belongs to the inner
form used in `SemisimpleDatum`. Its centralizer `r.I` in the derived group
`r.P` is assumed connected reductive and `r.P` simply connected. The comparison `e` satisfies
`IsComponentComparison`. The arithmetic inputs are explicit in
`AdelicDualityLaws` and `KernelDualityLaws`. In particular the first law
assumes the kernel description for (2.2.1) used under the restriction on
factors of type $E_8$.

For an adelic element in the specified stable class there is a unique
obstruction character on `r.obstructionGroup`. It is trivial exactly when
some conjugate by an element of $G(\mathbb A_F)$ is the diagonal image of a
point of $G(F)$. For every such adelic conjugation the projected difference
invariant is trivial and the obstruction character is unchanged.

The criterion uses the image of the two cohomology kernels from (6.6.2) and
(6.6.3). That image measures the possible changes of the first obstruction
and coincides with the kernel of the projection (6.5.1). In particular,
the duality hypotheses at the starting element suffice for the whole orbit.
