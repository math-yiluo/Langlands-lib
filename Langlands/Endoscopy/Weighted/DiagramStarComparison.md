# Geometric comparisons from the based root data of centralizers

In Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.2, pp. 147–148, the geometric comparison with the barred group
transports the Galois action up to inner automorphisms. The action
on the based datum records the result of restoring the pinning.
`DiagramStarComparison` isolates a sufficient condition for the
inner-comparison part of this construction. It takes two pinnings
over an extension \(K/F\), with tori defined over \(F\), an equivalence
of their root data preserving the simple roots, and compatibility
of that equivalence with the star actions. The ambient groups are
affine and locally of finite type over \(F\). The pinnings include
connected reductivity over \(K\).

`pinned` chooses the isomorphism supplied by `pinnedIsomorphism`.
`character` evaluates its character formula on each character
of the source. `cocharacter` evaluates the corresponding formula
on a source cocharacter. In this direction the torus isomorphism
acts by `e.coweightEquiv.symm`, since `RootPairing.Equiv` records
the coweight equivalence in the opposite direction.

For algebraically closed \(K\), `innerComparison` proves
`DiagramInnerComparison` for this same isomorphism \(\psi\).
For each \(\sigma\) the discrepancy \(\sigma^*\psi\circ\psi^{-1}\)
preserves the target torus. Star compatibility places its character
action in the Weyl image by
`StarCompatibleInnerTwist.characterAut_twistTorusIso_mem_weylImage`.
The pinned Weyl criterion produces a point of the adjoint quotient
acting by this discrepancy. Surjectivity and local finite presentation
of the quotient give a lift \(t\) over \(K\). The adjoint action of
its image equals conjugation by \(t\). Transporting this conjugation
through \(\psi^{-1}\) gives
\(\sigma^*\psi=\psi\circ\operatorname{Int}(\psi^{-1}(t))\).
This argument requires neither a finite Galois extension nor a
choice of a cocycle lifting the adjoint points.

The result concerns individual group comparisons. Identifying
the chosen tori with the diagram tori and relating the two lattice
maps to the diagram are separate geometric conditions.
