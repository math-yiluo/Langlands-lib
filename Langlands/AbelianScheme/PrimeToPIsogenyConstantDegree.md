# Inverting isogenies of constant prime-to-\(p\) degree

`primeToPIsoOfConstantDegree` gives the isomorphism in the category localized
at \(p\) whose forward arrow is an actual isogeny of constant degree coprime
to \(p\). The base is locally Noetherian and can have several connected
components.

The scheme kernel has the same constant rank as the isogeny by the Cartesian
square at the identity. For a finite flat commutative group scheme of constant
rank \(r\), `multiplication_eq_one_of_hasConstantDegree` applies
`points_pow_finrank_of_local` over the local ring of the base at the image of
each source point. The resulting equality of the \(r\)-fold multiplication
and the trivial homomorphism spreads to open neighborhoods of the source
points. The kernel is therefore killed by \(r\), so
`isPrimeToPQuasiIsogeny_of_kernel` supplies the inverse after localization.

This is the kernel-annihilation argument of `IsIsogeny.rationalIso` with a
specified constant degree used as the denominator. The prime-to-\(p\)
version permits the use of actual polarized abelian schemes of fixed degree
in the moduli comparison of K.-W. Lan, *Arithmetic compactifications of
PEL-type Shimura varieties*, Ph.D. thesis, Harvard University, 2008,
Proposition 1.4.3.3.
