# Nonsplitting for quotients of standard modules

The proof of Proposition 4.5.2 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, pp. 94–95, uses the scalar endomorphisms of the induction with one length-two standard factor. Its argument uses the unique irreducible quotient and multiplicity one. This module implements a sufficient criterion for the GL representations in that argument.

For positive rank, `MixedTransition.standardExtension` constructs a `MixedTransition.Extension` from a short exact sequence of smooth GL representations with irreducible ends, provided its middle term $I$ is a quotient of a standard module. Here `Classification.SpehPair.IsStandardQuotient` means that a precedence-ordered product of segment heads surjects onto $I$. The maps of the extension are the supplied maps. The proof of nonsplitting uses `extensionOfScalarEnd` from `MixedSequence`.

The main input `scalarEnd_of_standardQuotient` proves that every endomorphism of such an $I$ is scalar. By `exists_merged_headOccursOnce` and independence of the ordered product we may use a standard module $M$ with simple head of multiplicity one and a surjection $p:M\to I$. Finite length follows from that of the inducing product. For positive rank the irreducible smooth GL representations are admissible by `glFiniteLengthAdmissibility` applied to simple objects.

The argument of `scalarEnd_of_cover` works for any group with admissible irreducible smooth representations and any finite-length quotient of a cover with this head property. The zero quotient is immediate. Otherwise choose a simple quotient $q:I\to P$. For an endomorphism $f$ of $I$, either $qf=0$ or $qfp$ is surjective and has the same kernel as $qp$. Since $p$ is onto, $qf$ factors through $q$. A linear section of $q$ defines the resulting endomorphism of $P$, and equivariance follows from the factorization. Admissible Schur gives $qf=cq$.

The image of $f-c\,\mathrm{id}$ lies in the kernel of $q$. If nonzero, this image has a simple quotient $S$ by finite length. As a quotient of $M$, it is isomorphic to $P$. On the other hand `SpehPair.isSubquotient_kernel_comp` places the image inside the subquotients of $\ker(qp)$. Hence $P$ occurs again there, contrary to multiplicity one.

The standard quotient hypothesis concerns an actual smooth representation. Transferring the endomorphism conclusion to its Aubert dual requires a separate argument.
