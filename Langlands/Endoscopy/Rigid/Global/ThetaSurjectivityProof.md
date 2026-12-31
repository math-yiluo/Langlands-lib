# Surjectivity of evaluation of the global rigid class

`thetaSurjectivity` proves [ThetaSurjectivityStatement](ThetaSurjectivityStatement.md),
the surjectivity in Kaletha, *Global rigid inner forms and multiplicities of
discrete automorphic representations*, §3.3, (3.10).
For an admissible tower and an extension $E$ with distinguished finite
projections, every class in $H^2(\Gamma,A)$ for a finite discrete abelian
Galois module $A$ is the image of the extension class under some locally
constant equivariant homomorphism from the global band to $A$.

The proof applies [thetaSurjectivityReduction](ThetaSurjectivityReductionProof.md)
to [tateLatticeH2](TateLatticeH2Proof.md). To see why the lattice theorem
applies, choose a tower stage through which both a representative cocycle
and the action on $A$ factor, with splitting field $L$ containing the
character values. The reduction presents the character group of $A$ by a
finite free lattice $X$ with permutation kernel. Evaluating the cocycle
on these characters gives a relative cocycle with values in
$\operatorname{Hom}(X,L^\times)$.

The lattice theorem enlarges the set of places while keeping the splitting
field fixed. At this enlarged index it gives a comparison for **every**
simultaneous fundamental cocycle. Thus the reduction can use the particular
cocycle supplied by the distinguished finite projection of $E$ there.
The comparison expresses the relative cocycle, up to a coboundary, by
evaluating the ratios of the fundamental cocycle against an equivariant
degree-zero divisor map on $X$.

Lifting this divisor map gives a homomorphism from the finite band to $A$.
The reduction combines the comparison cochain with the correction for the
roots in the finite cup product and descends the result through the
permutation kernel. The resulting cochain identifies the original class
with the image of the finite cup class. Composing the homomorphism with
the global band projection therefore gives the required preimage under
transgression. Only the finite projection condition on $E$ enters this
argument.
