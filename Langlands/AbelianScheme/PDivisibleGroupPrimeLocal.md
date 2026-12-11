# Prime-local homomorphisms on the abelian \(p\)-divisible group

`Langlands.AbelianScheme.primeLocalPDivisibleGroupFunctor` extends the
kernel tower functor to the category whose Hom groups are tensored with
\(\mathbb Z_{(p)}\). The target consists of the integral kernel towers.
The map \(\mathbb Z_{(p)}\to\mathbb Z_p\) sends each allowed denominator to
a unit, and the actual tower Hom groups carry their \(\mathbb Z_p\)-module
structure. Extending coefficients along that map gives the action on
prime-local homomorphisms.

The comparison with `rationalPDivisibleGroupFunctor` checks pure tensors
using the agreement of the two maps from \(\mathbb Z_{(p)}\) to
\(\mathbb Q_p\). Thus a prime-local abelian isomorphism induces an
isomorphism of integral towers whose rational image agrees with the
rational abelian action. This follows from functoriality of the kernel
tower \(A(p)\) described by Waterhouse, *Abelian varieties over finite
fields*, §1.2, and the \(p\)-adic scalar structure on morphisms of towers.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
