# The \(p\)-divisible tower at a Harris trait fixed point

For a represented fixed tuple with underlying abelian scheme \(B\) over
the geometric residue field, `FixedTuple.traitTwistedTowerIso` gives an
integral isomorphism from the Frobenius pullback of \(B[p^\infty]\) to
\(B[p^\infty]\). The base change comparison first identifies the pulled
back kernels with the kernels of the pulled back abelian scheme. The
prime-to-\(p\) tuple isomorphism then acts on these kernels by
`primeLocalPDivisibleGroupFunctor`.

`FixedTuple.traitTowerFrobeniusIso` is the action of virtual Frobenius
in the rational kernel tower category. Its homomorphism equals the
rational image of `traitRelativeTowerFrobenius` followed by
`traitTwistedTowerIso`. This uses compatibility of the integral,
prime-local and rational tower actions. The rational algebra action
commutes with this Frobenius because the action on the abelian scheme
commutes before applying the functor.

The construction realizes on the actual kernel tower the \(p\)-part of
the virtual abelian variety used by Kottwitz, *Points on some Shimura
varieties over finite fields*, §16, pp. 429–432.
[Published article](https://doi.org/10.2307/2152772)
