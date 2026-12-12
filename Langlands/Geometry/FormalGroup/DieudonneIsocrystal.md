# The isocrystal of an integral Dieudonné module

`Langlands.DieudonneModule.RationalSpace` is
\(\operatorname{Frac}(W(k))\otimes_{W(k)} M\) for an integral
Dieudonné module over a perfect field \(k\) of characteristic \(p\).
Its dimension over the fraction field equals the rank of the integral
Witt module.

On a pure tensor, Frobenius acts by
\(a\otimes x\mapsto \sigma(a)\otimes F(x)\) and Verschiebung acts by
\(a\otimes x\mapsto \sigma^{-1}(a)\otimes V(x)\).
The relations \(FV=VF=p\) persist after extending scalars. Since \(p\)
is invertible in the fraction field, the extended Frobenius is bijective
and defines an isocrystal. An integral Dieudonné homomorphism acts
linearly after extending scalars, and its commutation with Frobenius on
pure tensors gives `DieudonneModule.isocrystalMap`.

The construction is the rationalization of the \(W(k)\)-module
described in Waterhouse, *Abelian varieties over finite fields*, §1.2,
pp. 524–525.
[Published article](https://www.numdam.org/articles/10.24033/asens.1183/)
