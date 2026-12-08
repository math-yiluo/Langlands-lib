# The integral Harris Hecke correspondence and its closed fibre

At a place \(v\) of the CM field \(K\) above \(p\), the map
\(\mathcal O_K\otimes\mathbb Z_{(p)}\to \mathcal O_{K,v}\) inverts all
integers prime to \(p\). A tame level
arrow induces a morphism between representing schemes by Yoneda. Pulling
back along the trait map and then along its closed point gives the
level map on special fibres used in Kottwitz's count.

The forgetful leg and the translation leg are the maps of the two arrows
at the intersection level of [Kottwitz, *Points on some Shimura varieties
over finite fields*, §16](https://doi.org/10.2307/2152772).

For the embedding \(\theta:\mathbf C\to\overline{\mathbf Q}_p\) used on
the rational tower, put \(\theta_{\mathrm{ref}}=\theta\circ\mathrm{conj}\).
The integral trait is at the place \(v\) induced by \(\theta_{\mathrm{ref}}\)
and the distinguished embedding of \(K\). The identity
`harrisPlace_conjugatedBase` says that the CM conjugation of the rational
base pulls \(v\) back to the place induced by \(\theta\).

`harrisReflexExtensionDegree` shows that the reflex local degree \(f\)
divides \(j[\kappa(v):\mathbf F_p]\). When the local degree agrees with
the CM residue degree, the quotient is \(j\). In the rational-reflex
case of rank two with one real embedding of the totally real field,
the Hodge function is constantly \(1\), so \(f=1\). The quotient is
\(2j\) at an inert CM prime and \(j\) at a split prime in this case.
