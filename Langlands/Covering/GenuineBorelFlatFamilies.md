# Flat families from the adelic Borel height

The function `flatBorelFamily` multiplies a function \(f_0\) on a group
over \(\mathrm{GL}_r(\mathbb A_K)\) by the Borel height character
\(\prod_i |t_i|_{\mathbb A_K}^{\nu_i}\), evaluated at an Iwasawa
diagonal \(t\) of the projected group element. It works for all
\(\nu\in\mathbb C^r\) and specializes to \(f_0\) at zero.

The published Iwasawa decomposition gives the diagonal tuple. For
two factorizations \(x=bk=b'k'\), the equality
\(b^{-1}b'=kk'^{-1}\) places the quotient in the compact
intersection of the upper triangular group and the standard compact
subgroup. The diagonal extraction is continuous and multiplicative on
the upper triangular group. Each coordinate idele norm is therefore a
continuous positive-real-valued character, which is trivial on the
compact intersection. The diagonal norms agree, so the resulting
family satisfies `IsFlatBorelFamily` and is uniquely determined by that
formula.

For each fixed group element, every height factor is an exponential
of a complex-linear function of a coordinate of \(\nu\), since the
idele norm is strictly positive. Taking the finite product and
multiplying by the fixed value of \(f_0\) proves
`IsFlatBorelFamily.differentiable`.

This construction implements the height twist underlying the flat
sections in Kazhdan and Patterson, *Metaplectic forms*, §II.1, printed
pp. 108–109. Their parameters have zero sum. The Iwasawa and
compact-character arguments give the height formula for arbitrary
parameters and use only the projection to the adelic linear group.
[Kazhdan and Patterson, *Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/)
