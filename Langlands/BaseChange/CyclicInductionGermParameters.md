# Slope parameters in the elliptic compact germ comparison

Let \(K/F\) be an extension of \(p\)-adic fields of degree \(n=es\),
and let \(\gamma\) be the matrix of multiplication by a unit of the
field \(K\). If its determinant has order \(ds\), then for every
scalar \(c\) of order \(-d\), the matrix \(\gamma\) lies on the
compact slope defined by \(c\) and \(e\).
`multiplicationMatrix_compactSlope_of_detOrder` applies the norm
order formula to the multiplying element and to \(c\). Substituting
the determinant order shows that the element acting by \(c\gamma^e\)
has order zero in \(K\).

When \(d\) and \(e\) are coprime, `cyclicGermParameters_of_detOrder`
recovers \(s\) as \(\gcd(n,|ds|)\) and \(e\) by division. These are
the partition size and reduced slope denominator in Waldspurger
VIII.1. The proof factors \(s\) out of the gcd.
[Waldspurger (1991), §VIII.1](https://doi.org/10.4153/CJM-1991-049-5)

`isUnit_subfieldRamificationIndex_of_finrank_lt` converts tame rank
to the unit condition for the minimal factorization. The relative
ramification index divides \(n\), so when \(n<p\), its image in the
residue field of \(F\) is nonzero.
