# The finite average on supported root power classes

Fix a number field \(K\), an integer \(n>1\), and a primitive \(n\)-th root of
unity in \(K\). For every prescribed finite set of finite places,
`KPSupportedRootAverageStatement` chooses a finite set \(S\) containing it
that admits the full \(S\)-unit Kummer construction. Take the idèles that are
units outside \(S\) at the finite places and quotient by those whose components
at \(S\) and at all archimedean places are local \(n\)-th powers. This gives
the root power classes at \(S\) and all archimedean places.

The Hilbert pairing \(B\) descends to these power classes because the local symbols are
trivial on powers, and outside the support a pair of local units has trivial
symbol. The image of the principal idèles supported on \(S\) is its own annihilator. One
inclusion is Hilbert reciprocity. For the other, pairing trivially with the
supported principal idèles makes the Artin action trivial on the generating roots
of the full \(S\)-unit Kummer extension, by `mem_powerLocalUnit_of_hilbert_sUnit`.
The description of the norm subgroup then
expresses the idèle as a product of a principal idèle and one in the
power-local-unit subgroup.

The cardinality of the image of the principal idèles is \(n^{|S|+r_1+r_2}\),
where \(r_1\) and \(r_2\) are the numbers of real and complex places. The
supported local power quotient has cardinality \(n^{2(|S|+r_1+r_2)}\).
The supported exact sequence divides this cardinality by the index of the
Kummer norm subgroup in the idèle class group, which is \(n^{|S|+r_1+r_2}\).

Let \(F\) be a complex-valued function on the quotient and let
\(\varepsilon\colon\mu_n(K)\to\mathbb C^\times\) be an injective homomorphism.
Assume \(F(yx)=\varepsilon(B(x,y))F(x)\) for every \(x\) in the quotient and
\(y\) in the image of the supported principal idèles. Averaging over \(y\)
kills each term whose class is outside the principal image, by finite
character orthogonality and injectivity of \(\varepsilon\). Each principal
class has value \(F(1)\). Summing over all classes gives
\(n^{|S|+r_1+r_2} F(1)\).
