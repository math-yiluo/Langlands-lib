# The nilradical Lang substitution over the Levi slice

`ParabolicPair.leviNilradicalLangMap` sends \((z,u)\) to
\((z,z^{-1}uzu^{-1})\) for \(z\in L\cap{}^0G\) and \(u\in N\).
`ParabolicPair.measurePreserving_leviNilradicalLangMap` says that it takes the
product of \(J(z)\,d\mu_L(z)\) and \(d\mu_N(u)\) to
\(d\mu_L(z)\,d\mu_N(u)\), where \(J(z)=|\det(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-1)|\).

The determinant is continuous by computing it in a finite basis of the
nilradical. The measure proof uses the product measure formula on measurable
sets. At Haar-almost every Levi point, `ae_isRegular_leviSlice` applies, so
`map_nilradicalLangHomeomorph_symm` computes the measure of the corresponding
nilradical section with the factor \(J(z)\).
