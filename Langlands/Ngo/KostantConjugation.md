# Integral conjugation by the twisted Kostant centralizer

`KostantConjugationStatement` is a consequence of the equivariant regular centralizer comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§2.1 and 3.2. It gives the scheme calculation needed for the local count of §8.2.

Use the descended Kostant pair of a pinned outer twist in good characteristic. Its section centralizer is affine and smooth over the characteristic base. Let $u:T\to R$ be schematically dominant over the twisting base, $a$ a parameter over $R$, $j$ an element of the section centralizer over $a$, and $g$ an ambient group element over $T$. If the inverse translate by $g$ of the Kostant section at $a|_T$ extends to a Lie point over $R$, then $g^{-1}(j|_T)g$ extends to a group element over $R$. The embedding of $j$ is the section stabilizer inclusion `groupElement`. No regularity of the extended Lie point is required.
