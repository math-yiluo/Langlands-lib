# Normalizing an unramified genuine torus character by a determinant twist

`KPNormalizeCentralCharacterStatement` states Kazhdan–Patterson Lemma I.1.1
and Corollary I.1.2 together. Let \(F\) be nonarchimedean local with a
primitive \(n\)-th root of unity, \(r,n\geq 1\), and \(|n|_F=1\) for the
residue-normalized absolute value. Use the arithmetic Hilbert symbol \(H\)
or its inverse consistently. The parameter-\(c\) cover is formed with
`steinbergKPCocycle` from the central Steinberg kernel and its homomorphism
to \(\mu_n(F)\) with root defects \(H(x,y)^{-1}\). Each coefficient has \(n\)-th power one. The supplied diagonal
formula is that of `steinbergKPCocycle_diagonal` with the Hilbert-symbol
interchange law.

Take local splitting data for the full integral subgroup with the diagonal,
permutation and upper-unipotent restrictions of Proposition 0.1.3. Write
\(K^*\) for the compact open lifted subgroup, \(Z\) for the ambient center,
and \(Z_T\) for the center of the covered torus. Use the topology from the
local splitting. Let \(\omega\) be a continuous character of \(Z_T\) with the
prescribed faithful restriction on \(\mu_n(F)\). Assume it is unramified,
so its power pullback is trivial on the integral diagonal subgroup.

There is a continuous character \(\chi:F^\times\to\mathbb C^\times\) for
which the character
\[
 \omega_\chi(z)=\omega(z)\chi(\det p(z)),\qquad z\in Z_T,
\]
is trivial on \(Z\cap K^*\) and has norm one on \(Z\). The constructor
`kpDeterminantCharacter` uses the actual projection \(p\) restricted
to \(Z_T\). The two
conditions are expressed on the elements of \(Z_T\) lying in the indicated
ambient subgroups. The ambient center is contained in the covered torus
since its projection consists of scalar matrices.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See Lemma I.1.1 and Corollary I.1.2, printed pp. 59–60 (PDF pp.
26–27), and the cover and integral splitting in §0.1, pp. 38–44 (PDF pp.
5–11). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
