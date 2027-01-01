# The complementary-root cover inside the twisted Levi cover

`LeviRelativeLiftStatement` gives Definition 6.4.1(1) and Lemma 6.4.2 of
T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. 148 (2026), p. 1283. It specifies the lift by its action on
χ-characters and includes the cartesian property and closed embedding as
derived conclusions.

Let `F` be a locally compact nontrivially normed field. Let `i` include
`M` in `G` over `F` as a twisted Levi, so both are connected reductive
and the inclusion becomes a Levi inclusion over some extension. Fix a
maximal torus `j` of `M` and a normed finite Galois extension `K/F`
splitting this torus `S`. The field and group schemes use one universe.
The signed datum `B` on `S` uses exactly
\[
 C=R(S,G)\smallsetminus R(S,M).
\]
The full torus cover of Lemma 6.4.3 uses a different root prescription.

## Orbit presentation

The statement supplies a torus quotient `q` by the scheme-theoretic
derived group in the fppf sense. For **every** such `q` with target `T`,
`K` splits `T` and there exists a finite signed datum `D` on `T` with
a signed Galois-equivariant surjection \(\pi:C\to R\). Its fibres are
exactly the orbits under the Weyl group of `S` in `M`, expressed by the
normalizer image on characters over `K`. Writing \(f=q\circ j\), it satisfies
\[
 f^* D_b = \sum_{a\in\pi^{-1}(b)} a.
\]
These are the two conditions in `presents`. They realize Lemma 6.1.1(1)–(2)
and Definition 6.1.2 in the coordinates of the chosen `S`, as in Fact
6.1.7(1), pp. 1277–1278 and 1280. Distinct orbits with equal labels remain
distinct indices. Comparison across choices of maximal torus is separate.

## Points and characters

For every such presentation, `B` and `D` give topological double covers
and satisfy `CharacterFormulas` of §3.2, pp. 1240–1241. In particular,
every continuous χ-datum determines a unique genuine character by the
signed orbit product. Continuous χ-data on `D` exist, and inflating any
of them gives continuous χ-data on `B`. Here `π.inflate` precomposes the
factor at \(\pi a\) with the field norm from the field of \(a\) to that
of \(\pi a\) on the relevant units (Corollary 5.3.4 and Definition 5.3.5,
p. 1265).

The group `D.LeviCover q` consists of pairs \((d,m)\) with
\(p_D(d)=q(m)\). It is a locally compact Hausdorff topological group,
a central extension of \(M(F)\) by the two complex signs with a covering
projection. Its map to the first coordinate and the splitting
\(m\mapsto(1,m)\) on the kernel of \(q(F)\) are continuous. This pullback
requires no surjectivity of \(q(F)\).

There is a unique continuous homomorphism \(g:B_\pm\to D_\pm\) fixing
signs, covering \(f(F)\), and satisfying
\[
 \theta_\chi(g(x))=\theta_{\pi^*\chi}(x)
\]
for every continuous χ-datum on `D`. Here the subscript ± denotes the
double cover associated to the indicated datum. The character condition
comes from Construction 5.1.5, pp. 1259–1260, Construction 5.4.3 and
Proposition 5.4.6, pp. 1266–1268, applied in the left diagram of
Proposition 5.5.1, p. 1274. It ensures uniqueness since even one genuine
character distinguishes the two elements over a given point.

For any such `g` the lift in Lemma 6.4.2 is
\[
 \ell(x)=(g(x),j(p_B(x))).
\]
It preserves signs and both indicated coordinates. The map
\(x\mapsto(\ell(x),p_B(x))\) identifies `B.DoubleCover` with the pullback
of `D.LeviCover q` along `j` by a unique multiplicative homeomorphism
with this formula. Indeed, the sign isomorphism gives the cartesian
square of a lift between covers (Fact 5.1.2(1), p. 1258). The lift is a
closed embedding since the closed subgroup inclusion `j` gives a closed
embedding on rational points and the pullback preserves this property.
