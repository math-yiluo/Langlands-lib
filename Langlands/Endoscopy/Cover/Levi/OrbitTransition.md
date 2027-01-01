# Changing the maximal torus

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), pp. 1277–1278, Lemma 6.1.1(3) and
Definition 6.1.2 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

A `LeviMaximalTorus M` packages a torus over $F$, its inclusion and the
maximality proof. Let $a,b$ correspond to $j_a:S_a\to M$ and
$j_b:S_b\to M$. Over a common splitting field $K$, `IsConjugation K a b e`
means that the isomorphism $e:S_{a,K}\to S_{b,K}$ satisfies
$\operatorname{Ad}(m)\circ j_{a,K}=j_{b,K}\circ e$ for a point $m\in M(K)$.
This is `HomConjugate` on morphisms of group schemes.

`IsTransition K a b i f` requires existence of such an isomorphism and
requires **every** such isomorphism to induce the same bijection
$f:R_{S_b}\to R_{S_a}$. It specifies the contravariant rule on entire
orbits as finite sets of characters,

$$
  f(O)=\{\alpha\circ e:\alpha\in O\}.
$$

`LeviOrbitTransitionStatement` asserts existence and uniqueness of this
bijection. It also states `CoverDatum.IsLabelEquiv` for any two realizations
of the orbit datum with the same abelianization. `IsOrbitModel` records the
signed orbit projection and fibre sums in `IsLeviOrbitReduction`. The
transition commutes with $\operatorname{Aut}_F K$ and with negation, and
preserves labels in $X^*(M_{\mathrm{ab},K})$. The conjugating point itself
need not be rational over $F$.

Taking $K=F^s$ gives the comparison of the lemma. Its formulation over an
arbitrary common splitting field also applies to a finite Galois field.
Over such a field the two tori become split maximal tori and hence are
conjugate by rational conjugacy of maximal split tori. Two conjugations
differ by a normalizer element, which acts within orbits. This also
explains why Galois conjugation leaves the transition unchanged. The labels
are preserved because conjugation acts trivially on the abelianization.
