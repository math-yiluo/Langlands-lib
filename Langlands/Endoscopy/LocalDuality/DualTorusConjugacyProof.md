# A single conjugation for the dual torus

`Langlands.Endoscopy.LocalDuality.dualTorusConjugacy` proves
[`DualTorusConjugacyStatement`](DualTorusConjugacy.md). Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §1.6.4, p. 16
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`),
asserts conjugacy for each point of the dual torus of a regular centralizer.
Here the argument applies to any maximal torus of a connected reductive group
over a field $F$ with separable closure $K$, both fields in `Type`. For each
$\sigma\in\operatorname{Gal}(K/F)$ the same conjugating element works for all
points of the dual torus.

## Lifting the Weyl element

For a based datum $D$, write $\iota$ for `dualSection D` and $A$ for its
group of based automorphisms. In `weyl_conjugation`, fix a Weyl element $w$.
The surjection in [`Ngo.dualNormalizer`](../../Ngo/Endoscopy/NormalizerProof.md)
gives a lift $n$ of $(w,1)$ in the normalizer of the dual torus inside
$\widehat G(\mathbf C)\rtimes A$. The quotient preserves the $A$ coordinate,
so $n=(g,1)$ for $g$ its left coordinate. Since `extendedAut D` sends
$(w,1)$ to $w$, the conjugation formula for $n$ gives

$$
  \iota(w\cdot u)=g\,\iota(u)\,g^{-1}
  \qquad (u\in\widehat T(\mathbf C)).
$$

Lean passes from the semidirect product to this equality by injectivity of
`SemidirectProduct.inl`. The choice of $n$ precedes the choice of $u$.

## Comparing the actions

Suppose $a$ is a based automorphism with underlying automorphism $wb$.
By [`Ngo.dualPointAction_section`](../../Ngo/Endoscopy/Pinned.md), the pinned
lift sends $\iota(t)$ to $\iota((wb)\cdot t)$. Since `dualAction D` is a
homomorphism, `conjugation_of_weyl_correction` applies the preceding formula
at $u=b\cdot t$ to obtain $g\,\iota(b\cdot t)\,g^{-1}$.

For the [pinning](PinnedDuality.md) $d$ with the given torus, take $a$ to be
`pinningStar d σ` and $b$ to be `d.galoisAction σ`. The required factorization
is `d.exists_weyl_mul_galoisAction_eq_starAction σ`. The coweight map of $b$
is by definition the geometric action of $\sigma^{-1}$ on $X_*(T_K)$.
Thus $b\cdot t$ is exactly precomposition of $t$ by `torusAction F K T σ⁻¹`,
which proves the claimed identity. The argument makes no compatibility claim
about the lifts for different Galois elements.
