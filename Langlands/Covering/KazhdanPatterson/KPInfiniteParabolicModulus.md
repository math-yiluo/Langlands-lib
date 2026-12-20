# Modular character of the infinite adelic block parabolic

Let $Q$ be the upper block parabolic for a block shape $B$ over the infinite adeles of a number field $K$. Write $M$ for the product of the diagonal general linear groups and $U$ for the unipotent radical. For $p\in Q$ with diagonal blocks $m_i$ of sizes $n_i$, `kpInfiniteParabolic_modularCharacter` proves
$$
\Delta_Q(p)=\prod_{i<j}\frac{|\det m_i|_\infty^{n_j}}{|\det m_j|_\infty^{n_i}}
=\operatorname{kpInfiniteBlockModulus}(p).
$$
Here $\Delta_Q$ is Mathlib's modular character, the factor by which right translation pushes forward left Haar measure. This identifies the character used in the normalization of infinite block induction.

`kpInfiniteLeviRadical` is the homeomorphism $M\times U\to Q$ given by multiplication. It is obtained by inversion and reversal of the block decomposition in `Blocks`. The group law in these coordinates is
$$
(m,u)(m',u')=(mm', (m')^{-1}um' u').
$$
As in the real parabolic Haar calculation of `RealParabolicHaar`, this makes left translation a translation of the Levi variable together with a left translation of the radical variable depending on the Levi coordinate. The skew product measure lemma proves that the product of left Haar measures gives left Haar measure on $Q$.

`kpInfiniteLevi_modularCharacter` combines the product modular character formula with `kpInfiniteGL_modularCharacter` on each block. Consequently right translation preserves the Levi measure. On the radical, right translation by $u'$ preserves `kpInfiniteRadicalHaar`. Conjugation by $(m')^{-1}$ contributes the displayed factor by `kpInfiniteRadicalHaar_map`, since inversion reverses the reciprocal in the pushforward formula. Mapping the product measure and taking its Haar scalar gives the claimed modular character.
