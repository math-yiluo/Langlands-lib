# Splitting coefficients and removal of places

## Relative spaces

In `Langlands.Endoscopy.Weighted`, `LeviSpaces ι E` realizes a poset of Levis by distinct flats $\mathfrak a_L$ in a Euclidean space $E$. A larger Levi has a smaller flat. The least index is the initial Levi $M$. In the relative setting $E$ can be taken to be the real cocharacter space of the maximal split torus with the induced inner product. The construction needs only the flats, so it also works inside an isometrically identified ambient space. The distinction between global and local flats matters even for one place.

`relative L` is $U_L=\mathfrak a_M\cap\mathfrak a_L^\perp$. For $A,B\le L$, `d L A B` uses [the Euclidean measure factor](../../LinearAlgebra/GMFamilies.md) of the addition map

$$
U_A\oplus U_B\longrightarrow U_L.
$$

In the dimensions required for an isomorphism this is the square root of the Gram determinant of the concatenated orthonormal bases, hence the absolute determinant of addition. For $\mathfrak a_L=\texttt{centralSpace R}$ the expression is `GMFamily.dCoeff R` at the initial flat. `d_ne_zero_iff` uses `GMFamily.measureFactor_ne_zero_iff` to characterize the nonzero terms exactly by $A,B\le L$, $U_A\cap U_B=0$ and $U_A+U_B=U_L$. All other entries are zero, including pairs outside the interval. For a contributing pair `d_mul_volumes` gives, for any bases $u,v$ of the two spaces,

$$
\operatorname{vol}(u,v)=d_M^L(A,B)\operatorname{vol}(u)\operatorname{vol}(v).
$$

The proof applies `gramVolume_sum_eq_measureFactor` with dimensions computed by the sum and intersection formula. Orthogonal pairs have multiplicative volumes, giving coefficient one by cancellation. In particular both $(L,M)$ and $(M,L)$ have coefficient one. For a nonzero term with $A=L$, disjointness forces $U_B=0$. Orthogonal decomposition in $\mathfrak a_M$ recovers $\mathfrak a_B=\mathfrak a_M$, hence $B=M$. This proves `d_triangular`.

For fixed dual centers $Z_L=Z(\widehat L)^\Gamma$ in the same commutative group, `e Z L A B` is

$$
e_M^L(A,B)=\frac{d_M^L(A,B)}{[Z_A\cap Z_B:Z_L]}.
$$

The Lean denominator is `(Z L).relIndex (Z A ⊓ Z B)`. It counts cosets in the intersection when $Z_L$ lies in it. `e_triangular` uses antitonicity to identify the denominator at $(L,M)$ with one. It uses only that a zero numerator gives zero. For application as the stable coefficient one must separately verify finite index for contributing pairs. Lean's index and division both return zero in the infinite-index case. No construction of reductive groups or proof of this finiteness is implicit here.

## Cancellation statement

`PlacePartition` gives two nonempty disjoint sets $V_1,V_2$ of places with union $V$. They can be infinite. The intermediate Levi poset is finite. `SplitsOn P k J` requires for every $L$

$$
J_V^L=\sum_{A,B} k(L,A,B) J_{V_1}^A J_{V_2}^B.
$$

`PeelingStatement` is a common algebraic consequence of two such expansions. For real triangular coefficients $k_1,k_2$ and rational $c$ with $k_1(L,A,B)c(A)c(B)=c(L)k_2(L,A,B)$, assume $J=cS$ at every Levi over both $V$ and $V_2$, and $J_{V_2}^M\ne0$. The conclusion is $J=cS$ at every Levi over $V_1$. The intended induction matches terms with $A<L$ using the coefficient comparison. The only other contributing pair is $(L,M)$, with coefficient one on both sides. At this pair the removed values and the same coefficient comparison allow cancellation of $J_{V_2}^M$.

In the ordinary endoscopic application take $k_1=k_2=d$, $c=1$, and the two functions to be the weighted and endoscopic sides. In the paired application take the two stable coefficients and the paired fixed-coroot index ratios for $c$. The coefficient comparison is then a separate lattice identity. This file states the cancellation implication. The two splitting formulas, their analytic interpretation, the paired ratio identity and the nonvanishing on the removed set are separate inputs.

## Source

C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*, `halleck-dube-2611-26750-v1`, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`. See Definition 5.1 and its continuation on pp. 51–52 for measures, Definition 16.7 and Remark 16.8 on p. 152 for $d$, Definitions 16.9 and 16.12 on p. 153 for sets of places and intermediate Levis, Lemmas 16.14–15 on pp. 154–155 for the three expansions and removal, and Definition 17.15 and Lemmas 17.17–18 on pp. 179–180 for the paired comparison. The formulation with arbitrary triangular coefficients isolates the common finite induction in the two proofs.
