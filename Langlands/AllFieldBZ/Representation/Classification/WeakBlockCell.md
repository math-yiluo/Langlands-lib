# Volume of a block scalar cell

Write $G=\mathrm{GL}_n(F)$, $q:G\to G/Z(G)$ and $P=MN$ for a standard upper parabolic of block shape $B$. Suppose a compact open subgroup $K$ has the block Iwahori factorization used in `HasBlockIwahoriFactorization_allFieldBZ`. For a weakly contracting block scalar $a$ with matrix $g$, `WeakBlock.volume` gives

$$
\mu(q(KgK))=\delta_P(g)^{-1}\mu(q(K))
$$

for every Borel Haar measure on the quotient. Here $\delta_P$ denotes the explicit `leviModulus` evaluated on the tuple of scalar blocks. Lean embeds the real inverse in `ENNReal`.

The proof first identifies the closed normalizer character on the ambient unipotent subgroup with the explicit modulus on the Levi. It transports the conjugation automorphism through `unipotentRadicalAmbientEquiv` by `haarChar_eq_of_conjugacy`. The pushforward formula `glBlockModulusHaar` and uniqueness of the Haar scaling factor then give the character identity. This is the all-field version of the argument in `Langlands.BaseChange.RegularElementaryIwahoriContraction`.

`factor` extracts the lower, diagonal and upper factors of an element of $K$. The block scalar commutes with the Levi by `scalar_comm`, so the upper and lower conjugation conditions give `weak`, the abstract weak Iwahori contraction. Now `closedNormalizerCharacter_mul_iwahoriIndex` identifies the index with the inverse modulus. In `measure_centralCell` the remaining requirements follow from injectivity of the ambient three-factor product and the inclusion of all scalar matrices in the Levi. This last inclusion accounts for passage to the full central quotient.
