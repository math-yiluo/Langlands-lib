# Naturality of the mixed twisted operator in the second block

`Langlands.Endoscopy.CoTempered.mixedPairNaturality` proves
[`MixedPairNaturalityStatement`](MixedPairInputs.md). Let $f:Q\to Q'$ be an
intertwining map satisfying $f\alpha_Q=\alpha_{Q'}f$. Write $I(f)$ for
`pairMap`, induced by $(1_P,f)$ at exponents $(0,0)$. If $U$ on $P\times Q$
and $U'$ on $P\times Q'$ are [twisted values](MixedPairTwisted.md) with the
same first action $\alpha_P$ and reference pair $(\rho_P,\rho_Q)$, then

$$I(f)U=U'I(f).$$

This is the naturality used to pass between the middle induction, its submodule
and its quotient in the proof of AGIKMS Proposition 4.5.2. The result takes the
two values as hypotheses. It applies to arbitrary intertwining maps satisfying
the action identity, including inclusions and projections. Changing the reference
pair on the submodule is a separate comparison.

## The common normalization

`referenceValue_natural` first treats a permutation $w$ of any list of blocks
and maps $f_i:\pi_i\to\pi'_i$. It compares two rational families. The first
postcomposes the normalized operator for $\pi$ with the induced map of
$(f_{w^{-1}i})_i$. The second precomposes the operator for $\pi'$ with the
induced map of $(f_i)_i$. Each induced map acts on the compact chart by a fixed
tensor map, so `RationalFamily.postcompChart` and `precompChart` preserve the
respective denominators $d,d'$.

Write $X,X'$ for the resulting numerators and $Y,Y'$ for the numerators of the
analogous unnormalized composites, with denominators $u,u'$. These symbols may
all be evaluated at the same parameter, and the operators on the same section.
Both unnormalized families use the given self-dual measure. Hence
[`unnormalized_inducedBlockMap_cross_eq`](../../Representation/NormalizedIntertwining/SubblockUnnormalizedComparison.md)
gives $u'Y=uY'$. The two choices of inversion pair factors for the common
reference blocks give the same normalizing numerator $a$ and denominator $b$
by `IsInversionPairFactors.normalizingFunctions_eq`. The presentation equations
therefore give

$$auX=dbY, \qquad au'X'=d'bY'.$$

Choose an open nonempty inversion chamber above both convergence bounds and
the bound from `IsInversionPairFactors.exists_normalizingNumerator_ne_zero`.
There $auu'\ne0$. Multiplying the first equation by $u'd'$, the identity
$u'Y=uY'$ by $dd'b$, and the second equation by $ud$ gives
$auu'(d'X-dX')=0$. Thus `clearSquare` yields $d'X=dX'$ throughout the chamber.
`RationalFamily.smul_num_eq_of_isOpen` extends the identity to all parameters
by analyticity in the compact chart. At the requested parameter `IsValueAt`
supplies $d,d'\ne0$, so `value_eq_of_cross_eq` gives equality of the two
values. The argument allows $auu'$ to vanish at that parameter.

## The three factors of the twist

`referenceTwisted_natural` uses the factorization $I(e)R\theta^*$ in
`IsReferenceTwistedValue`. Let $g_i$ be the pullback of $f_i$ by the pinned
twist of its block, and let $r_i=g_{\operatorname{rev}(i)}$.

1. Evaluating the two pinned pullbacks at a group element $k$ reduces the
   first square to reversing tensor factors in a section value at $\theta(k)$.
   `PiTensorProduct.map_reindex` moves the tensor map of $f$ past this reversal,
   giving the tensor map of $r$.
2. The operators $R,R'$ use the same reversed, pulled-back reference blocks.
   The preceding comparison applies to $r$, with target maps
   $r_{w^{-1}i}=g_i$ because $w$ undoes reversal. `referenceTo_natural` uses
   `TwistedGL.inducedCast_inducedBlockMap` to carry this identity through the
   target identifications supplied by `IsReferenceNormalizedTo`.
3. For the block equivalences, $f_i e_i=e'_i g_i$ implies the induced square
   by `inducedBlockMap_comp`.

For two blocks the transposition undoes reversal. The first block square is the
identity on the common action, and the second is precisely the hypothesis on $f$.
Composing the three squares at $(0,0)$ proves the result.

The application is in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv 2410.13504v3, §4.5, proof of Proposition 4.5.2, `agikms-2410-13504-v3`,
`2410.13504.tex`, lines 6899–6977, SHA-256
`079265be1b1cce78d8e80a00ea4e9fd1647486b80f26bd938d09a6b9bf850a6b`.
