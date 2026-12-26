# Exactness of the two-block pair model in its second block

The module `Langlands.Endoscopy.CoTempered.MixedNormalizedExact` proves that the pair model
`MixedOperators.pairModel` of `Langlands.Endoscopy.CoTempered.MixedNormalized` is exact in its
second block, and draws the consequence for an extension whose inclusion factors through the
pair model.

## Setting

For $0<a$, $0<b$ and $a+b=N$, `MixedOperators.pairModel ha hb h P Q s t` is the normalized
induction to $\mathrm{GL}_N(E)$ of $P|\det|^{s}\boxtimes Q|\det|^{t}$ from the standard upper
block parabolic of shape $(a,b)$, for smooth representations $P$ of $\mathrm{GL}_a(E)$ and $Q$
of $\mathrm{GL}_b(E)$. For an intertwining map $f\colon Q\to Q'$, `MixedOperators.pairMap ha hb h
P f` is the map $P\times Q\to P\times Q'$ at exponents $(0,0)$ induced by the identity of $P$ and
by $f$ (`NormalizedIntertwining.inducedBlockMap`).

In `MixedNormalizedStatement` (AGIKMS Proposition 4.5.2, the inductive step for the normalized
operators) the extension `ext` of `tgt` by `sub` has middle term
$\widehat\pi\times\widehat{\mathcal I}_0$, and its inclusion is an isomorphism `ι` from `sub`
onto $\widehat\pi\times\mathrm{low}$ followed by `pairMap … j₀` for an intertwining map
$j_0\colon\mathrm{low}\to\widehat{\mathcal I}_0$. The last result below identifies the quotient
`tgt` with $\widehat\pi\times Q_2$ for every cokernel $Q_2$ of an injective $j_0$.

## Results

- `MixedOperators.equivOfKerEq q q' hq hq' hker`: two surjective intertwining maps
  $q\colon I\to\pi$ and $q'\colon I\to\pi'$ with the same kernel give an equivalence of
  representations $\pi\simeq\pi'$; `equivOfKerEq_apply` says that it sends $q(y)$ to $q'(y)$.
- `MixedOperators.piTensorMap_pair_exact`: for families of linear maps
  $u_i\colon V_{1,i}\to V_i$ and $w_i\colon V_i\to V_{2,i}$ indexed by `Fin 2`, if $u_0$ and $w_0$
  are bijective, $u_1$ is injective, $w_1$ is surjective and $\operatorname{im}u_1=\ker w_1$,
  then $\bigotimes_i u_i$ is injective, $\bigotimes_i w_i$ is surjective and
  $\operatorname{im}\bigotimes_i u_i=\ker\bigotimes_i w_i$.
- `MixedOperators.normalizedProductInducedMap_exact`: for three families $A_1,A,A_2$ of smooth
  block representations of a block Levi of $\mathrm{GL}_N$ over a $p$-adic field and blockwise
  intertwining maps $f_i\colon A_{1,i}\to A_i$, $g_i\colon A_i\to A_{2,i}$ whose tensor products
  $\bigotimes_i f_i$, $\bigotimes_i g_i$ form a short exact sequence, the normalized product
  inductions $i(f)$, $i(g)$ (`normalizedProductInducedMap`) form a short exact sequence.
- `MixedOperators.inducedBlockMap_exact`: the same for `NormalizedIntertwining.inducedBlockMap`
  at a common parameter $s$, where the block maps are first twisted by $|\det|^{s_i}$.
- `MixedOperators.pairMap_exact`: if $f\colon Q_1\to Q$ is injective, $g\colon Q\to Q_2$ is
  surjective and $\operatorname{im}f=\ker g$, then `pairMap … P f` is injective, `pairMap … P g`
  is surjective and the image of the first is the kernel of the second:
  $0\to P\times Q_1\to P\times Q\to P\times Q_2\to 0$ is exact.
- `MixedOperators.exists_equiv_pairModel`: let $f,g$ be as in `pairMap_exact`, let `ext` be a
  `MixedTransition.Extension` of $\pi$ by $\delta$ with middle term $P\times Q$ (exponents
  $(0,0)$), and let $\iota\colon\delta\simeq P\times Q_1$ be an equivalence with
  $\mathrm{ext}.j(x)=\mathrm{pairMap}\,f\,(\iota x)$ for all $x$. Then there is an equivalence
  $e\colon\pi\simeq P\times Q_2$ with $e(\mathrm{ext}.q(y))=\mathrm{pairMap}\,g\,(y)$ for all $y$.

## Proof

1. `equivOfKerEq` composes the inverse of the first isomorphism theorem for $q$
   (`LinearMap.quotKerEquivOfSurjective`), the identification of the two quotients by equal
   submodules (`Submodule.quotEquivOfEq`) and the first isomorphism theorem for $q'$. It
   commutes with the group action because every element of $\pi$ is some $q(y)$ and $q$, $q'$
   are intertwining.
2. `piTensorMap_pair_exact` splits the two-factor tensor products into binary ones
   (`Aubert.BinaryProductExactness.pairSplit`, compatible with tensor products of maps by
   `pairSplit_map`), absorbs the bijections $u_0$, $w_0$ into the identifications, and reduces
   to exactness of $V_0\otimes(-)$ for complex vector spaces
   (`Aubert.BinaryProductExactness.lTensor_exact`), transported back by
   `Aubert.BinaryProductExactness.exact_of_equiv`. The compatibility of the identifications with
   the maps is checked on pure tensors.
3. `normalizedProductInducedMap_exact` is exactness of normalized parabolic induction
   (`Parabolic.normalizedInductionExactness`) applied to the external tensor products
   $\bigotimes_i f_i$, $\bigotimes_i g_i$ of the block maps (`FiniteTensor.externalMap`), which
   are smooth by `FiniteTensor.isSmooth_external`; the linear maps underlying these external
   products are $\bigotimes_i f_i$ and $\bigotimes_i g_i$.
4. `inducedBlockMap_exact` applies step 3 to the twisted blocks
   `NormalizedIntertwining.twistedBlocks T B π s`: by definition `inducedBlockMap a s` is the
   normalized product induction of the twisted maps, and twisting by a character does not change
   the underlying linear maps.
5. `pairMap_exact` unfolds `pairMap` to `inducedBlockMap` at $s=(0,0)$ and applies step 4; the
   hypothesis on tensor products is step 2 with $u_0=w_0=\mathrm{id}_P$, $u_1=f$, $w_1=g$.
6. For `exists_equiv_pairModel`, the kernel of $\mathrm{ext}.q$ is the image of $\mathrm{ext}.j$
   (the exactness of the extension), which equals the image of `pairMap … P f` because $\iota$ is
   bijective and $\mathrm{ext}.j=\mathrm{pairMap}\,f\circ\iota$; by step 5 this is the kernel of
   `pairMap … P g`. Both $\mathrm{ext}.q$ and `pairMap … P g` are surjective (the latter by step
   5), so step 1 gives $e$.
