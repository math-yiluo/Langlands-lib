# Topology and integrality of completed coordinates

Let \(F\) be a nonarchimedean local field of characteristic zero, \(\breve{\mathcal O}\) the
completed maximal unramified integers `Integers F`, assumed here to be a discrete valuation
ring, \(\breve F\) its fraction field with the discrete valuation \(v\)
(`frobeniusCompletionValuation F`) and the topology of \(v\) (`frobeniusCompletionTopology F`),
and \(F\to\breve F\) the map `completedBaseFieldMap F`. Let \(D\) be an
`UnramifiedSimilitudeDatum F n` with cyclic unramified étale algebra \(L\) and extended
coefficient algebra \(M_L=\prod_w B_w\), a finite product of local fields with the product
topology, with coefficient conjugation \(y\mapsto\bar y\). Let \(P\) be a
`FieldCompletedCoordinates D` (module
`Langlands.BaseChange.Unitary.SimilitudeFieldCompletedCoordinates`): ring maps
\(\Psi_r:M_L\to\breve F\), \(r=0,\dots,k\), that restrict to \(F\to\breve F\) on the scalars
\(F\subset L\subset M_L\) and that, together with \(y\mapsto\Psi_r(\bar y)\), are jointly
injective.

In R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60
(1986), §1, printed pp. 240–244 (`kottwitz-1986-base-change-unit-elements`), groups over \(F\)
and over the unramified extension are realised as fixed points in a group over \(\breve F\),
and their topologies and maximal compact subgroups are read off there. This file gives the
coefficient part of that dictionary for the maps \(\Psi_r\): the map
\[
\Theta:M_L\to\prod_{r=0}^{k}\breve F\times\breve F,\qquad
y\mapsto\bigl(\Psi_r(y),\Psi_r(\bar y)\bigr)_r
\]
is a closed topological embedding, and \(y\) is integral in every factor \(B_w\) exactly when
all entries of \(\Theta(y)\) lie in \(\breve{\mathcal O}\).

## Statements

About \(\breve F\), for \(\breve{\mathcal O}\) a discrete valuation ring:

- `frobeniusCompletion_hasBasis_nhds`: the balls \(\{y: v(y-x)<\gamma\}\), for nonzero
  \(\gamma\) in the value monoid `ℤᵐ⁰` of \(v\) (multiplicative integers with zero), form a
  neighbourhood basis of \(x\).
- `frobeniusCompletion_isOpen_valuation_lt`: every set \(\{x: v(x)<\gamma\}\) is open.
- `frobeniusCompletionValuation_le_one_of_hasCompactPowers`: if all powers of \(z\) lie in one
  compact set (`HasCompactPowers`), then \(v(z)\le 1\).
- `frobeniusCompletion_eq_zero_of_tendsto`: if \(c=a_m b_m\) for all \(m\), with
  \(v(a_m)\le1\) and \(b_m\to0\), then \(c=0\).

About the extended coefficients of \(D\):

- `UnramifiedSimilitudeDatum.upperBaseAlgebra`: the \(F\)-algebra structure on \(M_L\) through
  \(F\to L\to M_L\) (`D.upper.scalar`).
- `continuous_upperBaseScalar`: the map \(F\to M_L\) is continuous.
- `continuousSMul_upper`: scalar multiplication \(F\times M_L\to M_L\) is continuous.
- `finiteDimensional_upper`: \(M_L\) is finite-dimensional over \(F\).

About \(P\), for \(\breve{\mathcal O}\) a discrete valuation ring where the topology enters:

- `FieldCompletedCoordinates.pairMap`: the ring map \(\Theta\) above, with `pairMap_apply`.
- `pairMap_injective`: \(\Theta\) is injective.
- `pairMap_baseScalar`: \(\Theta(a)=(a,a)_r\) for \(a\in F\), with \(F\) mapped to \(M_L\)
  through \(L\) and to \(\breve F\) by `completedBaseFieldMap F`.
- `isClosedEmbedding_pairMap`: \(\Theta\) is a closed embedding.
- `continuous_coord`, `continuous_coord_conj`: \(\Psi_r\) and \(y\mapsto\Psi_r(\bar y)\) are
  continuous.
- `forall_mem_integers_iff`: for \(y\in M_L\), every component \(y_w\) lies in the integers of
  \(B_w\) if and only if, for every \(r\), both \(\Psi_r(y)\) and \(\Psi_r(\bar y)\) lie in the
  image of \(\breve{\mathcal O}\).

## Proofs

`frobeniusCompletion_hasBasis_nhds` compares \(v\) with the canonical valuation of the
valuative relation `frobeniusCompletionValuativeRel F` (defined by \(v\)), whose balls form a
neighbourhood basis since the topology is valuative
(`frobeniusCompletion_isValuativeTopology`); both valuations are surjective onto their value
groups and define the same order, so the two families of balls refine each other. For the
openness of \(\{v<\gamma\}\), a point \(x\) of it has the ball \(\{v(y-x)<\gamma\}\) inside it
by the ultrametric inequality.

For `frobeniusCompletionValuation_le_one_of_hasCompactPowers`, the open sets
\(U_m=\{v<\exp m\}\), \(m\in\mathbb N\), increase and cover \(\breve F\), so the compact set
containing the powers of \(z\) lies in one \(U_M\). If \(v(z)>1\) then
\(v(z)=\exp(\ell)\) with \(\ell\ge1\), and \(v(z^M)=\exp(M\ell)\ge\exp M\), contradicting
\(z^M\in U_M\). For `frobeniusCompletion_eq_zero_of_tendsto`, if \(c\ne0\) then eventually
\(v(b_m)<v(c)\), while \(v(c)=v(a_m)v(b_m)\le v(b_m)\).

`continuous_upperBaseScalar` composes the continuity of the component maps \(F\to B_i\) of
\(L\) (`UnramifiedEtaleCoordinates.continuous_componentAlgebraMap`) with that of the closed
embedding `D.upper.scalar`; `continuousSMul_upper` follows since multiplication on \(M_L\) is
continuous. For `finiteDimensional_upper`, an element \(\alpha\in M\) of the base coefficient
algebra with \(\bar\alpha\ne\alpha\) (`exists_coefficientConjugation_ne`) gives the
\(F\)-linear map \(L\times L\to M_L\), \((x_0,x_1)\mapsto x_0+x_1\alpha\), which is surjective
(`exists_upper_decomposition`); \(L\times L\) is finite-dimensional over \(F\).

`pairMap_injective` is the clause `eq_zero` of \(P\). `pairMap_baseScalar` uses
`coord_baseScalar` and that conjugation fixes the scalars (`upper_conj_scalar`). Hence
\(\Theta\) is \(F\)-linear for the \(F\)-algebra structures `upperBaseAlgebra` on \(M_L\) and
`completedBaseFieldMap F` on \(\breve F\). Scalar multiplication by \(F\) on \(\breve F\) is
continuous since `completedBaseFieldMap F` is continuous
(`isEmbedding_completedBaseFieldMap`), \(\breve F\) is a Hausdorff topological ring for its
valuative topology, and \(F\) is a complete nontrivially normed field for the norm
`localNormedField F`, whose topology is the given one. `isClosedEmbedding_pairMap` is then
Mathlib's `LinearMap.isClosedEmbedding_of_injective`: an injective linear map from a
finite-dimensional Hausdorff topological vector space over a complete nontrivially normed field
to a Hausdorff topological vector space is a closed embedding. The continuity statements are
its consequences.

`forall_mem_integers_iff`, forward direction: an element of a local field is integral exactly
when its powers lie in a compact set (`HasCompactPowers.iff_mem_integers`), so an integral
\(y\) has compact powers in \(M_L\) (`HasCompactPowers.pi_iff`); applying the continuous
ring map \(\Theta\) and projecting, so do \(\Psi_r(y)\) and \(\Psi_r(\bar y)\), which therefore
have valuation at most one and lie in the image of \(\breve{\mathcal O}\)
(`frobeniusCompletionValuation_le_one`). Backward direction: suppose all entries of
\(\Theta(y)\) are integral but \(y_w\) is not integral for some \(w\). Then \(u=y_w^{-1}\) has
valuation less than one, so \(u^m\to0\) in \(B_w\)
(`Langlands.LocalField.valuation_lt_one_iff_tendsto_pow`). With \(e\in M_L\) the idempotent
that is \(1\) at \(w\) and \(0\) elsewhere and \(z_m\in M_L\) the element that is \(u^m\) at
\(w\) and \(0\) elsewhere, \(e=y^m z_m\) for all \(m\) and \(z_m\to0\). For each continuous
ring map \(\varphi\) among \(\Psi_r\) and \(y\mapsto\Psi_r(\bar y)\),
\(\varphi(e)=\varphi(y)^m\varphi(z_m)\) with \(v(\varphi(y)^m)\le1\) and
\(\varphi(z_m)\to0\), so \(\varphi(e)=0\) by `frobeniusCompletion_eq_zero_of_tendsto`. Then
\(e=0\) by `eq_zero`, contradicting \(e_w=1\).
