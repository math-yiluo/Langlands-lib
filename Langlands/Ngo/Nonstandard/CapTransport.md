# Specialization of equivariant cap endomorphisms

The proof of Proposition 7.7.4 in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, pp. 129–131, first uses Lemma 7.4.11 on the open of a
larger support. After restriction to the strict local base, Lemma 7.7.5
splits off a constant Tate subspace. The proof then applies intermediate
extension and takes a stalk. Here the effect of the latter operations is
expressed on endomorphisms.

## The transport hypothesis

Over a field $F$, let $M$ be a module over $\bigwedge W$ carrying a
representation $\rho$ of the local group $\Gamma$. Let $N$ be a module
over $\bigwedge V$ and $i:V\to W$ a linear map. `HasCapTransport ρ i N`
asks for a unital ring homomorphism
\[
 T:\operatorname{End}_\Gamma(M)\to\operatorname{End}_F(N)
\]
sending the cap by $i(v)$ to the cap by $v$ for each $v$. In particular
the former caps must commute with the local group. The intended $M$ is
the sum of the generic stalks in all perverse degrees, with grading
forgotten for the endomorphism ring. The intended $N$ is the corresponding
sum in a fixed ordinary stalk degree at the smaller support. Constructing
this map and identifying the cap actions are geometric inputs.

## Transfer of freeness

`invariant_retraction` projects along a stable complement of a pointwise
fixed injective image and inverts $i$ on its range. The resulting
retraction $p$ is invariant since the group preserves the kernel and
acts trivially on the image of $i$.

`HasCapTransport.free_of_presentation` uses an equivariant free
presentation of $M$ and such a $p$. Assume $V,N$ are finite dimensional.
For a basis $b$ of $V$, pull its coordinate forms back by $p$. The
[contractions](CapContraction.md) $D_j$ for these forms commute with
$\Gamma$. For the cap $L_k$ by $i(b_k)$ they satisfy
$D_j L_k+L_k D_j=\delta_{jk}1$. Applying $T$ preserves this relation.
Now `Langlands.Algebra.exteriorContraction` gives freeness of $N$ over
$\bigwedge V$. This argument only needs preservation of zero, one,
addition and multiplication.

`HasCapTransport.free_of_monodromy` obtains the presentation from
`Langlands.Algebra.exteriorMonodromy` when $W$ is finite dimensional,
$M$ is free, its invariant graded pieces are semisimple, and the
exterior generators act equivariantly in degree $-1$. These hypotheses
use the group of the larger open. Restricting along a homomorphism from
$\Gamma$ retains equivariance of the presentation. The fixed image and
stable complement are required only for $\Gamma$.
