# Compatible Fourier kernels for nonstandard triples

The theorem `Langlands.Endoscopy.LieKernel.nonstandardExistence` proves
[`NonstandardExistenceStatement`](NonstandardExistence.md).
Fix a [Levi triple](../Nonstandard/Triple.md) $T$ between pinned groups $A,B$ over a
characteristic-zero nonarchimedean local field $F$, two ambient Haar measures $dg,dh$ and a
unitary additive character $\psi$. The theorem gives [kernels](Comparison.md) $P,Q$
with these ambient measures satisfying [`NonstandardCompatible`](Analysis.md).
At every regular point their torus measures correspond under the exponential
(`CartanExponential`) to the self-dual measures `dZ` of the restricted forms.

The theorem [`PairingsProof.nonstandardPairings`](PairingsProof.md) gives
[invariant nonsingular symmetric forms](Pairings.md)
on both Lie algebras that agree on vectors which the same pair of geometric conjugators
moves to corresponding toral points. The lemma
`NonstandardExistenceProof.nonstandardExistence_of_kernelExistence` combines these forms
with [`KernelExistenceStatement`](Existence.md) by the argument below.
The final theorem supplies this premise using [`kernelExistence`](ExistenceProof.md)
at universe zero, the universe of the fields in the statement.

## The kernels

Let $B_1,B_2$ be the forms given by `PairingsProof.nonstandardPairings`. Both groups are connected reductive,
by `IsQuasiSplit.isConnectedReductive` applied to the fields `T.first` and `T.second`. The
theorem `orbitMeasures` (the proof of [`OrbitMeasuresStatement`](OrbitMeasures.md))
then gives two facts for each group. The restricted forms are nondegenerate on every regular
centralizer. For the prescribed ambient measure there is a coherent system of orbit measures
whose torus measures correspond under the exponential to the self-dual measures of the
restricted forms. Applying `KernelExistenceStatement` to $(B_1,dg)$ and $(B_2,dh)$ with these systems
gives coefficient functions $k_A,k_B$. Put $P=(B_1,dg,m_A,k_A)$ and $Q=(B_2,dh,m_B,k_B)$.
Their ambient measures are $dg$ and $dh$ by construction, both satisfy `Kernel.IsKernel`, and
the two `CartanExponential` clauses of the target are the measure property of `orbitMeasures`,
since `P.dZ x` is by definition the self-dual measure of the restriction of $B_1$.

## Compatibility at matched regular points

Let $X$ be a regular toral point, $x$ a rational point of its stable toral class in $A$ and
$y$ one of the class of `T.lieMap X` in $B$.

1. `DiagramLieCoverTorus.mem_iff_vec` gives geometric points $g$ of $A$ and $h$ of $B$ that
   conjugate $x$ to $X$ and $y$ to `T.lieMap X` in toral coordinates (`AtTorus`).
2. `identifiedCentralizers` (the proof of `Nonstandard.IdentifiedCentralizersStatement`)
   gives an $F$-linear equivalence $e$ of the rational centralizers. Under $g$, every
   centralizer direction $V$ goes to some toral point $U$, and $g$ moves $V$ to $U$ exactly
   when $h$ moves $e(V)$ to `T.lieMap U`. Choosing such a $U$ for each $V$ proves
   `T.IdentifiesCentralizers X x y e` with the conjugators $g,h$.
3. `LeviTriple.toralRegular_lieMap` makes `T.lieMap X` regular. Applying `toralReps`
   to $X$ and `T.lieMap X` then gives regularity of $x$ and $y$.
4. For centralizer vectors $v,w$ choose toral points $U,V$ to which $g$ moves them. By step 2,
   $h$ moves $e(v),e(w)$ to `T.lieMap U` and `T.lieMap V`, so the defining property of the
   forms gives $B_2(e v, e w) = B_1(v,w)$. Thus $e$ is an isometry of the restricted forms.
5. [`SelfDualCompatibility.compatibleAt`](SelfDualCompatibility.md) turns this isometry
   into `CompatibleAt P Q x y e`.
   It uses the nondegeneracy of the restricted forms and the two `CartanExponential`
   properties at $x$ and $y$. Its proof shows that an isometry carries one self-dual measure
   to the other.

No identity between the values of the two kernels and no transfer statement is used.

## Origin

The construction follows the measure conventions of J.-L. Waldspurger, *L'endoscopie tordue
n'est pas si tordue*, §1.7 and §3.10, and the Fourier kernels and compatibility of forms of
*Le lemme fondamental implique le transfert* (1997), §1.1 pp. 153–154 and §2.5 p. 162, as
recorded on the [statement page](NonstandardExistence.md).
