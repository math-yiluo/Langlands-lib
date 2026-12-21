# Extracting the unsigned local term from a restricted trace comparison

`LateExtractionStatement` isolates a linear calculation in Arthur, *The Endoscopic Classification of Representations*, §7.4, pp. 418–424, (7.4.7)–(7.4.16), and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §8.4, pp. 238–241, (8.4.1)–(8.4.10). It also sums the resulting Fourier coefficients to get the unsigned local term. This last step is useful for a packet already given with its occurrences and pairings.

## Normalizations

Fix a number field, an arithmetic automorphism and a nonempty finite set `s` of distinct blocks from `GlobalPacket.Blocks`. These include the unitary cuspidal classes fixed by conjugate duality and their Arthur lengths. For a family `k`, use the finite group $X$ from `Late.components s k`. It is the whole common component quotient for odd special orthogonal and unitary groups. For the two orthogonal dual groups it is the image of the determinant kernel in that quotient. This uses the connected presentation in the even orthogonal case. The character $\epsilon$ restricts `PairFactors.Signs.epsilon` to $X$. The coefficient $m$ is the determinant orbit count `s.evenOrbitCount` for the even orthogonal row, and one otherwise. It is distinct from the index of the identity component of the local group of points.

## Inputs and results

`Late.Slice` records functions of a distinguished test $f$ and an auxiliary test $t$. In the intended comparison these are product tests in a fixed Hecke fibre, with the auxiliary level fixed. The family $\theta_j(t)$ must be common to both expansions and linearly independent on the auxiliary tests. With the component variable shifted by the distinguished Arthur element, `Compared` is the equality

$$
 \sum_j M_j(f)\theta_j(t)+P(f,t)
 =\frac m{|X|}\sum_{y\in X}\epsilon(y)D_y(f)\sum_j A_j(y)\theta_j(t).
$$

Here `main` gives $M$, `proper` gives $P$, `distinguished` gives $D$, and `auxiliary` gives $A$. Both coefficient vectors have finite support at each argument. No common finite support over all $f$ is needed. Assume the proper contribution vanishes. For every character $\xi$ of $X$, `Prescribed` requires an auxiliary index $j_\xi$ for which $A_{j_\xi}(y)=\epsilon(y)^{-1}\xi(y)$. Relative to the inverse character in Arthur (7.4.13)–(7.4.14) and Mok (8.4.8), the dual variable has been reindexed by inversion.

The conclusions are

$$
 M_{j_\xi}(f)=\frac m{|X|}\sum_{y\in X}\xi(y)D_y(f),\qquad
 \sum_\xi M_{j_\xi}(f)=m D_0(f).
$$

The equality at the chosen auxiliary index concerns its aggregate coefficient. In the source application one uses the positive-sign auxiliary choices, the trivial character away from the distinguished sets and the multiplicity-one assertion at the auxiliary real places. The calculation here assumes that coefficient identity. It does not infer isolation of other spectral terms from tests on a single packet.

## Scope

The test spaces and the two coefficient expansions are inputs. To apply the calculation one must supply the globalization and the restricted stable evaluation (Arthur Lemma 7.3.2 and the smaller endoscopic terms, or Mok (8.4.1) and (8.4.2)), justify proper-term vanishing, auxiliary separation and finiteness, and identify the local term with the required normalization and embedding. In particular this statement does not assert that arbitrary blocks satisfy the global group conditions or that arbitrary tests implement transfer. The calculation keeps the orbit factor throughout. It proves no integrality after division by that factor and no spectral exhaustion formula.
