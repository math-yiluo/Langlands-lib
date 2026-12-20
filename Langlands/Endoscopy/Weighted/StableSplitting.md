# Stable splitting by inversion

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), gives the ordinary formula
(16.2.2) and stable formula (16.2.3). This module derives the stable
formula from ordinary splitting on the relevant root subsystems and the
fixed-centre conditions below. Stable subtraction is that of Definition
16.5 (p. 152), implemented by the coroot tower.

`StableRows` uses a finite Levi poset with Euclidean flats and a finite
coroot system. Each Levi $A$ has a root cut and a reference fixed centre.
For each ambient $L$ there is a family of nodes $R$ containing the
initial Levi roots, closed under proper elliptic children. Whenever
$d_M^L(A,B)\ne0$ and both cuts are present at such a node, their fixed
centres must have product the fixed Levi centre and intersection of finite
index over the fixed centre $Z_R$. Presence means finite index of the
reference subgroup in the centre of the cut.

`Ordinary` assumes the ordinary formula in these coordinates at the
admitted nodes. Write $J_V(R)$ for its input and $S_V(R)$ for the result
of stable subtraction. A subscript $A$ on either function means evaluation
at the cut $R\cap A$, extended by zero when absent. For the partition
$V=V_1\sqcup V_2$, `stable` proves

$$ S_V(R)=\sum_{A,B}d_M^L(A,B)
    [Z_{R\cap A}\cap Z_{R\cap B}:Z_R]^{-1}
    S_{V_1,A}(R) S_{V_2,B}(R). $$

The proof reconstructs the proposed right hand side by the full elliptic
sum. `EndoscopicLifts.expand_sum` moves the expansion past the finite Levi
sums. For each nonzero determinant `LeviFace.reconstruct_term` changes
the corrected term into a product of ordinary inputs. The assumed ordinary
formula gives $J_V(R)$, so uniqueness of inversion on the specified family
proves the result.

If the initial node at each $L$ is its own face, the root sets increase
with the Levi order and their reference groups are their actual fixed
centres, then `splitsOn` gives `SplitsOn` with `LeviSpaces.e`. Indeed
nonzero determinant forces $A,B\le L$, so both cuts are the specified
faces themselves. The proof retains the zero terms in the finite sum.
