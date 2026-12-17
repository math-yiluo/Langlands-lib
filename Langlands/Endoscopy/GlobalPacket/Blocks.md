# Elliptic GL sums and the even orthogonal determinant index

The declarations are in `Langlands.Endoscopy.GlobalPacket`. Let $E$ be a number field, with `CompactSpace (AdeleQuotient E)` as in the cuspidal realization API. For an automorphism $c$ of $E$, `FixedClass c m` is the subtype of irreducible cuspidal automorphic isomorphism classes of rank $m$ (rank index $m-1$) for which

* the underlying operator class admits a positive invariant form (`IsUnitarizable`), and
* the class realizes the contragredient of its arithmetic pullback by $c$.

Use $c=1$ over the ground field for Arthur and the nonidentity automorphism of a quadratic extension $E/F$ for Mok. The construction works for any $c$ because the [graded data](../Parameter/GlobalGL.md) `fixedData` only retain classes satisfying the indicated relation. The identity involution on this subtype encodes the restriction of $\mu\mapsto(\mu^c)^\vee$ to its fixed points. No global Langlands group enters.

`Blocks c` is a nonempty finite set of such classes paired with their positive Arthur lengths. Forgetting the absence of repetitions gives the multiset `s.sum`. Distinct lengths may occur over the same cusp. The proof of `elliptic` uses the finite set's no-duplicates condition and the identity on the fixed part. Mapping that identity over the multiset proves `selfDual`. For a supplied local GL correspondence on these classes, `localBlock` preserves the original index. `localBlock_sum` forgets indices after localization by the multiset attachment identity, so several global indices mapping to the same local block contribute with multiplicity. `dual_loc` applies `Compatible.dualSums` and rewrites the dual sum by `selfDual`. It works with one family at a nonsplit place or opposite families at a split place.

## Components

For $i\in I=$ `s.Index`, write $N_i=m_i d_i$ with $d_i$ the Arthur length. In `s.family` every index is its own isomorphism class. The [occurrence presentations](../Packet/Occurrence.md) now use $A=\mathbf F_2^I$, $z=(1)_i$ and $D(x)=\sum_i N_i x_i$. The relation space for isomorphic pairs is zero since the only generators are $e_i+e_i$. `det_z` computes $D(z)=\deg(s)\bmod 2$ by summing over the attached finite set.

For discrete parameters of the indicated group the presentations specialize as follows.

| Group | Presentation on `s.family` | Block description |
| --- | --- | --- |
| Odd special orthogonal | `Full` | $A/\langle z\rangle$ with every $N_i$ even |
| Symplectic | `Sp` | $\ker D$, identified with `Full` by `spComparison` when $D(z)=1$ |
| Even special orthogonal | `SOEven hz` | $\ker D/\langle z\rangle$ for `hz` witnessing $D(z)=0$ |
| Unitary | `Full` | $A/\langle z\rangle$ |

These are the finite presentations using the sign action on each discrete block. The common scalar sign is divided out when central in the dual group. In odd standard orthogonal dimension it has determinant $-1$. The GL input alone makes no assertion of membership for a fixed classical group. That application requires the correct type for each block (including the sign $(-1)^{d_i-1}$), the standard degree and the determinant character in the orthogonal dual case, or the prescribed $\kappa(-1)^{N-1}$ parity for the unitary image with its chosen embedding. The construction neither proves the seed classification nor identifies a matrix centralizer with this presentation.

## Even orbit coefficient

For the full even orthogonal action the two determinant classes of conjugators differ by a stabilizer precisely up to the determinant image of the full sign centralizer. In fact, two conjugators give the same special orthogonal orbit exactly when one is the product of a special orthogonal element, the other conjugator and a centralizing element. The sign $-1$ on block $i$ contributes $(-1)^{N_i}$. This motivates `evenOrbitCount`, the cardinality of $\mathbf F_2/\operatorname{im} D$ **before** restricting to determinant-one signs. `EvenOrbitStatement` asks for this index to be two when all block degrees are even and one otherwise, for every even-degree self-dual elliptic GL sum. The finite assertion applies even independently of the group image condition. This file states it without proving it.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations*, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, §1.4 pp. 26–28 (1.4.1)–(1.4.2), pp. 33–36 (1.4.7)–(1.4.9), §1.5 p. 46 after (1.5.5).
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §2.3 pp. 15–19 (2.3.2)–(2.3.3) and localization, §2.4 pp. 26–27 (2.4.9)–(2.4.14).
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, §1.5 pp. 20–21 for the local presentation adapted here to the global sign centralizer.
