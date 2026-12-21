# One endoscopic contribution to a level expansion

`HeckeTermStatement` isolates the inner sum of Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 141–143, (3.3.7). This is the calculation used both in subtracting proper data in Lemma 3.3.1(a) and in adding all data in part (b). The factor $\iota(G,G')$ is applied only in the outer sum.

Let `X` denote the ambient group, `Y` the auxiliary group for one datum, and $S$ an admissible level containing `X.V`. Assume the unramified lifting condition `Lifts` and the transfer hypotheses `AtLevel S` of `HeckeMatching`, including the spherical fundamental lemma. These are Endoscopy inputs. Closure under the ambient spherical action is required explicitly and is available from a level eigenexpansion of the trace formula. Suppose the auxiliary distribution $L$ has a `StableExpansion`, with level components $P$ and global components $A$.

Every label $b$ in the support of $P_S(g)$ has a unique matching family $a$ on the ambient group with the prescribed image on global classes. Indeed the central double cosets in the prescribed subgroup act on $g$ by the auxiliary character. This accounts for the local central condition in `Lifts` even though global compatibility only prescribes agreement almost everywhere. The Satake identity and separation of classes determine the local images. Almost everywhere the central extension in `HeckeTransfer` supplies the same image, explaining why the resulting family is compatible.

The second conclusion is existence and uniqueness of a linear expansion $R$ on the ambient level with all five properties in `HeckeMatching.Term`.

* If $f$ and $g$ match at that level, $R(f)(a)$ is the sum of $P_S(g)(b)$ over all $b$ related to $a$ outside $S$.
* For any matching $g$ in the full auxiliary space, the components of $R(f)$ sum to $L(g)$. Regrouping them by global class gives $A(g)$ pushed forward by the global map on compatible classes.
* At each fixed Hecke bound the support of $R$ is uniformly finite. Every component transforms by the corresponding ambient spherical character for all spherical tests away from $S$.

The construction uses a matching representative at level $S$. Stability of the level components makes the sum independent of the representative, and linearity of the orbital maps permits addition and scalar multiplication of representatives. Uniform transfer of Hecke bounds controls the support. For a single double coset the fundamental lemma transports convolution to the auxiliary group, where the Satake identity gives the ambient eigenvalue. Products and linear combinations give the entire multiplier assertion. Stability of the global components allows one to replace the level representative by any matching test in the global formulas.
