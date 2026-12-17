# Galois cohomology and torsion classes of loop points

`Langlands.Ngo.Counting.UnramifiedComparisonStatement` gives a group-theoretic form of the comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, pp. 143–144. It relates `Endoscopy.StableOrbit.LocallyConstantH1` to the torsion in `GroupTheory.TwistCoinvariants`. The latter is the target of geometric Frobenius evaluation in `ProfiniteCohomology.TwistEvaluationStatement`.

Take a compact topological group $\Gamma$, a normal subgroup $I$, and a lift $F$ as in `IsFrobeniusLift`. The commutative $\Gamma$-group $A$ has locally constant orbit maps. `TrivialOnInertia I A` requires that each locally constant cocycle on $\Gamma$ become a coboundary when restricted to $I$. Write $U=A^I$ and let $\rho$ be induced by $F$. Assume

* $j:U\hookrightarrow T$ intertwines $\rho$ and $\sigma$ and contains every periodic point of $\sigma$ in its image.
* $\varphi:T\twoheadrightarrow P$ intertwines $\sigma$ and $s$. All elements of $P$ are periodic, and $d\mapsto d/\sigma^n(d)$ is onto on $\ker\varphi$ for every $n>0$.

Then there is a unique group isomorphism
\[
 e:H^1_{\mathrm{lc}}(\Gamma,A)\longrightarrow (P/(1-s)P)_{\mathrm{tors}}
\]
satisfying `IsFrobeniusComparison`. For any locally constant left cocycle $z$ choose $b$ with $z(i)=b/(i\cdot b)$ on $I$. The value of $e$ on its class is the class of $\varphi(j(a))$ where $a=b^{-1}z(F)(F\cdot b)$. Normality makes $a$ inertia invariant. Two such unramified representatives differ by a coboundary from $U$, so give the same class. Finite cyclic norms detect both the image and the kernel, as expressed in `CyclicCocycleStatement` and `LoopNormStatement`.

For the local application $A$ models the separable points of $J_a$ and $T$ its loop points over Laurent series with algebraically closed residue field. Only the inertia invariants of $A$ are mapped into $T$. The statement neither imposes a discrete continuous Galois action on the full completion nor establishes the inertia and integral Lang hypotheses for a given model. The identification with the residue-field cohomology through Frobenius evaluation is a separate step.
