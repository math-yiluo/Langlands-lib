# An order criterion for trivial restriction to inertia

`InertiaCriterionStatement` is a derived criterion for the inertia step in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Lemma 8.2.4, printed p. 143. It concerns only restrictions of classes defined on the full group. It makes no claim about the vanishing of the entire cohomology group of inertia.

Let $\Gamma$ be a compact topological group with a normal subgroup $I$ and a lift $F$ satisfying `IsFrobeniusLift`. Let $A$ be a commutative group with locally constant orbit maps, and assume $H^1_{\rm lc}(\Gamma,A)$ is finite. Use a Frobenius-equivariant embedding $j:A^I\to T$ containing every periodic point of $\sigma$ and an equivariant surjection $\varphi:T\to P$. Assume all points of $P$ are periodic under $s$, and $d\mapsto d/\sigma^n(d)$ is onto on the kernel for every positive $n$. Then

$$\operatorname{res}_I H^1_{\rm lc}(\Gamma,A)=1
\quad\Longleftrightarrow\quad
|H^1_{\rm lc}(\Gamma,A)|\leq |(P_s)_{\rm tors}|.$$

Here $P_s$ denotes coinvariants, and cardinalities use `Nat.card`. Indeed, torsion twists inject into the finite group on the left of the inequality by choosing lifts of finite cyclic norm one. When the bound holds, the two orders are equal.

For a local torus, the motivation for comparing orders comes from Tate–Nakayama duality in §1.6 (printed pp. 15–16) and the description of local components by inertia coinvariants in Lemmas 3.9.3–4 (printed p. 51). Using these identifications to compute the orders in an application requires additional inputs. The criterion itself is independent of a choice of duality isomorphism.
