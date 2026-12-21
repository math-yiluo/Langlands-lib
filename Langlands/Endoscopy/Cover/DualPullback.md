# A pullback model for the dual extension

Take discrete abelian groups $A,Z$, a surjection $d:A\to Z$, a locally compact Hausdorff abelian group $S$, and a homomorphism $L:\ker d\to\operatorname{Hom}_{\mathrm{cts}}(S,S^1)$. Write $A^\vee$ for the Pontryagin dual. `dualPullback` is the subgroup

$$P=\{(s,\lambda)\in S\times A^\vee \mid \lambda(k)=L(k)(s)\text{ for all }k\in\ker d\}$$

with the subspace topology. `dualEvaluation` at $a\in A$ sends $(s,\lambda)$ to $\lambda(a)$. The maps in `dualPullbackExtension` are

$$Z^\vee \xrightarrow{\kappa\mapsto(1,\kappa\circ d)}P\xrightarrow{(s,\lambda)\mapsto s}S.$$

Surjectivity of $d$ makes the first map injective. A character over $1$ kills $\ker d$, so it factors through $d$ by `MonoidHom.liftOfSurjective`. Every $s$ lifts by extending $k\mapsto L(k)(s)$ from $\ker d$ to $A$ with `Langlands.Group.UnitaryCharacterExtension.exists_circle_extension`.

`DualPullbackStatement` asserts local compactness of $P$ and topological short exactness. For $a\in A$, a continuous complex character $\psi$ on $P$ restricts to evaluation at $d(a)$ on $Z^\vee$ if and only if there is a unique continuous complex character $\chi$ on $S$ with

$$\psi(s,\lambda)=\lambda(a)\chi(s).$$

Circle values here use the standard inclusion into $\mathbb C^\times$.

## Origin

This is a general construction for the dualization in T. Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, §2.2, (2.2.1) and Proposition 2.2.2, p. 13. In the intended application $d$ records the **negative** cochain differential, $S$ is the group of rational points of a torus and $L$ is the ordinary unitary character correspondence on cocycles. One can impose compatibility before dividing by coboundaries, since every element of $\ker L$ is then killed by $\lambda$. The discrete topology on $A$ here allows all algebraic circle characters in the ambient product. Only those satisfying the evaluation equations belong to $P$.

Source `kaletha-covers-2209-14357-v2`, SHA-256 `0af7344c026fe891dba6789fccf2cdbd1dfa71a114f0bba1009a42f9290764c1`.
