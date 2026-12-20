# Extraction on the negative cuspidal line

This is a derived step for the use of Lemma 7.1.3 in §7.6 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 121–122 and 135–136. It explains how an embedding of GL heads can detect a string of classical Jacquet constituents. The negative exponent attached to length $e$ is $x+y=(1-e)/2$, where $y$ is integral.

Fix the remaining inducing data. Write $G_n$ for the group after adding GL rank $n$ and $I_n(Y)$ for induction with those data from a representation $Y$ of $\mathrm{GL}_n$. `Line` takes the object assignments $I_n$, preservation of embeddings and finite length, and the inclusion from induction in stages

$$
 I_{d+n}(A\times Y)\hookrightarrow A\rtimes I_n(Y),
 \qquad A=\rho|\det|^{x+y},\quad d=\operatorname{rank}(\rho).
$$

The right side uses the normalized induction of `Cut` with its specified Levi coordinates. The classical classes have names in $U$. Up to a rank bound $b$, `Line.Reads` requires finite length of the transported normalized Jacquet module of an irreducible $\pi$ and identifies the coefficient of $[C]$ in the single derivative $N_e[\pi]$ with the multiplicity of $A\boxtimes C$ there, for allowed lengths $e\ge 2$. The formula only concerns the indicated exponents.

`Line.rel b a z` means that $z$ names an irreducible subrepresentation of $I_n(Y)$ for a representative $Y$ of the GL Langlands head labelled by $a$, with $n\le b$. `Reads.extract` proves that a highest left derivative from $a$ to $a'$ of order $k$ supplies a class $z'$ related to $a'$ with nonzero coefficient in $N_e^k[z]$.

* `Reads.step` composes an embedding with the inclusion from induction in stages. Normalized Frobenius reciprocity and `InducedMap.residual_count` give a simple $C$ embedded in $I_n(Y)$ with positive Jacquet multiplicity. Finite length of $Y$ suffices here, so $Y$ can be the whole remaining ordered product.
* `Reads.power` iterates the step. The ordered GL product has finite length by `powerProduct_hasFiniteLength`. At each step the extracted class occurs with coefficient at least one. Splitting off that basis element and applying the remaining operator preserves its contribution because coefficients are natural numbers. For $k=0$ the original class suffices.
* `Reads.extract` chooses a head class of $a'$ and uses `MixedPoints.Highest` with the given head class of $a$. The relation `LDrel` supplies the rank equality and an embedding in $A^k\times D$ with $D$ representing the chosen class. Transport across the isomorphism of the two representatives of the original head and preservation of embeddings reduce the assertion to `Reads.power`.

Thus the only multiplicity formula used as input is for a single derivative. Constructing the inducing data for particular packet members, checking the single derivative formula, and proving upper bounds for the classical derivatives are separate issues.
