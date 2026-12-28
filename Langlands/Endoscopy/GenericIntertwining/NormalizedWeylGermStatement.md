# Regular values of normalized Weyl operators on unramified twists

`NormalizedWeylGermStatement` connects the compact picture of `SameLeviFamily.IsNormalizedValue` to evaluations of `Lift.normalizedOperator` on the whole group. It is a derived local form of the regularity assertion in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, immediately before Proposition 1.7.2. The factorization used here is that of §A.6. The same-Levi regularity input in the classical case comes from Arthur, *The Endoscopic Classification of Representations*, Proposition 2.3.1, or its unitary analogue.

## Statement

Let $x$ lift a Weyl element from $D$ to $E$ and write $Q=x^{-1}E x$ for `x.pullback`. Both $D$ and $Q$ belong to a set $S$ of parabolic decompositions with Levi $M=D.M$. Suppose $G=Q.P\,K$ for a subgroup $K$. Write $\sigma_s=\pi\otimes q^{-\langle s,H\rangle}$ for `unramifiedTwist π H q s`, with $s\in\mathbb C^\iota$ and $\iota$ finite. Lean uses the exponential with `Real.log q`. Let $J_s$ be same-Levi operators for $\sigma_s$ and $r_s$ scalar factors for the ordered pairs of decompositions.

Call $s$ regular if a same-Levi normalized value exists on $S$ in the sense of `IsNormalizedValue`. This requires a family holomorphic in the compact picture at $s$ that agrees locally on a dense open set with $r^{-1}J$. Fix a regular $s_0$ and a scalar $\kappa$ analytic there. Given a family $f_s$ of sections for $D$ constant on $K$ as $s$ varies, a point $g\in G$ and a linear form $\ell$ on the representation space, put

$$
T_s(R)=\ell\big((\kappa(s)L(\widetilde x) R_{Q\mid D} f_s)(g)\big).
$$

There is a complex function $F$ analytic at $s_0$ with the following two properties.

* On an open set whose closure contains a neighbourhood of $s_0$, $F(s)=T_s(r_s^{-1}J_s)$.
* For all sufficiently close regular $s$, including $s_0$, $F(s)=T_s(\operatorname{normalizedValue}(s))$.

In particular, given regularity along the imaginary axis, the chosen values there locally come from analytic functions. The neighbourhood can depend on $f$, $g$ and $\ell$. The statement requires existence of the same-Levi normalized value at the base point and analyticity of the Weyl scalar there. It supplies neither of these inputs. No assertion is made about the default zero in `normalizedValue` where existence fails.

The reason the compact picture suffices is that an Iwasawa decomposition of $\widetilde x^{-1}g$ reduces evaluation of a flat output section to an exponential times a fixed vector. Continuity and agreement on overlapping dense open sets then identify the analytic continuation with independently chosen regular values.
