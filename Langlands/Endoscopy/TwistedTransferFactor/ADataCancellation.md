# Cancellation of the change of twisted a-data

`ADataCancellationStatement` asserts that when the ratio of two choices of twisted $a$-data is special, the improved first factor and the second factor change by the same multiplier. It gives existence and uniqueness of the second product for each choice and invariance of both corrected quotients, with $\chi$-data fixed.

Let $F$ be a nonarchimedean local field of characteristic zero and $G$ connected reductive. Use two splitting frames $X,Y$ with the same twisted pinning and torus inclusion, possibly different conjugators and absolute data $a,a'$. Assume the two [improved first terms](CanonicalFirst.md) are represented by $z,z'$ at the same dual point $s$. Take a geometric point $t$ rational modulo the twist, with [regular root values](RootFamily.md) in the first frame. The [pullbacks](FrameNorm.md) of $A,A'$ on the full restricted set $R$ give $a,a'$ in their respective frames.

The hypothesis on $b=A'/A$ is $b(2x)=b(x)$ for $x,2x\in R$. It holds in particular for two special choices by `IsSpecial.div`. With $\chi$-data on the indivisible roots, let $P,P'$ be the products specified by `IsSecond` for these frames and their data. Write $I=z.\mathrm{value}$, $II=P.\mathrm{deltaII}$, with $I',II'$ denoting the values after the change. Then

$$
\frac{I'}{I}=\frac{II'}{II},\qquad
\frac{I'}{II'}=\frac{I}{II},\qquad
\frac{II'}{I'}=\frac{II}{I}.
$$

The last two quotients are the contributions of the first two terms for $\Delta_D$ and $\Delta'$ respectively. This is the change (4.6.2) of Kottwitz–Shelstad with the improved splitting invariant and corrected signs. The special ratio permits cancellation of the signs on R2 and R3 in the [first variation](FirstVariation.md), leaving the multiplier of the [second variation](SecondVariation.md). The statement concerns this change of auxiliary data only.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 (1.3.10) p. 16, §4.3 Lemma 4.3.A pp. 36–37 and §4.6 pp. 47–48, change (4.6.2) and formula (4.6.4).
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §3.4 pp. 7–8, Lemma 3.4.1 and formula (3.4.1), and §§5.3–5.4 pp. 13–14, including (5.4.1).
