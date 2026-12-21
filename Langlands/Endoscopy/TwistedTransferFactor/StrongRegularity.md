# Strong regularity of a norm

`Langlands.Endoscopy.TwistedTransferFactor.StrongRegularityStatement` states the Weyl criterion for strong regularity of a torus point and the implication from strong $G$-regularity to strong regularity in the endoscopic group in Kottwitz–Shelstad (KS) Lemma 3.3.C(2), in geometric norm coordinates.

## Weyl criterion

Let $H$ be connected reductive over an algebraically closed field $K$ of characteristic zero, and let $T$ be a split maximal torus. For $t\in T(K)$, suppose that every element of the normalizer of $T(K)$ in $H(K)$ commuting with $t$ lies in $T(K)$. Then
\[
 Z_{H(K)}(t)=T(K).
\]
Thus testing the stabilizer in the Weyl group detects the full centralizer, including its components. This is the implication used contrapositively in the last paragraph of the proof of Lemma 3.3.C. The criterion here uses groups of points over $K$.

## Application to twisted conjugacy

Use the [norm relation](Norm.md) of a [geometric chart](../SimultaneousTransfer/GeometricNorm.md) satisfying `WeylCompatibility`. If the image of the target class of $\gamma_H$ contains a strongly $\theta$-regular point, then $\gamma_H$ is semisimple with commutative full stabilizer for the target twist $\beta$. Here the chart has origin $e'$ with $\operatorname{Int}(e')\beta=1$, so translating by $e'^{-1}$ converts that target conjugation to ordinary conjugation. For $\beta=1$ and $e'=1$ this is precisely the strong regularity assertion for $\gamma_H$ in $H$. All points are geometric and the assertion requires no rational representative of the source class.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §3.3 pp. 28–29, strong regularity definitions and Lemma 3.3.C(2), especially the deduction of a nontrivial Weyl stabilizer from failure of strong regularity.
