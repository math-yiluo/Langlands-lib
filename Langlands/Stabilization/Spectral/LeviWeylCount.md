# Rational normalizers and semistandard Levi subgroups

`LeviWeylCountStatement` states the counting result needed to compare two index sets. Let $T$ be the maximal split torus in the root presentation of an inducing parabolic, $N=N_G(T)(F)$ and $C=Z_G(T)(F)$. Write $L=M(F)$ for the subgroup `standardLeviPoints` in this presentation. The equality of subgroup functors in `ParabolicRootPresentationData.IsCompatible.levi_eq` identifies this standard Levi with the embedded Levi.

* `ambientOrder` is $|W_0^G|=|N/C|$.
* `internalOrder` is $|W_0^M|=[N\cap L:C]$.
* `orbitSize` is $[N:N\cap N_{G(F)}(L)]$, the number of distinct conjugates of $L$ under $N$.
* `normalizerOrder` is $w(M)=|N_{G(F)}(L)/L|$, computed with the diagonal adelic images used in `ProperLevi.Torsor`.

`CoversConjugates` asks that every rational conjugate of $L$ containing $C$ be obtained by conjugation by an element of $N$. The second assertion is
\[
  |W_0^G|=\operatorname{orbitSize}(M)\,|W_0^M|\,w(M).
\]
The geometric reason for both assertions is rational conjugacy of maximal split tori inside the Levi. In particular, a rational point normalizing the Levi can be multiplied by a Levi point to normalize $T$. This identifies the quotient of $N\cap N_{G(F)}(L)$ by $N\cap L$ with the rational normalizer quotient. The statement includes the comparison with the diagonal realization of that quotient. This module does not prove the assertions.

## Normalizations

Arthur, *The Endoscopic Classification of Representations*, §3.1, (3.1.1), p. 124 (`arthur-2013-endoscopic-classification`), sums over the Levi subgroups containing the fixed minimal Levi. The ordinary weight per Levi and regular Weyl element is
\[
 |W_0^M|\,|W_0^G|^{-1}\,|\det(w-1\mid\mathfrak a_M/\mathfrak a_G)|^{-1}.
\]
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1, p. 1205 (`moeglin-waldspurger-2016-twisted-stabilization-2`), take one representative per rational conjugacy class. Multiplying Arthur's weight by the orbit size gives $w(M)^{-1}$ times the same inverse absolute determinant. This explains the reciprocal Weyl factor in `LeviDatum.coefficient`, correcting the factor $w(M)$ printed on p. 1205. The abstract orbit formula is `sum_semistandard_weight` in `Langlands.TraceFormula.TwistedDiscrete.ProperLevi.Weight`.
