# Realization of a localized GL block

`Langlands.Endoscopy.Parameter.GlobalGL.blockRealization` proves [BlockRealizationStatement](GlobalGLStatement.md). Given a rank $m$ local L-class and an Arthur dimension $n>0$, there is a unique class in the enlarged local space of degree $mn$ realizing the prescribed tensor formula for every representative of the L-class. The proof works uniformly at finite and infinite places.

The construction implements the simple tensor in C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, §2.3 p. 15, (2.3.1), with localization on pp. 18–19. It uses the symmetric power convention of [GlobalGL](GlobalGL.md) and the complex Arthur group of §2.2 pp. 14–15. The L-class is supplied as input. As in the localization into $\Psi^+$ on p. 18, no boundedness hypothesis on the Weil image is needed.

## Multiplication of the Arthur matrices

Write $D=n-1$, $L_{a,s}(X)=a_{0s}+a_{1s}X$ and

$$P_{a,j}(X)=L_{a,0}(X)^{D-j} L_{a,1}(X)^j.$$

The entry $A(a)_{ij}$ of `arthurHom n a` is `arthurEntry n a i j`, the coefficient of $X^i$ in $P_{a,j}$. To prove multiplicativity, `homogenize_column` identifies the degree $D$ homogenization of $P_{b,j}$ with

$$(b_{00}V+b_{10}U)^{D-j}(b_{01}V+b_{11}U)^j.$$

Both linear forms have degree one and setting $(U,V)=(X,1)$ recovers $P_{b,j}$. Now substitute $(U,V)=(L_{a,1},L_{a,0})$. Matrix multiplication sends each form $b_{0s}V+b_{1s}U$ to $L_{ab,s}$. Expanding the same homogenization as a sum of monomials $U^rV^{D-r}$ gives

$$P_{ab,j}=\sum_{r=0}^{D} A(b)_{rj}P_{a,r}.$$

Taking coefficients proves $A(ab)=A(a)A(b)$. Since $P_{1,j}=X^j$, the identity maps to the identity. `MonoidHom.toHomUnits` supplies the inverse from the group law. To see algebraicity, `algebraic_arthur` constructs the column polynomial over the polynomial ring in four matrix entries. Taking a coefficient commutes with specializing those variables to the entries of $a$.

## Representation and uniqueness

`blockRep n φ` uses [tensorGL](Tensor.md) to form $\psi(t,a)=\phi(t)\otimes A(a)$. On the Weil group the second factor is the identity, so `semisimple_tensorMatrix` and `continuous_tensorGL` transfer elementwise semisimplicity and continuity from $\phi$. Multiplying the polynomial entries after renaming their variables with `false` for Deligne and `true` for Arthur proves joint algebraicity. At infinity the Deligne argument is immaterial.

If $g$ intertwines two L-representatives, `tensorGL_intertwine` gives the simultaneous intertwiner $g\otimes I_n$. Consequently `blockClass` descends to the L-class, and `tensorFormula_blockRep` gives a witness for each choice of representative. For uniqueness choose one representative of the input. Any realizing class supplies a representative with exactly those entries. Since `finProdFinEquiv` covers all row and column indices, the matrices agree at every argument. The representatives are equal and hence give the same class.
