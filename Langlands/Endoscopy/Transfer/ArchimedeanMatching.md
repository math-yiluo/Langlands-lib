# Matching on real and complex points

`Langlands.Endoscopy.Transfer.Archimedean.MatchingStatement` uses the raw integrals and smooth test spaces of [Archimedean](Archimedean.md). The hypotheses on the Lie groups and the field are as there, with affine group schemes of finite type. `SimultaneousTransfer.NormData` and `Auxiliary` supply the geometric norm chart $N$ and the extension $C\to J\xrightarrow{\pi} H$. The twists on $G,H,J$ are $\alpha,\theta,\varphi$.

## Which equations are imposed

For every strongly regular $\delta$ on $J$ whose projection is strongly regular relative to $G$ (`N.rows E`), take a finite transversal $R$ for the rational twisted classes of strongly regular $p$ in $G(F)$ related to $\pi(\delta)$ and a finite transversal $T$ for the rational classes in the geometric class of $\delta$ upstairs. See [MatchingRows](../SimultaneousTransfer/MatchingRows.md) for the definitions of `locus`, `Representatives`, `Pairs` and `extend`. For $b$ valued in $\mathbb C^\times$ on related pairs write $b_0$ for its extension by zero. `FactorLaw` requires

$$
b_0(\epsilon,x^{-1}p\alpha(x))=\chi(c)^{-1}\omega(x)b_0(\delta,p)
$$

when $\epsilon$ is geometrically conjugate to $c\delta$ and $c\in C(F)$. This is the covariance needed to use a factor in the comparison. It does not characterize the absolute transfer factor.

Set $|a|_F=\|a\|^{[F:\mathbb R]}$. Write $D_\alpha(p)$ for the determinant of $1-\operatorname{Ad}(p)\,d\alpha$ on the Lie algebra modulo its fixed subspace, using `adjointDifferential` and `movingDet`. Define $D_\varphi(\delta)$ likewise on $J$. Let $d=|N.\mathrm{det}|_F$ be the absolute determinant of $1-\alpha^*$ on the moving quotient of the pinned torus Lie algebra in [GeometricNorm](../SimultaneousTransfer/GeometricNorm.md). `sourceRoot` and `targetRoot` use

$$
 A(p)=\sqrt{|D_\alpha(p)|_F/d},\qquad B(\delta)=\sqrt{|D_\varphi(\delta)|_F}.
$$

`Matches` requires `CompatibleMeasures`, existence of both finite transversals in each row, and the identity for every choice of $R,T$

$$
 SO_{\delta,T}(g)=\sum_{p\in R} b_0(\delta,p)\frac{A(p)}{B(\delta)} O_p^{\alpha,\omega}(f).
$$

The coefficient is `rawFactor` and the sum is `transferSum`. If the rational locus is empty the stable integral must vanish. In the ordinary identity-twist case the moving torus quotient for the pinned identity is zero-dimensional and $d=1$.

## Transport through the extension

`CompatibleMeasures` requires transport under rational conjugation on the source and `StableData.Coherent` upstairs. It also requires a single Haar measure $dc$ on $C(F)$ for all related pairs. Write $I_p,I_\delta$ for the full rational stabilizers. `LocalTransfer` chooses $t,x,y$ in the geometric norm chart witnessing the relation of this pair. It uses an open partial homeomorphism $e$ from $C(F)\times I_p$ to $I_\delta$ at the identities. It must satisfy $e(c,h)=c\,e(1,h)$ on its domain. If $xhx^{-1}$ is the image of $s$ in the pinned torus coordinates, the same coordinates on the target give

$$
 y\,\pi(e(c,h))\,y^{-1}=\xi(s).
$$

Here the Lean condition includes existence of such $s$ at every point of the domain. The map sends the restriction of $d^{-1}(dc\times di_p)$ to the restriction of $di_\delta$ on its open image. Only the local transport is used, so a finite kernel of the torus norm does not multiply the measure by its order.

## Statement and sources

The statement asserts the existence of finite transversals for all the source rows and for every regular stable class upstairs, and strict positivity of both normalizing roots. Under `FactorLaw` and `CompatibleMeasures` it asserts that each side of the matching equation is independent of its transversal. Then, for any single choice of transversals throughout, matching is equivalent to

$$
 B(\delta) SO_{\delta,T}(g)=\sum_{p\in R} b_0(\delta,p) A(p) O_p^{\alpha,\omega}(f)
$$

in all rows. This comparison concerns individual tests. Existence of a matching test requires further information about the datum and factor.

The real formulas are from Shelstad, *On geometric transfer in real twisted endoscopy*, §2, pp. 1924–1925 and §5, pp. 1936–1938. In §5 the source determinant omits the torus moving under the pinned twist. The quotient by $d$ expresses this omission using the full moving determinant. Section 11, pp. 1977–1978, uses the inverse determinant on transported top forms and the decomposition by the auxiliary central Lie algebra. The local product measure condition is our formulation of that convention in the geometric norm chart. The use of `RCLike` with real Lie groups extends these formulas to complex points. The finite-transversal and independence clauses express the finiteness and class invariance in the Library's orbit notation.
