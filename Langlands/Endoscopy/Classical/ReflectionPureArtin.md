# The pure grade as an Artin factor pair

Work over a nonarchimedean common closure. Let $A$ be a GL Arthur parameter
and put $X=\mathrm{associatedArtinRep}(A)$. Thus $X(b,d)$ evaluates $A$
at $((b,d),D_{\rm Art}(b))$, where $D$ denotes the diagonal of a Weil
norm. The pure parameter $R$ over the base field is `squareL δ X` for a
signed square over the base and `Tower.asaiL n h w hw X` for a quadratic
extension. Both include the Deligne group.

`parameterGamma`, hence `normalizedGamma`, uses `artinFactorPair`.
This pair is the **dual** of the geometric pair. Given coordinates
$e:V\simeq\mathbf C^d$ for $R$, `factorCoords` identifies the space of
this pair with $V^*$ by pulling functionals back along $e$ followed by
the universe lift. Write $B_a$ for the endomorphism of $V$ represented by
$R(a,D_{\rm geom}(a))$, and $T$ for that represented by the upper-root
monodromy of $R$. In these coordinates the actual Weil and nilpotent
actions on a functional $\ell$ are

$$
 (a\ell)(Z)=\ell(B_{a^{-1}}Z),\qquad (N\ell)(Z)=-\ell(TZ).
$$

`factorCoords_weil` and `factorCoords_monodromy` follow by evaluating the
dual action and dual linear map on lifted vectors. In particular the two
diagonals occur in different copies of $\mathrm{SL}_2$.

* `Tower.squareArtinCoords` uses the space $Z^{\mathsf T}=\delta Z$.
  Its Weil formula uses $B_b Z=gZg^{\mathsf T}$ with
  $g=A((b,D_{\rm geom}(b)),D_{\rm Art}(b))$. The signs $1$ and $-1$
  give the symmetric and alternating spaces respectively.
* `Tower.asaiArtinCoords` uses the full square matrix space.
  Here $B_b$ is the two-coset formula of `Unitary.asai` at
  $(b,D_{\rm geom}(b))$, with inducing homomorphism $X$ transported by
  `Tower.project` and sign $-(\mathrm{pinned}\ n).\varepsilon$.

In both cases $TZ=N_X Z+Z N_X^{\mathsf T}$, with $N_X$ the Deligne
monodromy of $X$. Transposing proves that `squareDerivative` preserves the
signed subspace. Injectivity of its inclusion in the tensor square then
converts `squareL_monodromy` to the signed coordinates. The Asai formula
uses `asaiL_monodromy` in the full matrix coordinates. These formulas
apply also when the respective parameter space is zero.

## Source

The choice of pure grade and Artin factors follows Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 p. 25, §2.2 pp. 39–40 and Appendix A.5 pp. 147–148. The coordinate
equivalences and the formulas on duals are derived from the Library's
`associatedArtinRep`, `geometricPair` and `artinFactorPair` conventions.
