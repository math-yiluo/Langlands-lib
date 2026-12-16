# A unitary extension fixing the smooth Whittaker line

`Langlands.Endoscopy.Real.whittakerNormalizedExtension` proves
[`WhittakerNormalizedExtensionStatement`](WhittakerNormalizedExtensionStatement.md).
Let $\pi$ be the given irreducible unitary Hilbert representation of $G$.
Write $E^\infty$ for its smooth vectors and $\ell$ for the nonzero functional
spanning the continuous $(N,\chi)$-Whittaker functionals on $E^\infty$.
Fix $v_0\in E^\infty$ with $\ell(v_0)\ne 0$.

## Normalizing one component

For $b\in A$, write $\theta=\varphi(b)$. Stability gives a unitary operator
$U$ with $U\pi(g)=\pi(\theta(g))U$. Both $\theta$ and its inverse are smooth,
since $\theta^{-1}=\varphi(b^{-1})$. By
[`Langlands.Archimedean.whittakerAutomorphism`](../../Representation/Archimedean/WhittakerAutomorphismProof.md),
$U$ induces an equivalence $T$ of $E^\infty$. Since $\theta$ preserves the
given subgroup and character, $\ell\circ T$ is again a Whittaker functional
continuous for the derivative seminorms. Thus $\ell\circ T=c\ell$ by the
spanning hypothesis. Evaluation at $T^{-1}v_0$ gives $c\ne 0$.

The lemma `WhittakerNormalization.normalize` takes $S_b=c^{-1}U$. This
operator still implements $\theta$, and $c^{-1}Tv$ is a smooth vector
representing $S_bv$ with functional value $\ell(v)$. Suppose a bounded
operator $V$ implements the same automorphism and takes smooth vectors
to smooth vectors with the same functional values. Then $U^{-1}V$ commutes
with every $\pi(g)$. The Hilbert space form of Schur's lemma,
[`Langlands.Archimedean.exists_eq_scalar_of_unitary_commute`](../../Representation/Archimedean/UnitaryCommutant.md),
gives $V=dU$. The smooth vector representing $Vv_0$ equals $dTv_0$ by
equality of their underlying Hilbert vectors. Consequently
$$
\ell(v_0)=\ell(dTv_0)=dc\,\ell(v_0).
$$
Cancellation gives $d=c^{-1}$, so $V=S_b$ on the entire Hilbert space.
The argument only evaluates $\ell$ on smooth vectors.

## The action and its norm

The identity implements $\varphi(1)$ and fixes $\ell$. The composite
$S_bS_d$ implements $\varphi(bd)$ and fixes $\ell$, by applying the
smooth-vector property first for $d$ and then for $b$. Uniqueness therefore
gives $S_1=1$ and $S_{bd}=S_bS_d$. The intertwining equation now yields
$$
W(g,b)W(h,d)=\pi(g)S_b\pi(h)S_d
            =\pi(g\varphi(b)(h))S_{bd}=W(g\varphi(b)(h),bd)
$$
for $W(g,b)=\pi(g)S_b$. This action restricts to $\pi$. Each $S_b$ is
bounded and $A$ is discrete, so $(b,x)\mapsto S_bx$ is jointly continuous
by continuity on each slice. Composing with the coordinate projections and
the jointly continuous action of $\pi$ gives joint continuity of $W$.

For fixed $b$ the normalization gives $\|S_bx\|=r\|x\|$ with $r=|c^{-1}|$.
The lemma `WhittakerNormalization.isometry` iterates this equality to obtain
$\|S_{b^n}x\|=r^n\|x\|$. Taking $n$ to be the order of $b$ and $x\ne 0$
gives $r^n=1$. Finiteness of $A$ ensures $n>0$, so injectivity of the
$n$th power on nonnegative reals gives $r=1$. Complex linearity and norm
preservation give preservation of inner products, first for $S_b$ and then
for $W(g,b)$ by unitarity of $\pi(g)$.

## Recognizing a character twist

The operators $W(1,b)=S_b$ fix every Whittaker functional by the spanning
hypothesis. Let $P$ be any action by bounded operators extending $\pi$.
By [`boundedExtensionTwist`](BoundedExtensionTwistProof.md) there is a
character $\delta$ with $P(g,b)=\delta(b)W(g,b)$. If $P$ acts on $\ell$
by $\varepsilon$, its smooth image of $v_0$ under $(1,b)$ equals $\delta(b)$
times the corresponding smooth image for $W$. Applying $\ell$ gives
$\varepsilon(b)\ell(v_0)=\delta(b)\ell(v_0)$, hence equality of the characters.
Conversely, if $P(g,b)=\varepsilon(b)W(g,b)$, multiplying the smooth image
of each $v$ under $W(1,b)$ by $\varepsilon(b)$ supplies the smooth vector
and the functional identity required by `ActsOnWhittakerLine`.

## Relation to the real character formula

Kaletha and Mezo, §4.6, pp. 28–29, construct the Whittaker extension just
before Theorem 4.6.3 (`kaletha-mezo-2605-06922-v1-pdf`, arXiv:2605.06922v1,
SHA-256 `30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
Their direction $\pi\circ\theta^{-1}\to\pi$ gives the equation for $U$ above.
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, Appendix E.1, pp. 195–196,
use an invariant representative of the Whittaker datum and allow an arbitrary
extension in (ECR), item (5) (`agikms-2410-13504-v3-pdf`, arXiv:2410.13504v3,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The proof here assumes stability and the one-dimensional Whittaker space.
Computing the character for the Duflo extension and establishing the endoscopic
character identity are separate problems.
