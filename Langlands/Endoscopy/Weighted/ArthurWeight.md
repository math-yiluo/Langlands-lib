# Arthur’s relative weight in valuation and logarithmic units

In `Langlands.Endoscopy.Weighted`, `arthurWeight μ y` is

$$
 v_μ(y)=μ\bigl(\operatorname{conv}\{y_i:i\in I\}\bigr).
$$

Here $I$ is finite, $V$ is a finite-dimensional normed real space with its Borel
sets, and $μ$ is a specified additive Haar measure on $V$. The volume is real
(`Measure.real`). A finite hull is compact by `Set.Finite.isCompact_convexHull`,
so there is no infinite mass to convert. The empty family has weight zero.
For the relative weight take $V=\mathfrak a_M^G$ and $i=P$ running through the
rational parabolics with Levi $M$. The vertex is the projection of **minus**
$H_P(x)$. Repeated vertices are harmless. The volume is taken in all of $V$,
even when the vertices lie in a proper affine subspace.

## Two normalization statements

`WeightTransportStatement` takes a linear equivalence $e:V\to W$ of such
spaces, additive Haar measures satisfying $ν=c\,e_*μ$ for $c>0$, a positive
real $r$, and $t\in W$. With $d=\dim_{\mathbb R}V$ it states

$$
 v_ν\big((t+r e(y_i))_i\big)=c r^d v_μ(y).
$$

This is the consequence of affine transport of convex hulls, translation
invariance and the Haar dilation law `Measure.addHaar_smul_of_nonneg`.
The pushforward already accounts for the change of coordinates. For example,
if $e$ doubles a real coordinate while both measures are Lebesgue, $c=2$.
Taking $c=1$ means transporting the measure along $e$.

`LocalHeightWeightStatement` uses a nonarchimedean local field $F$ of residue
cardinality $q$, a group scheme $M/F$, and the real dual
$A=\operatorname{Hom}_{\mathbb Z}(X_F^*(M),\mathbb R)$. For $m\in M(F)$,
`valuationHeight M m` is the negative of `Plancherel.rationalCharacterValuation`
composed with the integer inclusion into the reals. The first assertion is

$$
 \log |χ(m)|_F = H_{\log}(m)(χ)=(\log q) H_v(m)(χ),
 \qquad H_v(m)(χ)=-\operatorname{val}_F(χ(m)).
$$

Here $H_{\log}(m)$ is `(Endoscopy.localHeight M m).toAdd`. The absolute value
is `LocalField.residueNormalizedAbsoluteValue`. The comparison follows from
`exp_localHeight`, `localHeight_apply` and
`Plancherel.rationalNormLogarithm_eq_intValuation`. For the second assertion
supply the same measure comparison as above, linear maps $π:A\to V$ and
$π':A\to W$ with $π'h=e(πh)$ for **every** $h$, and a family $m_i\in M(F)$.
Then the vertices $y_i=π(-H_v(m_i))$ and $y'_i=π'(-H_{\log}(m_i))$ satisfy

$$
 y'_i=(\log q)e(y_i),\qquad v_ν(y')=c (\log q)^d v_μ(y).
$$

Linearity and the first assertion give the vertex comparison. Apply the
transport statement with $t=0$ and $r=\log q>0$. Both statements are targets,
without proofs here. They apply to supplied linear maps, including quotient
projections in coordinates. Identifying the relative quotient, checking the
kernel and surjectivity of its projection, obtaining the family $m_P(x)$
from Iwasawa decompositions, and descending the weight to cosets are separate
geometric inputs. No finiteness of the character lattice is needed for the
two algebraic evaluations.

## Checks and sources

The first Lean example specializes the transport statement conditionally to
$e=1$ on $\mathbb R$, $c=2$, $r=\log q$, $q\in\mathbb N$ greater than one,
and the `Bool` family $0,3$. It evaluates the source hull as $[0,3]$ and
obtains $6\log q$ for the translated segment under twice Lebesgue measure.
The second example directly computes dimension zero, total mass three and
weight three on `Fin 0 → ℝ` with three times the empty product of Lebesgue
measures. Its `Unit` family has a single vertex, whose hull fills the space.
Unit weight in this case requires mass one.

* C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
  `halleck-dube-2611-26750-v1`, SHA-256
  `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`,
  §16.1, p. 150, paragraph before Remark 16.2 and that remark. This is the
  intrinsic local height and projected hull in the equal-characteristic
  setting. The additional degree and projection in the global comparison
  of the remark are outside these formulas.
* Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
  co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
  SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.3, p. 17, defining exponential identity for $H_M$. The statements extract
  the local change of units between these conventions, independent of the
  groups or field characteristics used in the applications.
