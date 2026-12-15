# Changing measures in weighted orbital integrals

## The integral on a left quotient

In `Langlands.Endoscopy.Weighted`, `arthurIntegrand μ Y f` is the product
of the real weight `arthurWeight μ (Y x)`, cast to $\mathbb C$, and the
complex test $f(x)$. Its Bochner integral `arthurIntegral ν μ Y f` takes a
measure on any measurable space $Q$. For $Q=H\backslash G$ it is

$$
 I(ν,μ,Y,f)=\int_{H\backslash G} v_μ(Y(x)) f(x)\,dν(x).
$$

The test and the finite family of projected vertices are given on cosets.
One may choose representatives for the vertices when a change of representative
translates the entire family by one vector. `WeightTransportStatement` with
identity transport and unit factors would then give independence of the weight.
The geometric translation law and descent of the test need separate justification.

For the Lie algebra integral at a regular $X$, take $H=T_X$, the centralizer,
and $f(Hg)=\phi(\operatorname{Ad}(g^{-1})X)$. Multiply the result by the
square-root discriminant outside the integral. Any fixed prefactor passes
through the rescaling. For `TwistedSpace` use `B.centralizer p` and
`B.orbitFunction p φ`, with value $\phi(g^{-1}p g)$, or in the automorphism
chart $\phi(g^{-1}p\theta(g))$. This uses the full stabilizer. A connected
centralizer would require its own measure and quotient comparison.
`TraceFormula.weightedOrbitalIntegral` uses a character trivial on the
ordinary centralizer. Its descended `TraceFormula.weightedOrbitFunction` can
serve as $f$ here when the quotient agrees. The convex hull supplies a
separate real factor.

## The normalization statement

`IntegralNormalizationStatement` takes a locally compact topological group
$G$, a closed subgroup $H$, and Borel measurable spaces on the group,
subgroup and quotient. Both ambient measures are Haar. Both subgroup
measures are right invariant and the first is finite on compact sets and
positive on nonempty open sets. For positive $a,h$ put
$dg'=a\,dg$ and $dh'=h\,dh$. Supply `QuotientIntegration.IsCompatible` for
$(dg,dh,ν)$ and $(dg',dh',ν')$ on the **same** left quotient. In particular
this imposes the Weil formula with integrability for continuous compactly
supported functions, regularity, right invariance and nonzero quotient measures.
The first conclusion is $ν'=(a/h)ν$, as suggested by
`IsCompatible.smul_eq_smul` in `Langlands.Analysis.Local.QuotientCompatibleScaling`.

Use the two finite-dimensional Borel real spaces and linear equivalence
$e:V\to W$ of `WeightTransportStatement`, with $d=\dim_{\mathbb R}V$.
For positive $c,b,r$ let

$$
 μ'=c\,e_*μ,\qquad f'=b f,\qquad Y'_i(x)=t(x)+r\,e(Y_i(x)).
$$

The translation may depend on the coset but is common to all vertices there.
If the original product is integrable against $ν$, the new one is integrable
against $ν'$ and the claimed formula is

$$
 I(ν',μ',Y',f')=\underbrace{(a/h)c b r^d}_{\texttt{normalizationFactor}} I(ν,μ,Y,f).
$$

This follows formally from pointwise weight transport, quotient scaling and
linearity of integration. The definition uses the total Bochner integral,
which returns zero on nonintegrable inputs. The statement explicitly retains
integrability. It gives no convergence theorem for orbital integrals and no
comparison between orbits over different fields.

The first Lean example specializes the statement with $a=b=c=1$, $e=1$,
$t=0$ and $r=\log q$ for $q>1$. It gives $ν'=h^{-1}ν$ and the integral
multiplier $h^{-1}(\log q)^d$. For the local heights use
`LocalHeightWeightStatement` with the same projection on both sides and
$q$ the residue cardinality. Keeping the heights unchanged instead means
$r=1$ and gives $h^{-1}$ alone. The second example directly computes the
unit point weight on `Fin 0 → ℝ` and recovers `B.orbitalIntegral` for the
`Unit` family with the twisted orbit test.

## Cancellation in a finite endoscopic sum

`EndoscopicCancellationStatement` fixes a finite parameter type $S$, complex
coefficients $k_s$, a nonzero real multiplier $A$ for the left side and real
multipliers $B_s$ on the right. It states that

$$
 AJ=\sum_s k_s B_s T_s \quad\Longleftrightarrow\quad J=\sum_s k_s T_s
$$

holds **for all** complex $J$ and families $T$ exactly when $B_s=A$ whenever
$k_s\ne0$. Indeed one can factor out and cancel $A$ under this condition.
Conversely test a single index by taking its indicator for $T$ and $J=k_s$.
For a single numerical identity accidental cancellations are possible.

Apply the criterion to the full product $(a/h)c b r^d$ for each term.
The left side must itself scale by $A$, including any sum over rational
classes. For a recursively defined stable term, its scaling must also be
established through the subtractions. The last Lean example assumes the
criterion and checks that the ambient multipliers may vary when each test
is scaled by the inverse ambient multiplier. It takes $c=1$ and common
$h,q,d$, giving the nonzero common multiplier $(\log q)^d/h$.
For applications this requires verification of the real measure transports,
relative dimensions and stabilizer normalizations, with unchanged coefficients.
No identification of independently chosen torus measures is implicit.

## Sources and scope

* J.-L. Waldspurger, *Endoscopie et changement de caractéristique – intégrales
  orbitales pondérées*, `waldspurger-2009-changement-integrales-ponderees`,
  SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`,
  §5.2 p. 1785 and §8.5 p. 1815. The former gives the left quotient and
  discriminant convention. The latter uses a lattice test with value the
  inverse of the hyperspecial mass, motivating the choice $b=a^{-1}$ when
  starting from mass one.
* C. Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
  `halleck-dube-2611-26750-v1`, SHA-256
  `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`,
  §16.1, Proposition 16.3 p. 150, Definition 16.5 and Theorem 16.6
  (16.1.1) p. 152. These give the ordinary-class terms, stable recursion and
  the shape of the endoscopic sum in the equal-characteristic application.

Both statements are derived normalization targets. This module neither proves
them nor asserts the weighted fundamental lemma.
