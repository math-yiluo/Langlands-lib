# Right translation of relative wave packets

`RelativeSpectralEquivarianceStatement` concerns the isometry in
[the relative spectral transform](AdelicRelativeSpectralTransformStatement.md).
The group is connected reductive over a number field $F$. The quotient is
$[G]=A_G G(F)\backslash G(\mathbb A_F)$ with the canonical quotient measure.

## Data and transform

`RelativeSpectralData` groups the hypotheses on a finite family of associate
standard parabolics. Each `InducingParabolic` carries its root presentation,
Levi and radical, Iwasawa compatibility for the common maximal compact,
compatible Levi Haar measure, full parameter chart and cutoff. Common geometry,
linearity and differential hypotheses are in `InductionData`. The data include
a minimal parabolic contained in each member, compatible split-centre and
relative charts, and the complete indexing of distinct Weyl parameter maps
between each pair. Their relative coordinate maps $\tau$ preserve volume.
`hMop` is the continuation condition `IsImaginaryIntertwiningOperator` on the
standard operators. No intertwining with a given group action is assumed.

For $n_i=\sum_j|T(i,j)|$, the space `Families` is the existing
`relativeSymmetricFamilySpace`. Its $i$-component uses the measure
$n_i^{-1}\kappa\,d\mu_{m_i}$, where $\mu_{m_i}$ is `spectralMeasure`. The
fibres are the completed discrete inducing spaces, including residual data.
The symmetry equates the component at $\tau x$ with the continued operator
applied at the full parameter corresponding to the relative coordinate $x$.

`IsTransform` requires dense span of smooth compact families, the range
`parabolicSpectrum` for each member, and the original packet identity. For
$\Phi_i(x)=\sum_j c_{ij}(x)v_{ij}$ in the restriction model it reads

$$
 (\bar E\Phi)(g)=\sum_i n_i^{-1}\int\sum_j c_{ij}(x)
 E_{ij}(i\,e_{r,i}(x),g)\,\kappa\,d\mu_{m_i}(x)
$$

almost everywhere on $[G]$. It quantifies over all continuations satisfying
the specified meromorphy and agreement with the Eisenstein series in the
regular chamber. These are exactly the conditions used by the relative
transform, with `relativeTransformSum` abbreviating the right side.

## Equivariance

The statement includes existence of the isometry and of the
[imaginary actions](AdelicImaginaryInducedAction.md). For every such isometry
and choice of actions there is a strongly continuous isometric group
representation $A$ on `Families`. For each $y$, $\Phi$ and $i$ its value is

$$
 (A(y)\Phi)_i(x)=I_i(i\,e_{r,i}(x),y)\Phi_i(x)
$$

for $\mu_{m_i}$-almost every $x$. The representation has inverses by the group
law. This asserts preservation of the symmetric space at the level of Hilbert
classes. It requires no stability of compact finiteness under individual
translations. The transform satisfies $\bar E A(y)=R(y)\bar E$, where $R$
is `canonicalL2RightAction`, positive right translation on $[G]$. For every
complex integrable kernel for `Measure.haar` and every vector, both weighted
orbits are Bochner integrable and $\bar E$ carries the first integral to the
second.

## Sources and scope

J. Arthur, *An introduction to the trace formula*, §7, pp. 32–35
(`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, PDF pp. 44–47),
gives the normalized inducing action on p. 33 and the transform in Theorem
7.2(b) with the representation comparison there and below. Arthur uses standard
parabolics over $\mathbb Q$ and the full automorphic quotient. Here the
half modulus is absorbed in the inducing functions and the split central
variable is removed. Mœglin and Waldspurger, *Spectral Decomposition and
Eisenstein Series*, VI.2.1, pp. 259–260
(`moeglin-waldspurger-1995-spectral-decomposition-vi2`, PDF pp. 1–2), use
discrete inducing data with prescribed central character and assume a number
field in (iv). Here no character is fixed on the remaining centre. The precise
relative normalization, quantification over all packet isometries, and strong
integral formulation are derived for the Library model.
