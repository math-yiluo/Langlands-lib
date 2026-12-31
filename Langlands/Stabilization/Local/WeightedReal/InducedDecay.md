# Smooth induced traces, uniform decay and the height distribution

`InducedDecayStatement` combines the compact-picture construction and the
estimates needed for a summand of the descent in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 468–471.
The twisted trace and Fourier conventions also refer to Waldspurger,
*La formule des traces locale tordue*, §§2.7 and 6.4. This is a derived
criterion. The analytic chamber maps, their estimates and the control of
infinitesimal characters are inputs.

## Common picture

Fix a real reductive group, a parabolic pair, a topological twisted space
with base point \(δ\), a unitary character \(ω_0\), and a left Haar measure
\(μ\) on the group. The index \(t\) ranges over any family of admissible
unitary zero-Levi representations \(σ_t\) with finite-length Harish-Chandra
modules. For a root set \(Φ\) and Levi space \(a\), let the complex split
exponent \(ν_t(y)\) vary real analytically on \(a^*\). Assume
`CompatibleInductionTwist` for every \(t,y\) with coefficient isometry
\(V_t\). Take a finite-dimensional Euclidean space \(A\) and an affine slice
\(ξ_t(v)=x_{0,t}+x(v)\) with common linear part. Require
\(η_t(v)=ν_t(ξ_t(v))\) to be purely imaginary.

On the compact picture at zero, the inductions \(π'_{t,v}\) at \(η_t(v)\)
admit twisted actions with a single isometry \(T_t\) at \(δ\) for each \(t\).
It sends compact covariant sections to sections whose extensions satisfy
\(f'(\operatorname{Ad}(δ)g)=ω_0(g)^{-1}V_t f(g)\) at the indicated exponent.
The compact-finite spaces at zero are semisimple with canonical finite-dimensional
isotypic blocks, and their projections extend to continuous maps \(ℓ_{t,i}\).
For a fixed adapted basis the shifted compact Casimir acts on the smooth
vectors from block \(i\) at zero by a scalar \(c_{t,i}\ge 1\).

## Estimates

Take a subset of roots restricting nontrivially to \(a\), opposite pairs
of scalar factors for these roots for each \(t\), and unitary chamber maps
on the blocks. Require `RankOneTransitions` and real analyticity on each
vector for each chamber. Write \(M_{t,v,i}\) for `continuedWeight` at
\(ξ_t(v)\) with these data, including at singular parameters. Assume the
following uniform estimates for a nonnegative size \(m(t)\).

* The inducing multiplicity of each compact type is at most \(C_t\) times
  its dimension. For a common natural number \(n\),
  \(\|M_{t,v,i}\|\le L(t,v)c_{t,i}^n\) with \(L\ge 0\) and
  \(L(t,v)\max(C_t,0)\le a_0(1+m(t)+\|v\|)^d\) for fixed \(a_0,d\).
* Each induced Harish-Chandra module has a specified scalar infinitesimal
  character with parameter \(Λ(t,v)\) for one split Cartan of the complex
  Lie algebra. For one complex seminorm \(q\) on its dual and \(b>0\),
  \(1+m(t)+\|v\|\le b(1+q(Λ(t,v)))\).

Then there are closed weights \(W_{t,v}\) defined on all compact-finite
vectors whose graphs consist exactly of pairs \((y,z)\) satisfying
\(ℓ_{t,i}z=M_{t,v,i}ℓ_{t,i}y\) for every \(i\). For every smooth compact
test in the chart \(g\mapsto gδ\) the composition
\[
  W_{t,v}\left(\int_G f(g)π'_{t,v}(g)\,dμ(g)\right)T_t
\]
is everywhere defined and trace class. Its trace \(φ_{t,v}(f)\) is a
continuous linear functional of \(f\) in `testTopology` and continuous in
\(v\) for each test. For every natural \(k\) there are continuous seminorms
\(α,β\) on this test space such that, writing \(j(v)=φ_{t,v}(f)\),
\[
 |j(v)|(1+m(t))^k(1+\|v\|)^k\le α(f),\qquad
 (1+m(t))^k\int_A |j(v)|\,dv\le β(f).
\]
Here \(j\) is integrable. With Euclidean volumes on both sides,
\(F_f(X)=\int_A j(v)e^{-2πi\langle v,X\rangle}\,dv\) also satisfies
\((1+m(t))^k|F_f(X)|\le β(f)\) uniformly in \(X\).

## Height shifts

Fix \(t\) and assume a constant base chamber map on each block. Use heights
\(h+o,p_0+o\) as in `InducedLocalizationStatement`, with \(h\) additive,
vanishing on the zero group, \(h+o\) smooth and \(p_0\) linear. Require
\(p_0Y_0(y)=h(\exp y)\) and
\(η_t(v+u)(y)-η_t(v)(y)=2πi\langle u,Y_0(y)\rangle\) on the split part.
For each root require \(x(u)(α|_a)=\langle u,q_0(α)\rangle\) with
\(p_0q_0(α)=0\), using the inner product identification for the restricted root.

Then `SpectralModulation` and `HasHeightCharacter` hold. In particular the
coefficient is smooth, has projected support in the height image of the test
support and localizes under smooth height cutoffs. At fixed \(X\) it extends
uniquely and continuously to almost compact tests, with smooth dependence on
\(X\). For integrable \(b'\) on \(A\), the bilinear pairing integrates
\(j(v)\widehat{b'}(-v)\) and the pairing against \(\overline{b'}\) integrates
\(j(v)\overline{\widehat{b'}(v)}\), with the positive sign in `heightHat`.

The derivation uses `InducedAnalyticStatement` for the compact-finite
traces, `InducedBlocksStatement` for the fixed Sobolev power and
`WeightedDecayStatement` for the passage to smooth tests. The graph
equations permit the application of `InducedLocalizationStatement`.
