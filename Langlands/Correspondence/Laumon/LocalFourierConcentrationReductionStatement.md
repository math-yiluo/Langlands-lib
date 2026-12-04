# Inputs for the support and concentration of the local Fourier transforms

This module states two propositions. All statements use the same universe.

## Global representatives

`LocalFourierRepresentativeStatement` is the passage from local to global of
Laumon (1987), (2.2.2), printed pp. 156–157. Let `k` be a finite field of
characteristic different from `ℓ`, let `φ` be a phase and let `V` be a lisse
`ℓ`-adic sheaf on the punctured trait `η = Spec(endField k)`. The statement
asks for a bounded constructible complex `K` on the affine line `𝔸¹_k` with
`Q̄_ℓ`-coefficients such that

- the Weil realization of `K` is perverse (`WeilComplex.IsCurvePerverse`);
- every cohomology sheaf of `K`, restricted to `𝔾_m`, is lisse;
- `K` represents `V` at the source end of `φ` in the perverse normalization,
  that is, there is a `LocalFourierRepresentative ℓ K V φ`. For the phase
  `(0, ∞′)` (constructor `zeroInfinity`), whose source is finite, this is an
  isomorphism between the restriction of `K` to the whole origin trait `T`
  (along `endTraitToChart k .zero`) and `(j_! V)[1]`. Here `j : η → T` is the
  open immersion of the generic point and `j_!` is extension by zero. For the
  phases `(∞, 0′)` and `(∞, ∞′)` (constructors `infinityZero` and
  `infinityInfinity`) it is an isomorphism between the restriction of `K` to
  the punctured trait at infinity (along `puncturedEndToLine k .infinity`) and
  `V[1]`.

Laumon obtains such a `K` from the canonical extension of Gabber and Katz,
Théorème (2.2.2.2). It is a lisse sheaf `F` on `𝔾_m`, tamely ramified at the
other end, whose restriction to the punctured trait at the source end of `φ`
is `V`. Place `F` in degree `−1` and extend it by zero to `𝔸¹_k`. The result
is perverse and its cohomology is lisse on `𝔾_m`. For `(0, ∞′)` its
restriction to the origin trait is `(j_! V)[1]`, because extension by zero
commutes with restriction and the restriction of `F` to `η` is `V`. For
`(∞, 0′)` and `(∞, ∞′)` the punctured trait at infinity maps into `𝔾_m`, so
the restriction is `V[1]`.

## The reduction

`LocalFourierConcentrationReductionStatement` says that five statements
together imply `LocalFourierConcentrationStatement`, Laumon's Proposition
(2.4.2.2), printed p. 163. Laumon proves the proposition in one line: given
(2.2.2.1) and Lemme (2.4.2.1), it follows from (2.3.2.1)(i), (ii) and
(2.3.3.1)(i), (ii). The five hypotheses are these statements in the form the
Lean target needs.

- `LocalFourierChartComparisonStatement` is Lemme (2.4.2.1). It identifies
  the local vanishing cycles of `φ`, shifted by `[2]`, with the pullback of
  the vanishing cycles of the Fourier kernel of a representative on the
  global chart of `φ`, compatibly with the Galois actions. Every assertion of the
  target is transferred along this identification.
- `FourierFiniteVanishingCyclesStatement` is (2.3.2.1). For every bounded
  constructible complex on `𝔸¹_k`, the global vanishing cycles on the finite
  chart vanish on the affine source open. For a bounded constructible complex
  with perverse Weil realization, their stalk at the point at infinity is
  concentrated in degree `−1`. This serves the phase `(∞, 0′)`, whose target
  is finite.
- `FourierInfinityStationaryPhaseStatement` is (2.3.3.1), for a nontrivial
  character. The kernel of the infinite chart restricts to zero on the
  special fibre. The global vanishing cycles vanish on the open set over
  which the cohomology of the complex is lisse. For a perverse complex, their
  stalks at the points over the target point are concentrated in degree
  `−1`. This serves the two phases whose target is infinite.
- `AdicNearbyVanishingStalkStatement` gives, for a chart of finite type over
  the arithmetic trait, a system of vanishing-cycle morphisms. On the
  vanishing cycles of every bounded constructible complex, the stalk actions
  of this system at the rational points of the special fibre are continuous
  representations with finite models. It provides the continuity of the
  degree-one stalk.
- `LocalFourierRepresentativeStatement` provides the global representative
  to which the three global statements are applied.

### Support

Let `P` be the local vanishing cycles of `φ`. The strict special fibre of the
local chart consists of the closed pair and its complement, which lies over
the generic point of the source trait. The source end maps that generic point
into `𝔾_m`. So the chart comparison identifies the pullback of `P[2]` to the
complement with a pullback of the global vanishing cycles from an open set
where they vanish. For the finite target this open set is the affine source
open of (2.3.2.1). For an infinite target it is the open set of (2.3.3.1)
over `𝔾_m`, where the representative has lisse cohomology.

### Degree one

The target asks that the cohomology sheaves `H^n(P)` on the whole strict
special fibre vanish for `n ≠ 1`. The closed pair is a closed point of the
strict special fibre and its complement is a quasi-compact open subscheme.
Pullback to each of them is exact, so it commutes with taking cohomology
sheaves. A sheaf whose pullbacks to a closed subscheme and to its open
complement both vanish is zero. On the complement, `P` itself vanishes by
the support statement. It remains to show that the pullback of `H^n(P)` to
the closed pair vanishes for `n ≠ 1`.

Through the chart comparison, the pullback of `P[2]` to the closed pair is
the pullback of the global vanishing cycles to the image point. The global
chart is of finite type over the arithmetic trait. There the nearby cycles
of a bounded constructible complex are bounded constructible, and bounded
constructible complexes are closed under triangles and pullback. Hence this
pullback is a bounded constructible complex `D` on the spectrum of a
separably closed field. Each cohomology sheaf of such a `D` is the constant
sheaf of a finite free coefficient module. So `H^m(D)` vanishes as soon as
its coefficient sections vanish, and those sections are the stalk cohomology
that (2.3.2.1)(ii) and (2.3.3.1)(ii) control. They vanish for `m ≠ −1`. After
the shift by `[2]`, degree `−1` becomes local degree one. Together with the
support this concentrates `P` in degree one.

### Continuity and the choice of the system

The target asks for one system of vanishing-cycle morphisms, chosen before
the phase and the input. The chart comparison supplies a system for each
phase. The stalk action at a point where the closed term vanishes does not
depend on the system, as follows. Let `φ_σ` and `φ'_σ` be the actions of two
systems on the vanishing cycles `Φ` of a complex `B`. Each is the third
component of a morphism from the pulled-back vanishing-cycles triangle
`Li^*B → Ψ → Φ → Li^*B[1]` to itself. The first two components of both
morphisms are the given actions on `Li^*B` and on `Ψ`. Hence `φ_σ − φ'_σ`
vanishes on the pulled-back map from `Ψ` to `Φ`. By the exact sequence of the
triangle, it factors through the pulled-back connecting morphism
`Φ → Li^*B[1]`, that is, through the pullback of `Li^*B[1]`. At a rational
point of the special fibre where the stalk of `Li^*B` vanishes, the pulled-back
factorization passes through zero. So the two stalk actions agree there.
Equivalently, the map from nearby to vanishing cycles is an isomorphism at such
a point, and it identifies both actions with the action on the nearby cycles.

At the closed pair, the local kernel is extended by zero from an open set
that does not contain the closed pair. So every system gives the same action
there, and a system chosen once may be used for all phases and inputs. The
same holds for the global kernel at the image of the closed pair. On the
finite chart the kernel is extended by zero from an open set that does not
contain that point. On the infinite chart the kernel restricts to zero on the
special fibre. Through the chart comparison, the action on the degree-one
stalk is therefore the action of the system of
`AdicNearbyVanishingStalkStatement` on the global stalk. That action is
continuous with a finite model.
