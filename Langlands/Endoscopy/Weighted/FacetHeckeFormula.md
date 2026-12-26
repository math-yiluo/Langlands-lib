# The single-field Iwahori–Hecke formula for fibre laws of heights

`Langlands.Endoscopy.Weighted.FacetHeckeFormula` states, in one realization over one
nonarchimedean local field, how the field-free combinatorics of `FacetIwahoriHecke` computes
the fibre laws `J.fibreLaw U.gradeKernel m H` of the Iwasawa height of a rational parabolic on
translates of grade kernels. The source is Waldspurger 2009 (*Endoscopie et changement de
caractéristique : intégrales orbitales pondérées*, Ann. Inst. Fourier 59), §§4.2–4.5. The
module proves only the final theorem, which combines two applications of the formula. The
other declarations are statements (`Prop`-valued definitions) and are not proved here.

## Lifts, Bruhat decomposition and indices

- `Chart.alcoveFixer C t c₀` is the intersection of `C.fixer y` over positions `y` in
  the same alcove as `c₀`. This is Waldspurger's full pointwise fixer `I^d = G_{d,φ}`
  of §§3.7 and 4.4. At the midpoint in split `PGL₂`, the symmetry exchanging the
  vertices belongs to the point fixer but moves other points of the alcove.
- `Chart.Lifts C t n g` requires `g` to carry every position `u` to `n u` in the
  sense of `Chart.Carries` (valuation height and geometric Lie depth bounds).
- `IwahoriWeylLiftStatement` says every element of `t.iwahoriWeyl v₀` has a lift
  normalizing the maximal split torus of the chart and each element of this normalizer
  lifts a unique motion. The kernel consists of elements fixing the apartment pointwise,
  by `Chart.carries_self_iff`. This is the action description of Waldspurger's
  `W^d_aff,F = N^d_F / R^d_c` (§4.4, via §§3.8–3.9). It requires no action on individual
  absolute root lines by arbitrary rational normalizer representatives.
- `IwahoriBruhatStatement`: for a regular `c₀` whose alcove has `v₀` in its closure and
  `I = Y.C.alcoveFixer t c₀`, every
  rational point lies in `I h I` for a lift `h` of exactly one element of the Iwahori–Weyl
  group: the bijection `N^d_red / R^d_c → I\G/I` of §4.4. The full fixer can be strictly
  larger than the connected Iwahori subgroup of Kaletha–Prasad. The chart statement uses
  the full fixer directly. It retains all length-zero motions, including those acting
  nontrivially on the alcove, and takes no connected-parahoric comparison as a hypothesis.
- `IwahoriIndexStatement`: for a lift `g` of `n`, `[I : I ∩ g I g⁻¹] = q_n` (`t.param c₀ n`),
  so that `I g I` is the union of `q_n` left cosets of `I` and `vol(I g I) = q_n vol(I)`.

## The formula

`HeckeFormulaStatement`. Let `m` be a graded translation from `v` to `v'` with grade maps `τ`
(`Y.f.GradedTranslation v v' m τ`) and central height `b`
(`valuationHeight Y.C.G m = Y.C.eval t e b`), under the hypotheses of `FibreLawStatement`
(`WaldspurgerGood N (ringChar k)`, `Module.finrank ℤ D.X ≤ N`, `t.Invariant e`, positions
`v₀`, `v`, `v'`). Let `c₀` be adapted to the parabolic roots `q` (`t.Adapted v₀ c₀ q`), and let
`n, n', n₁, n₂, l₄, n₅` be index data of `τ` (`t.Indexes v₀ c₀ Z τ n n' n₁ n₂ l₄ n₅`) with
central displacement `t.flatHeight e R (n v - v) = b`. Then for every `H : t.flat e T`

`J.fibreLaw U.gradeKernel m H` = coefficient at `X^H` of
`t.formula v₀ c₀ e T l₄ n₅ (n₂⁻¹ n' n₁) n₁`
`= X^{H(l₄)} · e(T_{n₅} T_{n₃} T_{n₁⁻¹} ∑_{w ∈ W₀} T_w) / (q_{n₅} q_{n₃} q_{n₁⁻¹})`,
`n₃ = n₂⁻¹ n' n₁`.

The right side depends only on common data: `Nat.card k` through the parameters, the based
datum, roots, transport, positions and frame, the residual group `Z` with its actions on the
grades (through `t.Indexes`), the parabolic roots (through `t.Adapted`), and `τ`, `b`.

The following is the mathematical derivation behind the statements. It follows the proof
of Waldspurger's Proposition 4.5, with the function
`g ↦ X^{H_Q(g)}`, right invariant under the base compact `K₀` (the full fixer of `v₀`) and
equivariant under the minimal rational parabolic `S ⊂ Q` cut out by `c₀`.

1. Write `m = n_F x` for a lift of `n`. Agreement on roots identifies the target
   bounds, and equality of the central heights gives `x ∈ G_v`. The grade test below
   places `x` in `G_{φ₂} n'_F G_{φ₁}` for the two pointwise alcove fixers.
2. For `φ₁` pointing towards `v₀`, the required inclusions are
   `G_{v,+} ⊆ K_gr ⊆ G_{φ₁} ⊆ G_{v,+} K₀`. Positive-depth elements act trivially on
   all grades. The middle inclusion uses the simultaneous filtration test below.
   The last inclusion is the reduction argument on p. 1780. In the connected quotient
   the Borel of `φ₁` is contained in the parabolic pointing towards `v₀`, and the
   extra bounded minimal Levi factors fix `v₀` as well. Thus both normalized averages
   push forward to the invariant probability on the same orbit in `G/K₀`.
3. For `φ₂` pointing along the positive system of `n_F⁻¹ S n_F`, the connected
   Borel in the quotient lifts from `n_F⁻¹ S n_F ∩ G_v`. Its remaining positive-depth
   factors lie in `G_{v,+}`, normal in `G_v`, and are absorbed by right averaging.
   The bounded minimal Levi also lies in this conjugate parabolic. Its compact
   elements and those of the lifted Borel have height zero after conjugation by `n_F`.
   Thus left averaging over `G_{φ₂}` does not change the integral, and the two
   averages allow replacement of `x` by `n'_F`.
4. With `φ_i = n_i C₀`, substitute the two conjugates of `I` in the integral to get
   `n n₂ y₂ (n₂⁻¹ n' n₁) y₁ n₁⁻¹` as on p. 1781. Put `n₃ = n₂⁻¹ n' n₁` and
   `n n₂ = t_{l₄} n₅`. Removing the translation on the left contributes
   `X^{H(l₄)}`. One can average to the left of `n₅` by the same argument at `v₀`
   since `n₅` fixes `v₀`, and to the right of `n₁⁻¹` by `I ⊆ K₀`.
   The remaining average is evaluation at `1` of
   `π(T_{n₅} T_{n₃} T_{n₁⁻¹}) f_{K₀}` divided by the indices, where
   `f_{K₀} = ∑_{w ∈ W₀} π(T_w) f_I` and evaluation at `1` corresponds to Bernstein's form
   (Waldspurger §4.4).

## Detecting the residual double class

This part extends the source's formulation using `G_{v,+}` and `V^d_(p)`. The statements
quantify over all positions. The extra argument required for the extension is the
comparison of the induced filtrations on **all** grades with the germs of the adjacent
alcoves. For a direction `y − v`, the change of depth of a leading root coordinate along
`v + ε(y − v)` is `ε(y − v)(α)`, and the toral change is zero. Thus preserving all the
cuts `t.filtration v y d s` means that the action on leading terms never lowers this
directional depth. Higher-order terms stay higher for small positive `ε`. In the
tame descent description one must use the grades at the actual depths of the coordinates.
For instance a root coefficient of order `r` occurs at `d = r + v(α)`, even if `d`
itself has denominator divisible by the residue characteristic. The coordinate cut
in `Transport.grade` uses `d − v(α)`.

Equivalently, in the reductive quotient the direction defines the filtration by
weights of a split cocharacter after clearing denominators. On the connected component
its stabilizer is the corresponding parabolic. This follows from the nonnegative weight
condition on the adjoint action, with degree zero already detecting the connected
Borel for a direction in an incident alcove. For a normalizer component the test uses
every grade. Each relative root occurs in some grade, by taking a leading term in its
rational root space. Hence a normalizer component preserving every cut for every `y`
in the alcove must fix every relative root value on this open set. Its displacement
on the centre is zero in the point fixer. This excludes any nontrivial permutation of
the alcove. More explicitly, use the residual Bruhat decomposition between the two
alcove fixers (Waldspurger §3.9). For the stabilizer test both alcoves are the same.
The outer factors preserve the cuts because they fix both `v` and `y`, leaving just
the normalizer test. This explains why `t.borel Z p` uses a simultaneous stabilizer
even when `v` itself is regular.

For arbitrary witnesses in `t.Indexes`, lift `z₂,z',z₁` through `U.compact.red`.
Removing their product on the right of `m` realizes `σ` on the grades by the
factorization of `τ`. A lift of `n` transports the filtrations by `n` because it
carries both positions defining each cut. Therefore its inverse times the realization
of `σ` fixes `v` and preserves every filtration there. It can be absorbed in `G_{φ₂}`.
Likewise the lift of `z'` differs from a lift of `n'` by a simultaneous stabilizer
on the right. The two remaining lifts belong to the prescribed alcove fixers.
This argument uses no identification between the actions on grades of two different
lifts with the same motion.

Conversely, `HeckeIndexStatement` asserts existence of all these witnesses under the
original hypotheses. The geometric choices are a sufficiently short rational
displacement from `v₀` in a relative chamber inside `q`, a normalizer representative
carrying `v` to the specified root position with height `b`, the two incident alcoves
and the residual Bruhat decomposition of `x`. Using the actual actions of the lifts
gives `t.Sends` and the factorization of `τ`. No adapted base point or normalizer
factorization is assumed in the conclusion about two realizations.

## The translation form of `FibreLawStatement`

`fibreLaw_translation_of_hecke` proves, from `HeckeFormulaStatement` at the fields `F` and
`F'` and `HeckeIndexStatement` at `F`, that graded translations `m`, `m'` in two
realizations with the same grade maps `τ`, central height `b`, residual group `Z` and
parabolic roots have the same fibre laws:
`J.fibreLaw U.gradeKernel m H = J'.fibreLaw U'.gradeKernel m' H`. This is the case
`g = g' = 1` of `FibreLawStatement`. The proof takes index data in `F` and applies the formula
in both fields with exactly these common data. Its target is `FibreLawTranslationStatement`
from `FacetFibreLawReduction`, where `fibreLawStatement_iff` gives the reduction for arbitrary
fixer factors.
