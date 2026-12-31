# The twist in the common compact picture

The ordinary normalized induction in `commonInduction P σ ν` is the action
`InducedTrace.action` at the complex exponent `ν`, on the induction Hilbert
space at zero. The identification is the identity in the compact-picture
ambient space. `CommonTwistStatement` derives a simultaneous twisted realization
for use with `InductionFiniteStatement` in the weighted characters of Mœglin
and Waldspurger, *Stabilisation de la formule des traces tordue*, volume 1,
V.1.2, pp. 468–471.

Fix a base point `δ` of a topological twisted space, a unitary character `ω`,
a parabolic pair and a Hilbert representation `σ` of the zero Levi, and a
surjective linear isometry `U` of its space. Suppose at least one exponent
satisfies `CompatibleInductionTwist` for these data. This means that the
base-point automorphism preserves the compact and inducing subgroups and `U`
intertwines the full normalized inducing operators with the `ω` factor.

There is one invertible isometry `T` on the common Hilbert space. At every
compatible exponent there is a twisted action with base-point operator `T`
and operator at `gδ` equal to `πν(g) T`. For every continuous covariant
compact section `f`, `T` sends its vector at zero to one represented by `f'`
with the extension identity at the given exponent

\[
 f'_ν(\operatorname{Ad}(δ)g) = ω(g)^{-1} U f_ν(g).
\]

Both `πν(g) T` and `πν(f) T`, the latter for a continuous compactly supported
scalar test in this left chart and a Borel measure finite on compact sets,
are entire in operator norm on the full complex exponent space. The twisted
covariance laws are asserted only at compatible exponents.

The section identity in `TwistedInductionStatement` restricts to the same
formula on the compact subgroup at every compatible exponent. Density and
transport by `InducedTrace.identify` therefore give the common operator,
without needing compatibility at zero. The analyticity follows by continuous
linear composition from `InductionEntireStatement`.
