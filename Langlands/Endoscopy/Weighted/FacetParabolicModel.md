# From root supports to local parabolics

In Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §§4.7(5) and 5.3, the parabolics that index the
splitting have Levis containing the original Levi. Their heights use the
same ambient compact. `Inherited.RootParabolic` separates the algebraic
input for such a parabolic from the local data used to evaluate its height.
The construction here is derived from these requirements.

For a realization `Y` with ambient roots `R` and initial Levi roots `S`,
the input consists of a rational parabolic \(Q\) with Levi \(L\), inclusion
of the original Levi in \(L\) on all test schemes, and root data `T`, `q`.
The subsystem condition on \(L\) specifies the torus and geometric Lie
support `T`, with `S ⊆ T`. Membership in the geometric Lie algebra of
\(Q\) is equivalent to vanishing of all root coordinates outside `q`.

`RootParabolic.ofLie` recovers the torus condition by factoring the torus
points through the original Levi. For a rational cocharacter,
`RootParabolic.exists_of_dynamic` uses its rational parabolic model.
It assumes the inclusion in the centralizer and the two support criteria
on tangent vectors. `mem_range_of_represented_iff` converts these tests on
dual numbers to differential images. A lift of a tangent vector along a
representing monomorphism reduces to the identity by cancellation.

`RootParabolic.exists_parabolic` constructs an `Inherited.Parabolic` with
both subgroup functors unchanged. It assumes the subsystem chart and
transport statements, the inherited Levi base statement, the residue
characteristic and rank bounds, an invariant metric and the base position
condition. The chart isomorphism transports the Levi embedding. Factoring
the original Levi through this embedding and applying `Chart.Restricts.of_comp`
recovers the original chart inside the new one. `LocalParabolics.enlarge`
supplies the Iwasawa covering. The Levi base statement supplies the compact
model, and the rational Levi gives the unipotent radical.

For bijectivity of character evaluation, restriction of transport leaves
the action on characters unchanged, so `ChartHeight.eval_injective` gives
injectivity. Characters of \(L\) restrict injectively to the original Levi
since the common torus detects them. A real additive functional therefore
extends to the character group of the original Levi by divisibility of
\(\mathbb R\). Use `Y.height` to represent this extension and project its
vector orthogonally onto the flat of \(L\). `Chart.eval_projection` shows
that this vector realizes the required functional.
