# Affine commutative cokernels under field extension

Let `k` be a field and `f : H ⟶ G` a homomorphism of affine group schemes
over `k`, with `G` commutative and locally of finite type. This module
constructs the cokernel of `f` over `k` and compares it with cokernels formed
after a field extension `L/k`.

## The cokernel over the original field

`affineCokernel f` is an affine group scheme over `k`, and
`affineCokernelMap f : G ⟶ affineCokernel f` is the fppf quotient of `G` by
the schematic image of `f`. Being the fppf quotient means three things. The
map is flat, surjective and locally of finite presentation. Its kernel,
evaluated on every test scheme, is the subgroup functor of the image
(`isFppfQuotient_affineCokernelMap`). Because `G` is commutative, the
schematic image is a normal closed subgroup, and the affine normal subgroup
quotient theorem `affineNormalSubgroupQuotient` provides such a quotient.
`affineCokernel` is a chosen one. Any two fppf quotients by the same kernel
functor are related by a unique isomorphism compatible with the quotient maps
(`FppfQuotientComparison.iso_unique`). So the cokernel is determined up to
unique isomorphism.

The module records these instances:

- the cokernel is affine and locally of finite type over `k`;
- the cokernel map is flat, surjective and locally of finite presentation;
- the cokernel is commutative (`isCommMonObj_affineCokernel`);
- it is smooth when `G` is smooth (`smooth_affineCokernel`);
- it is connected when `G` is connected (`connectedSpace_affineCokernel`),
  since the cokernel map is surjective.

## Comparison after field extension

Let `L/k` be a field extension and write `b : Spec L ⟶ Spec k`. Base change
along `b` is flat. It carries the schematic image of `f` to the schematic
image of the base-changed homomorphism (`SchematicImage.baseChange_range_inclusion`).
It also preserves fppf quotients (`RelativeRoot.IsFppfQuotient.baseChange`).
Hence the base change of `affineCokernelMap f` is the fppf quotient of the
base change of `G` by the image of the base change of `f`
(`isFppfQuotient_baseChange_affineCokernelMap`).

Now let `q` be any fppf quotient, onto an affine group `Q` over `L`, of the
base change of `G` by the schematic image of the base change of `f`. Then
`affineCokernelBaseChangeIso f q hq : Q ≅ baseChanged k L (affineCokernel f)`
is the canonical comparison of the two quotients. It satisfies the
factorization equation `affineCokernelBaseChangeIso_fac`:

`q ≫ (affineCokernelBaseChangeIso f q hq).hom = (GroupScheme.baseChange b).map (affineCokernelMap f)`.

By `affineCokernelBaseChangeIso_unique`, this equation characterizes the
isomorphism.

`exists_affineCokernelForm` packages the result for a smooth connected
commutative `G`. Such a quotient `q` has a form `q₀ : G ⟶ Q₀` over `k`, with
`Q₀` affine, smooth, commutative and connected, and an isomorphism
`e : Q ≅ baseChanged k L Q₀` with `q ≫ e.hom` equal to the base change of `q₀`.

## Sources

Two results of Milne, *Algebraic Groups* (2017), stand behind the
construction. Every homomorphism of affine algebraic groups factors through
its image by a faithfully flat map followed by a closed immersion
(Theorem 3.34, printed p. 75). A normal algebraic subgroup of an affine
algebraic group is the kernel of a quotient map onto an affine group
(Proposition 5.18, printed p. 103).

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.10.17 (printed p. 695), state for a torus `T` and `0 < r < s ≤ r + 1` an
isomorphism of abelian groups `T(k)^mc_r / T(k)^mc_s → t(k)^mc_r / t(k)^mc_s`,
compatible with unramified extensions of the base field. Their argument
identifies the point quotient with the residue-field points of the cokernel
`cok(T_s → T_r)` of the special-fibre homomorphism of two integral models. It
then applies to this cokernel a non-canonical `Gal(f̄/f)`-equivariant
isomorphism `A(f̄) → Lie(A)(f̄)`, available for a vector group `A` over the
residue field `f`. For the Galois equivariance the cokernel must be defined
over `f`. The special-fibre homomorphism is defined over `f` once the integral
models descend. This descent is Remark B.10.15, which the authors' corrections
(1 November 2024, p. 50) add after Corollary B.10.14. This module supplies the
cokernel over the smaller field and its comparison with the cokernel formed
after extension.

The printed range of Proposition B.10.17 is too large, and the corrections
leave it unchanged. Take the torus induced from `Q₂(i)/Q₂`, with `r = 1/2` and
`s = 3/2`. Then the point quotient has an element of order 4, while the Lie
quotient is killed by 2. The statement holds uniformly for
`0 < r < s ≤ min(r + 1, 2r)`; see section 4 of the page of
`Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements`. In that
range the point-to-tangent step has two further inputs. The points of the
cokernel over an algebraic closure of `f` are killed by the residue
characteristic `p`. A smooth connected commutative group of exponent `p` over
a perfect field is a vector group (Milne, Proposition 14.54, printed p. 297).
The construction and the comparison in this module use no depth bound and no
vector-group assertion.
