# The local weighted mass calculation

`Langlands.Ngo.Counting.LocalMassStatement` gives the point and measure calculation underlying Proposition 8.2.5 of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010), pp. 143–146. It uses the orbit and measure conventions of §§1.5.1 and 1.7, pp. 14 and 16.

## Two descriptions of the orbit

The group `B` acts on `X`, with a compatible action of the topological group `Γ`. The base point `x` is fixed by `Γ`, the maps `γ ↦ γ • b` are locally constant, and there are finitely many rational classes in the orbit. An `OrbitalFamily` specifies representatives and quotient measures. The rational group `F` is the fixed subgroup of `B`.

In the second description `G` acts on `Y` compatibly with automorphisms `σ` and `θ`. Write `Q` for the fixed subgroup of `σ`. The intended applications use separable points in the first description and the Laurent series field with algebraically closed residue field in the second. The statement requires a topological group isomorphism `E` from `F` to `Q` and a bijection `f` of fixed point sets. They identify the equations expressing the rational actions. Write `y` for the image of `x`. Membership of a fixed point in the geometric orbit of `x` agrees with membership of its image in that of `y`. The stabilizer of `y` in `G` is commutative.

The test set `U` in `X` agrees on fixed points with the test set `V` in `Y`. The subgroup `L` of `G` preserves `V`, is stable under `σ`, and has fixed subgroup corresponding to `K` in `F`. The measure `dg` on the Hausdorff group `F` is Haar, with `K` compact open of volume one.

## Points, twists and measures

The quotient map `φ` from the geometric stabilizer of `y` onto the commutative group `P` intertwines `σ` and `s`. The Lang equation `k σ(a) = a` is solvable inside each of `L` and the kernel of `φ` for every `k` therein. The action of `P` on `M` is compatible with `s` and `τ`. The bijection `D` identifies `M` with the cosets `aL` admitting a representative with `a⁻¹ • y ∈ V`. It identifies `τ` with the action of `σ` on cosets, and the action through `φ` with the stabilizer action. The skeleton of the twisted groupoid is finite.

Let `T` be the stabilizer of `y` in `Q` and `N` the kernel of `φ` on `T`. The subgroup `N` is compact open. A right invariant Haar measure `dt` on `T` normalizes the orbital family via a homomorphism `ι` into the geometric stabilizer of `x`, in the sense of `IsNormalized`. For transporters `b` in `B` and `g` in `G` whose endpoints correspond under `f`, the two conjugations of elements of `T` must match. In detail, whenever `d` in `F` has underlying element `b ι(a) b⁻¹`, the underlying element of `E d` is `g a g⁻¹`.

## Conclusion and scope

The twisted groupoid has finite skeleton and finite automorphism groups. Let `χ` be an `s`-invariant complex character of `P` and `weight` a complex function on locally constant stabilizer cohomology. For corresponding endpoints assume

\[
\mathrm{weight}(\operatorname{inv}(b))=\chi\bigl(\varphi(g^{-1}\sigma(g))\bigr).
\]

Then the count with weight `χ(p)` on an object of twist `p`, including the reciprocal orders of the automorphism groups, equals

\[
\operatorname{vol}_{dt}(N)\, O^{\mathrm{weight}}(1_U).
\]

Here the right side uses `kappaOrbitalIntegral` on the original rational classes. The factor comes from the kernel in the common stabilizer. In the intended application `N` corresponds to the integral points of the connected model in §8.2.2. The geometric point descriptions, the two Lang properties, the finiteness inputs and the comparison of the character values in §8.2 are hypotheses of this reduction.
