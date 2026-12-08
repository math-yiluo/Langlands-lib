# The correspondence on elements with fixed cosets

The ambient group `A` has an automorphism `σ` and a subgroup `KL` satisfying the three conditions in `KottwitzLevel`. The subgroup is stable under `σ`, and the maps `k ↦ k⁻¹ σ(k)` and `k ↦ k⁻¹ σ^l(k)` are surjective on `KL`. The groups `G` and `GE` are the fixed groups of `σ` and `σ^l`, respectively. Their intersections with `KL` give `K` and `KE`.

At positive degree `l`, `KottwitzTwist` gives integers `j`, `a` and `b` satisfying `bl − aj = 1`. The automorphism `θ` of `GE` is the restriction of `σ^j`. The norm takes the ordered product `δ θ(δ) ⋯ θ^(l−1)(δ)`. The predicate `correspondsThrough` gives the two witness equations `γ^a = c⁻¹ σ^l(c)` and `δ = c γ^b σ^j(c⁻¹)`.

The first assertion of `KottwitzFixedPointStatement` recovers the conjugate of `γ` as the norm of `δ`. It gives an equivalence of the cosets fixed by `γ` and by `δθ`, given by multiplication by `c` on the ambient coset space. It gives a multiplicative equivalence of the centralizers, given by conjugation by `c`, and asserts equivariance under their left actions. The ordinary centralizer uses the identity twist. The fixed cosets are precisely those with a representative satisfying `x⁻¹ δ θ(x) ∈ K` for the relevant twist and level.

The two uniqueness assertions are up to ordinary conjugacy on `G` and `θ`-conjugacy on `GE`. The correspondence is invariant under both conjugations. The Lang surjectivity for `σ^l` gives existence starting from an ordinary fixed coset. The Lang surjectivity for `σ` gives existence starting from a twisted fixed coset. The final equivalence between the quotient types has this correspondence as its graph. This is the algebraic part of item U3.

R. E. Kottwitz, *Base change for unit elements of Hecke algebras*, Compositio Math. 60 (1986), 237–250, §1, printed pp. 240–243, conditions (a)–(c), equations (A′) and (B′), transport of fixed points and centralizers, and the correspondence theorem. Literature ID `kottwitz-1986-base-change-unit-elements`, SHA-256 `c1fbf6cf746b2d12fd1a0c3e6798f5346faa7d3efbb5dc5e6a8f18fb2376d670`. [Numdam](https://www.numdam.org/item/CM_1986__60_2_237_0/)
