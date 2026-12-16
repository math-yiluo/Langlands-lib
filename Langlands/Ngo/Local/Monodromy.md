# Monodromy and the fixed-space conductor

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), (3.7.3)–(3.7.4) on printed p. 47 and §5.7 on printed p. 102.
The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The orbit construction

In `Langlands.Ngo.Local`, take fields `F`, `K`, a field `Ω` over both,
a commutative `K`-algebra `A`, a group `W` acting on its functions by
`ρ : W →* (A →ₐ[K] A)`, and a point `x : A →ₐ[K] Ω`. Precomposition
`x · w = x ∘ ρ w` is a right action. `HasFreeOrbit F ρ x` means that for
each `σ : Gal(Ω/F)` there is a unique `w` with
\(\sigma(x(a))=x(\rho(w)(a))\) for every `a`. This is precisely what is
needed from a point on a Galois-stable geometric torsor. It only refers to
the orbit of this point. It imposes no global transitivity on all points
of `Spec A`.

`monodromy F ρ x h` sends `σ` to that unique element. It is a group
homomorphism because applying `σ` to the formula for `δ` gives the
formula for `σδ` with element `π(σ)π(δ)`. `monodromy_spec` gives its
evaluation rule and `mem_ker_monodromy_iff` identifies its kernel with
the pointwise stabilizer of the values of `x`.

For the geometric disc, the intended `F` is `K((t))` with `K` algebraically
closed, `Ω` its separable closure, `A` the toral coordinate algebra, and
`x` a lift of the generic point of a generically regular semisimple arc.
For the corresponding left action on points the formula becomes
\(\pi(\sigma)\sigma(x)=x\). With `τ` the linear Weyl action on the toral
Lie algebra, `conductor τ π` is the dimension of the Lie algebra minus
the dimension of `fixedSpace τ π.range`. `generatorConductor τ w` uses
the fixed submodule of the single linear automorphism `τ w`.

## Statement

`MonodromyConductorStatement` adds that `Ω/F` is algebraic, `W` finite,
and `τ` a representation by linear automorphisms of a finite-dimensional
`K`-space. It asserts the following consequences of the orbit construction.

* The kernel is open in the Krull topology, the continuity criterion for
  discrete `W`. Finitely many coordinates suffice to distinguish `x` from
  each of its other translates. Their stabilizers are open.
* Replacing `x` by `x · g` preserves the orbit property, conjugates `π`
  to `g⁻¹ π g`, and preserves the conductor. The linear map `τ (g⁻¹)`
  transports the original fixed subspace to the new one.
* If `w` generates the image, the image-fixed subspace equals the
  `τ w`-fixed submodule, since a vector fixed by `w` is fixed by every
  integral power. The two conductor formulas therefore agree.

The module states these consequences. Existence of a lift for a cameral
cover, freeness on its generic fibre and cyclicity by tameness are separate
geometric and field-theoretic assertions.
