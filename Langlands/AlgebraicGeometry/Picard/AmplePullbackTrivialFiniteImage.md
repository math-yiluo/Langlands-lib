# Finite image of a proper scheme on which an ample bundle becomes trivial

Lean module: `Langlands.AlgebraicGeometry.Picard.AmplePullbackTrivialFiniteImage`.

## Main result

`Langlands.AlgebraicGeometry.Picard.finite_range_of_ample_pullback_trivial`: let `K` be a
field, `p : W ⟶ Spec K` a proper morphism, `c : W ⟶ X` any morphism of schemes and `L` an
ample line bundle on `X` (`L.IsAmple`). If `c^*L` is isomorphic to the structure sheaf of
`W`, then `Set.range c` is finite.

## Proof

`W` is noetherian, being proper over a field. It therefore has finitely many irreducible
components, and each has a generic point. It suffices to show that `c η = c w` whenever
`η` specializes to `w`. Then `c` is constant on each irreducible component, so its image
has at most as many points as there are components.

Fix `η ⤳ w`. Since `L` is ample, there are `n` and a section `s` of `L^{⊗n}` whose
non-vanishing locus `X_s` is an affine open containing `c w` (`IsAmple.exists_section`).
The trivialization `c^*L ≅ O_W` turns the pullback of `s` into a global function `t` on
`W`, and `W_t = c⁻¹(X_s)`. The open `W_t` contains `w`, hence also `η`.

- `isIntegral_globalSections`: global functions of a scheme universally closed over `K` are
  integral over `K` (Mathlib's `isIntegral_appTop_of_universallyClosed`).
- `isClosed_basicOpen_of_isIntegralElem`: a global function `t` integral over a field has a
  closed basic open. Write a monic equation as `t^r q(t) = 0`, with `q(0)` a nonzero
  constant. At every point, `t` or `q(t)` is a unit, but not both. So `W_t` is the
  complement of the open `W_{q(t)}`.
- So `W_t` is open and closed in `W`, hence proper over `K`. By `isMaximal_of_isPrime`,
  every prime ideal of its ring of global functions is maximal, because that ring is
  integral over `K`.
- `image_eq_of_specializes`: if every prime ideal of `Γ(V, O)` is maximal and `c` maps the
  open `V` into an affine open `U`, then specializing points of `V` have the same image.
  Their images in `Spec Γ(V, O)` are comparable primes, hence equal, and `V → U` factors
  through `Spec Γ(V, O)`. Applied to `V = W_t` and `U = X_s`, this gives `c η = c w`.

## Provenance

The result is a standard fact about ample line bundles: a morphism from a proper scheme
over a field along which an ample bundle pulls back to the trivial bundle has finite image.
No particular source is followed. The Lean proof above uses only
that global functions of a proper scheme over a field are integral over the field, and
that sections of powers of an ample bundle have affine non-vanishing loci covering `X`.
The module `Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof` uses the result to
prove that certain kernels of homomorphisms of abelian varieties are finite.
