# Uniformization of a polarized complex torus by an abelian scheme

`ComplexTorusUniformizationStatement` is the analytic half of Riemann's theorem on
complex tori: the existence of an algebraic model. It mentions no complex
exponential and no Lie coordinates.

## Statement

The hypotheses are:

- a natural number `d`;
- a `ℤ`-submodule `Λ` of `Fin d → ℂ` that is discrete (`DiscreteTopology Λ`) and spans
  the underlying real space as a full lattice (`IsZLattice ℝ Λ`);
- an integral Riemann form `ComplexRiemannForm Λ`, as defined in
  `Langlands.AbelianScheme.ComplexRiemannStatement`. This is an alternating form that is
  integral on `Λ`, invariant under multiplication by `i`, and satisfies `B(x, i x) > 0`
  for `x ≠ 0`.

The conclusion is that there exist an abelian scheme `A` over `ComplexBase = Spec ℂ` and
an additive map `ψ : (Fin d → ℂ) →+ ComplexPoints A` to its group of complex points with
four properties:

1. `ψ` is continuous for `complexPointTopology A`, the Library's topology on complex
   points obtained from affine charts by evaluating regular functions;
2. `ψ` is surjective;
3. `ψ x = 0` exactly when `x ∈ Λ`;
4. `ψ` is holomorphic in the following sense. Let `x` be a point, `U` an open subset of
   the underlying scheme, and `a` a section over `U` such that the point `ψ x` lies in
   `U`. Then the function `y ↦ complexLocalValue A (ψ y) U a` is complex analytic at
   `x`. Here `complexLocalValue` is the value of `a` at the complex point `ψ y`,
   extended by zero outside `U`.

Together, these properties say that `ψ` induces a continuous bijective homomorphism
`ℂ^d / Λ → A(ℂ)` along which every local regular function is holomorphic. The Riemann
form is only a hypothesis. The conclusion records no polarization of `A`.

## Provenance (derived)

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and R. Kottwitz
(eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Mathematics
Proceedings 4 (2005); literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Printed page
`p` is PDF page `p + 12`.

- On printed p. 319 (PDF p. 331), Milne defines a Riemann form of `ℂ^n/Λ` as an
  integral alternating form `ψ` on `Λ` with `ψ_ℝ(Ju, Jv) = ψ_ℝ(u, v)` and `ψ_ℝ(u, Ju) > 0`
  for `u ≠ 0`. This is the convention of `ComplexRiemannForm`. Theorem 6.7 on the same
  page states that a complex torus is projective if and only if it is polarizable.
  Milne's proof refers to Mumford, *Abelian Varieties*, Chapter I.
- On printed p. 291 (PDF p. 303), Chow's theorem (Theorem 3.11) gives every projective
  complex manifold a unique structure of nonsingular projective algebraic variety and
  makes holomorphic maps regular. After Theorem 6.7, Milne concludes that a polarizable
  torus is a projective algebraic variety and that holomorphic maps of polarizable tori
  are regular.

From these sources: the torus `M = ℂ^d/Λ` with the given Riemann form is the complex
manifold `A^an` of a nonsingular projective variety `A`. Chow's theorem makes the
group law, the inverse and the zero of `M` regular. So `A` is a connected
smooth proper commutative group variety over `ℂ`, which is an abelian scheme over
`Spec ℂ` in the Library's sense. The map `ψ` is the composite `ℂ^d → M ≅ A(ℂ)`. Its
kernel is `Λ` and it is surjective. It is continuous because the chart topology on
`A(ℂ)` is the classical topology of `A^an`. Regular functions on an open subset of `A`
are holomorphic on the corresponding open subset of `A^an`. So they are analytic along
the holomorphic covering `ℂ^d → M`.
