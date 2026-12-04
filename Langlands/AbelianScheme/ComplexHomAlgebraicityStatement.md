# Algebraicity of holomorphic homomorphisms of complex abelian schemes

`ComplexHomAlgebraicityStatement` states that the homomorphisms of complex tori coming
from abelian schemes are algebraic.

## Statement

The data are:

- abelian schemes `A` and `B` over `ComplexBase = Spec ℂ`;
- complex exponentials `EA : ComplexExponential A` and `EB : ComplexExponential B`, as
  defined in `Langlands.AbelianScheme.ComplexExponentialStatement`;
- a complex linear map `f` from `Fin EA.dimension → ℂ` to `Fin EB.dimension → ℂ` that
  carries the period lattice `EA.periodLattice` into `EB.periodLattice`. These lattices
  are the kernels of the two exponentials.

The conclusion is that there is an algebraic homomorphism `g : A ⟶ B` such that
`complexPointMap g (EA.exp x) = EB.exp (f x)` for every `x`. The homomorphism of
complex points induced by `g` therefore lifts to `f` on the covering spaces.

A complex exponential consists of four pieces of data:

- a complex linear identification of `Fin dimension → ℂ` with the algebraic Lie
  algebra;
- a surjective additive map `exp` onto the complex points that is a quotient map;
- a kernel that is a discrete full lattice;
- analyticity of every local regular function along `exp`, with a normalization of the
  derivative at `0`.

The statement uses only the map `exp`, its kernel and its analyticity. It asserts
neither uniqueness of `g` nor a relation with the Lie coordinates.

## Provenance (derived)

J. S. Milne, *Introduction to Shimura Varieties*, in J. Arthur, D. Ellwood and R. Kottwitz
(eds.), *Harmonic Analysis, the Trace Formula, and Shimura Varieties*, Clay Mathematics
Proceedings 4 (2005); literature ID `arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`,
SHA-256 `88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`. Printed page
`p` is PDF page `p + 12`.

- Proposition 6.5, printed p. 318 (PDF p. 330): a linear map `α : ℂ^n → ℂ^{n'}` with
  `α(Λ) ⊂ Λ'` defines a holomorphic map `ℂ^n/Λ → ℂ^{n'}/Λ'` sending `0` to `0`.
- Chow's theorem, Theorem 3.11, printed p. 291 (PDF p. 303), and its consequence after
  Theorem 6.7, printed p. 319 (PDF p. 331): holomorphic maps of polarizable complex tori
  are regular. On the same page Milne notes that the exponential presents the complex
  manifold of an abelian variety as `Tgt₀ A / Λ`.
- Aside 6.6, printed p. 318 (PDF p. 330): a regular map of abelian varieties sending
  `0` to `0` is a homomorphism.

From these sources: `EA.exp` is a continuous surjective homomorphism with discrete
kernel, and it is a quotient map. So it induces a homeomorphism of groups
`ℂ^n / ker EA.exp ≅ A(ℂ)`. Local regular functions are analytic along `EA.exp`, so
this homeomorphism is holomorphic for the manifold structure of `A^an`. A bijective
holomorphic map between connected complex manifolds of the same dimension is
biholomorphic, and invariance of domain forces the dimensions to agree. So `EA.exp`
presents `A^an` as the complex torus `ℂ^n / ker EA.exp`, and likewise for `B`.
Proposition 6.5 turns `f` into a holomorphic map `A^an → B^an` sending `0` to `0`.
Abelian varieties are projective, so Chow's theorem makes this map regular, and by
Aside 6.6 it is a homomorphism `g`. By construction its map on complex points is the
map induced by `f`.
