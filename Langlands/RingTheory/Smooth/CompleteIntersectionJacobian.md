# The Jacobian criterion for complete intersections in a standard smooth algebra

This module derives a sufficient Jacobian criterion for `r` equations in a standard smooth
ambient algebra of relative dimension `n + r`. A Jacobian minor outside a prime containing
the equations gives a principal localization of the quotient that is standard smooth of
relative dimension `n`, with denominator outside that prime.

The Stacks Project defines standard smoothness by a presentation with an invertible Jacobian
minor in Definition 10.137.5. Lemma 10.137.15 characterizes smoothness at a prime of a
polynomial relative global complete intersection by the existence of a maximal Jacobian minor
outside the prime. [Definition 10.137.5, tag 00T6](https://stacks.math.columbia.edu/tag/00T6),
[Lemma 10.137.15, tag 00TE](https://stacks.math.columbia.edu/tag/00TE)

The proof extends the presentation-free construction for one equation in
`Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothProof` to several equations.

All declarations are in the namespace `Langlands.RingTheory.CompleteIntersectionJacobian`.

## Main results

```lean
theorem exists_isStandardSmoothOfRelativeDimension_quotient_of_derivation {R : Type u}
    {A : Type v} [CommRing R] [CommRing A] [Algebra R A] (n r : ℕ)
    (hA : Algebra.IsStandardSmoothOfRelativeDimension (n + r) R A) {L : Type*} [Field L]
    [Algebra A L] [Algebra R L] [IsScalarTower R A L] (h : Fin r → A)
    (hh : ∀ j, algebraMap A L (h j) = 0) (Dr : Fin r → Derivation R A L)
    (hD : (Matrix.of fun i j => Dr i (h j)).det ≠ 0) :
    ∃ g : A, algebraMap A L g ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension n R
      (Localization.Away g ⧸ Ideal.span
        (Set.range fun j => algebraMap A (Localization.Away g) (h j)))
```

Here the prime is the kernel `q` of `A → L` for a field `L`, and the independence of the `dh_j`
at `q` is expressed by `r` derivations `D_i : A → L` over `R` whose matrix of values
`(D_i h_j)` is nonsingular. This is the form used for points of complex varieties, where the
`D_i` are tangent vectors at a point. The element `g` does not vanish in `L`, that is `g ∉ q`.

The theorem `exists_isStandardSmoothOfRelativeDimension_quotient_of_basis` takes a basis `b`
of `Ω_{A/R}` consisting of differentials `da_k`, equations `h` with all `h j ∈ q`, and injective
indices `e : Fin r → I` such that the determinant of `(b.repr (dh_j) (e i))` lies outside `q`.
The proof uses this determinant as the witness for the existential conclusion.

## Route

As in the hypersurface case, the proof builds no presentation. It uses Mathlib's
characterization `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential` and
`Algebra.IsStandardSmooth.of_basis_kaehlerDifferential`
(`Mathlib.RingTheory.Smooth.StandardSmoothOfFree`): a finitely presented `R`-algebra `S` with
`H¹(S/R) = 0` whose module `Ω_{S/R}` has a basis of differentials is standard smooth. The
relative dimension is the rank of `Ω_{S/R}`
(`Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth`).

### The quotient by `r` elements (section `Quotient`)

Let `P` be an `R`-algebra, `b` a basis of `Ω_{P/R}` indexed by `K`, `f : Fin r → P`,
`S = P / (f₁, …, f_r)`, and `e : Fin r → K`. The matrix `coordMatrix b f e` has entries
`b.repr (df_j) (e i)`. The lemmas use the conormal sequence
`(f)/(f)² → S ⊗_P Ω_{P/R} → Ω_{S/R} → 0` of Mathlib
(`KaehlerDifferential.kerCotangentToTensor`, `KaehlerDifferential.mapBaseChange`,
`KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange`) and the base-changed basis
`Algebra.TensorProduct.basis S b` of `S ⊗_P Ω_{P/R}`.

- `tmul_D_sum`: `1 ⊗ d(∑ t_j f_j) = ∑ t̄_j · (1 ⊗ df_j)`, by the Leibniz rule and `f̄_j = 0`.
- `basis_repr_one_tmul`, `basis_repr_sum`: the coordinates of `1 ⊗ x` are the images of the
  coordinates of `x`; hence the coordinates of `∑ t̄_j · (1 ⊗ df_j)`.
- `exists_eq_sum_of_mapBaseChange_eq_zero`: by exactness, every element of the kernel of
  `S ⊗_P Ω_{P/R} → Ω_{S/R}` is the image of a class of `∑ t_j f_j`, hence of the form
  `∑ t̄_j · (1 ⊗ df_j)`.
- `eq_zero_of_sum_mul_eq_zero`: a vector killed by a square matrix with unit determinant is
  zero (multiply by the inverse matrix).
- `isUnit_det_map`: the image of `coordMatrix b f e` in `S` has unit determinant when the
  determinant is a unit in `P`.
- `kerCotangentToTensor_injective`: if `det (coordMatrix b f e)` is a unit, the conormal map is
  injective. An element `∑ t_j f_j` of `(f)` mapping to zero gives `∑ t̄_j · (1 ⊗ df_j) = 0`;
  its coordinates at the indices `e i` say that the image of the coordinate matrix kills
  `(t̄_j)`, so all `t̄_j = 0`, all `t_j ∈ (f)` and `∑ t_j f_j ∈ (f)²`.
- `exists_basis_quotient`: if moreover `e` is injective and `K` finite, the images in `Ω_{S/R}`
  of the `b k` with `k` outside the range of `e` form a basis. Linear independence: an element
  of the span of the base-changed basis vectors `c k`, `k ∉ range e`, in the kernel of
  `S ⊗_P Ω_{P/R} → Ω_{S/R}` is `∑ t̄_j · (1 ⊗ df_j)` with zero coordinates at all `e i`, so
  the `t̄_j` vanish as before. Spanning: the images of `1 ⊗ df_j` are zero, which expresses
  `∑_i Ū_{ij} · φ(c (e i))` through the `φ(c k)`, `k ∉ range e`, where `Ū` is the image of the
  coordinate matrix; multiplying by `Ū⁻¹` puts every `φ(c (e i))` in their span, and the
  `φ(c k)` span `Ω_{S/R}` because `S ⊗_P Ω_{P/R} → Ω_{S/R}` is surjective.
- `isStandardSmoothOfRelativeDimension_quotient`: if `P` is formally smooth and finitely
  presented, `b` consists of differentials, `K` has `n + r` elements, `e` is injective,
  `det (coordMatrix b f e)` is a unit and `(f) ≠ P`, then `S` is standard smooth of relative
  dimension `n`. The quotient is finitely presented, `H¹(S/R) = 0` by
  `Algebra.FormallySmooth.kerCotangentToTensor_injective_iff` and the injectivity above, the
  basis of `exists_basis_quotient` consists of differentials `d(x̄)`, and it has
  `(n + r) - r = n` elements.

### The criterion (section `Main`)

- `exists_isStandardSmoothOfRelativeDimension_quotient_of_basis`: with `g` the determinant of
  `coordMatrix b h e`, the basis `b` localizes to a basis of `Ω_{A_g/R}` consisting of
  differentials (`Module.Basis.ofIsLocalizedModule`), the coordinate matrix of the images of
  the `h_j` is the image of `coordMatrix b h e`, whose determinant `g` is a unit in `A_g`, and
  the ideal `(h)` of `A_g` lies in the prime `q A_g`, so it is proper. The previous lemma
  applies to `P = A_g`.
- `exists_injective_det_submatrix_ne_zero`: over a field `L`, if `Δ * M` is nonsingular for a
  `K × r` matrix `M` and an `r × K` matrix `Δ`, then some `r` rows of `M` with distinct indices
  form a nonsingular matrix. Indeed `v = ((v (Δ M)⁻¹) Δ) M` for every row vector `v`, so the
  rows of `M` span `L^r`; a linearly independent subfamily spanning `L^r`
  (`exists_linearIndependent'`) has `r` members, and its square matrix has independent rows,
  hence is invertible (`Matrix.linearIndependent_row_iff_isUnit`).
- `exists_isStandardSmoothOfRelativeDimension_quotient_of_derivation`: take a basis `b` of
  `Ω_{A/R}` of differentials (from `Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential`)
  and `q = ker (A → L)`. Every derivation `D_i` factors through its linear map
  `Ω_{A/R} → L` (`Derivation.liftKaehlerDifferential_comp_D`), so
  `D_i h_j = ∑_k D_i(b k) · (b.repr (dh_j) k)` in `L`, that is, `(D_i h_j) = Δ M` with
  `Δ_{ik} = D_i(b k)` and `M_{kj}` the image of `b.repr (dh_j) k` in `L`. The previous lemma
  gives indices `e` at which the image of `coordMatrix b h e` in `L` is nonsingular, so its
  determinant lies outside `q`, and the basis version applies.
