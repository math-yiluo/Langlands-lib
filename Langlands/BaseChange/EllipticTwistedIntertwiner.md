# Invertibility of elliptic twisted intertwiners

The module `Langlands.BaseChange.EllipticTwistedIntertwiner` proves
`isUnit_of_sigmaElliptic_intertwines`: nonzero matrices intertwining the twisted action of a
σ-elliptic element with the twisted action of any element of `GL_n(E)` are invertible.

## Statement

Let `F` be a field, `E` a field with `[Algebra F E]`, `σ : E ≃ₐ[F] E` and `l, n : ℕ` with
`IsCyclicAlgebra σ l` (module `Langlands.BaseChange.Norm`: `E` is finite of dimension `l`
over `F`, `σ` has order `l` and its fixed points are `F`). Let `δ, η ∈ GL_n(E)` with
`IsSigmaElliptic σ l δ`, that is, the norm `N(δ) = δ δ^σ ⋯ δ^{σ^{l-1}}` (`cyclicNorm σ l δ`)
is conjugate in `GL_n(E)` to some `γ ∈ GL_n(F)` whose characteristic polynomial is irreducible
and separable (`JacquetLanglands.IsRegularElliptic γ`, module
`Langlands.JacquetLanglands.RegularElliptic`). If `M` is a nonzero `n × n` matrix over `E` with

`δ M^σ = M η`   (in Lean, `δ.val * M.map σ = M * η.val`),

where `M^σ` applies `σ` to every entry, then `M` is invertible (`IsUnit M`).

For `η = δ` the equation says that `M` lies in the σ-centralizer `{M : δ M^σ = M δ}` of `δ` in
the matrix algebra, so every nonzero element of this σ-centralizer is invertible.

## Proof

Let `U ⊆ E^n` be the image of `M`; it is a nonzero `E`-subspace.

1. *Iterating the equation.* The private lemma `cyclicNorm_mul_map` shows by induction on `k`
   that `N_k(δ) M^{σ^k} = M N_k(η)` for the partial norms `N_k = cyclicNorm σ k`. For `k = l`,
   `σ^l = 1` (`IsCyclicAlgebra.pow_eq_one`) gives `N(δ) M = M N(η)`, so `U` is stable under the
   linear map `A : x ↦ N(δ) x`. Let `T` be the restriction of `A` to `U`.
2. *The semilinear action.* The private map `semilinearAction σ δ : x ↦ δ x^σ` on `E^n` is
   `σ`-semilinear and surjective. From `δ M^σ = M η` one gets
   `δ (M x)^σ = M (η x^σ)`, so `x ↦ δ x^σ` maps `U` into `U`, and onto `U` because
   `x ↦ η x^σ` is surjective. Let `S` be this surjective semilinear map of `U`.
3. *Commutation.* `entrywiseAut_cyclicNorm` gives `N(δ)^σ = δ⁻¹ N(δ) δ^{σ^l} = δ⁻¹ N(δ) δ`,
   hence `δ N(δ)^σ = N(δ) δ` and `T ∘ S = S ∘ T` on `U`.
4. *The minimal polynomial descends to `F`.* The private lemma
   `aeval_map_apply_of_intertwines` shows that for a polynomial `p`,
   `p^σ(T)(S x) = S(p(T) x)`, where `p^σ` applies `σ` to the coefficients. For the minimal
   polynomial `p` of `T`, surjectivity of `S` gives `p^σ(T) = 0`; since `p` and `p^σ` are monic
   of the same degree, `p^σ = p`. The coefficients of `p` are then fixed by `σ`, so lie in `F`,
   and `p = q_E` for some `q ∈ F[X]`.
5. *Degree count.* By Cayley–Hamilton the characteristic polynomial of `A` annihilates `A`,
   hence `T`, so `p` divides it. Since `N(δ)` is conjugate to `γ`, this characteristic
   polynomial is the image in `E[X]` of the characteristic polynomial `P_γ ∈ F[X]`, and
   divisibility descends to `q ∣ P_γ` in `F[X]`. The polynomial `q` is not a unit because
   `U ≠ 0`, and `P_γ` is irreducible, so `deg q = n`. As `n = deg p ≤ dim_E U ≤ n`, `U = E^n`:
   `M` is surjective, hence invertible.

## Sources and provenance

The σ-conjugacy `g⁻¹ δ g^σ`, the σ-centralizer, the norm and the association of `δ ∈ G(E)`
with `γ ∈ G(F)` are those of Henniart–Lemaire, *Changement de base et induction automorphe
pour GL_n en caractéristique non nulle*, Mém. SMF 124 (2011), I.2.2, printed pp. 11–12; regular
and elliptic elements are defined in I.2.3, printed p. 13. In the proof of Lemme 1 of I.2.7
(printed p. 19) Henniart and Lemaire use the analogous fact for the Lie algebra: after
replacing a σ-regular `δ` by a σ-conjugate whose norm `γ` lies in `G(F)`, the σ-centralizer
`{x : δ x^σ − x δ = 0}` of `δ` in `M(n, E)` is contained in the centralizer of `γ` in
`M(n, F)`, which is a product of fields. The theorem above, with an arbitrary `η` on the
right, and its proof through the minimal polynomial are formulated for this Library; the
theorem is the algebraic input of `exists_compact_windowed_twistedConjugators` (module
`Langlands.BaseChange.EllipticWindowCompactness`).
