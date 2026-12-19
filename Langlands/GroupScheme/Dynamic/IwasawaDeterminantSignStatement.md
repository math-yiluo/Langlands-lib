# Sign of the adjoint determinant on Iwasawa factors of unipotent points

Let `F` be a nonarchimedean local field with valuation ring `𝒪[F]`, and `G`
an affine group scheme over `F`. For a cocharacter `χ : 𝔾_m → G` the dynamic
subgroup functors `parabolic χ`, `centralizer χ` and `unipotent χ`
(`P(χ) = Z(χ) ⋉ U(χ)`) are assumed represented by `iP : P ⟶ G`,
`iZ : Z ⟶ G`, `iU : U ⟶ G`. With finite coordinates `c` of `Lie U`,
`δ := (centralizerAdjointAction hZ hU).determinantCharacter c` is the rational
character `x ↦ det(Ad(x) | Lie U(χ))` of `Z`.

## Integral adjoint position

`AdjointIntegralPosition K ν` holds for a subgroup `K ⊆ G(F)` and a cocharacter
`ν` of `G` when there are finite coordinates `cG` of `Lie G` (rank `N`) such that

- every adjoint matrix `Ad(k)` with `k ∈ K`, i.e.
  `(Lie.adjointRepresentation cG).affineMatrix` at the point
  `AffineWeil.sectionsCoeffEquiv F G k`, has all entries in `𝒪[F]`, and
- every weight projector `GeneralLinear.weightProjector (ν ≫ Ad) a`
  (`a ∈ ℤ`; the matrix of `T^a`-coefficients of `Ad(ν(T))`) has all
  entries in `𝒪[F]`.

Equivalently, `Lie G` has an `𝒪[F]`-lattice that is stable under `Ad(K)` and
graded by the weights of `Ad ∘ ν`. The intended situation, not proved in this
module, is a hyperspecial `K = 𝒢(𝒪[F])` and a cocharacter `ν` that factors
through a split `𝒪[F]`-torus of `𝒢`, with the Lie lattice of `𝒢` as lattice.
Boundedness alone does not suffice: for `SL₂(ℚ₃)`, the diagonal torus and
`K = n̄ SL₂(ℤ₃) n̄⁻¹` with `n̄ = [[1,0],[1/3,1]]`, the units of the torus lie in
`K` (as `t² ≡ 1 mod 3` for `t ∈ ℤ₃ˣ`), but the conclusion below fails for
`χ` the upper triangular cocharacter, `χ' = χ⁻¹` and `n = n̄⁻¹`:
`n = [[1/3,-1],[0,3]] · k` with `k ∈ K`, and `|δ(diag(1/3, 3))| = |1/9| = 9`.

## Statement

`IwasawaDeterminantSignStatement`: let `χ, χ'` be cocharacters of `G` with `χ'`
factoring through `P(χ)` (`ν ≫ iP = χ'`), and let `K` be in integral adjoint
position with `χ'`. If `n ∈ U(χ')(F)` factors as `n = u · iZ(x) · k` with
`u ∈ U(χ)(F)`, `x ∈ Z(F)` and `k ∈ K`, then
`|δ(x)|_F ≤ 1` for the residue-normalized absolute value of `F`.

This is the sign step in the proof that negative Iwasawa heights of points of
opposite unipotent subgroups are positive combinations of simple coroots
(Arthur, *The characters of discrete series as orbital integrals*,
Invent. Math. 32 (1976), Lemma 3.6, whose proof uses the highest weight
vector of a representation and a `K`-invariant norm; here the representation
is `⋀^{dim U} Ad` and the vector is the top exterior power of `Lie U(χ)`).
