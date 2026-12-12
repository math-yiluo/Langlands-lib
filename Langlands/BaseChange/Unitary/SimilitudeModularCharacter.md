# The modular character of a unitary similitude group

Let `C : SimilitudeModel S n` be a local model of a unitary similitude group, with
coefficient algebras `B_w` indexed by `w ∈ C.unitary.W`, the conjugation `w ↦ w̄` of the
components, multiplier ring `S`, similitude group `C.G`, hyperspecial level `C.K`, diagonal
torus `C.T` and upper unipotent radical `C.N`. The module proves that the modular character
`Δ = modularCharacter : C.G →* ℝ≥0` (Mathlib, `MeasureTheory.Group.ModularCharacter`) is
trivial as soon as some unit `s ∈ Sˣ` has scalar powers `C.scalar s ^ m` tending to `0`
(`SimilitudeModel.modularCharacter_eq_one_of_scalar_tendsto_zero`). It follows that the volume-one Haar measure
`C.normalizedHaar` is right invariant (`SimilitudeModel.normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero`).
For an `UnramifiedSimilitudeDatum D` over a non-archimedean local field `F`, such units exist
for both `D.base` and `D.upper`.

The route uses the Iwasawa decomposition `C.G = C.B · C.K` of the Library
(`SimilitudeModel.exists_mul_mem_B`, with `SimilitudeModel.mem_B_iff`: every element of
`C.B` is `t u` with `t ∈ C.T`, `u ∈ C.N`). It does not use a Cartan decomposition. The modular character is trivial on each
factor: on `C.K` because it is compact, on `C.N` because conjugation by a contracting torus
element moves any element of `C.N` into `C.K`, and on `C.T` by an argument with the longest
Weyl element.

The local-field Iwasawa decomposition is given in J. Tits,
*Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, Part 1 (1979),
§3.3.2, p. 51. The Library proves the decomposition for these matrix models
componentwise in `Langlands.BaseChange.Unitary.SimilitudeIwasawa`.

## General facts

For a locally compact topological group `G`:

* `modularCharacter_eq_one_of_forall_commute`: `Δ(z) = 1` for central `z`. Right translation
  by `z` equals left translation by `z`, which fixes the Haar measure, so the scalar factor
  given by `modularCharacterFun_eq_haarScalarFactor` is `haarScalarFactor μ μ = 1`.
* `modularCharacter_conj`: `Δ(a x a⁻¹) = Δ(x)`, since `Δ` is a homomorphism to a
  commutative monoid.
* `tendsto_units_of_tendsto`: in a topological monoid `M`, a sequence of units converges to
  `a` in `Mˣ` when the values converge to `a` and their inverses converge to `a⁻¹` (the
  topology of `Mˣ` is induced by `Units.embedProduct`).

## Entrywise conjugation and the Weyl element

* `conjugationMatrix`: the ring endomorphism `A ↦ (c_w(A_{w̄}))_w` of the coordinate algebra,
  given by `mapCoefficients` with the coefficient conjugation. `conjugation_scalar` and
  `c_scalar`: it fixes the scalars `C.scalar s`.
* `conjugationHom`: the induced endomorphism of `C.G` (via `SimilitudeModel.map`), which keeps
  the multiplier; it is an involution (`conjugationHom_conjugationHom`) and continuous
  (`continuous_conjugationHom`), hence a continuous automorphism `conjugationEquiv : C.G ≃ₜ* C.G`.
* `modularCharacter_conjugationHom`: `Δ` is invariant under it, by
  `Langlands.Aubert.General.modularCharacter_continuousMulEquiv` (a continuous automorphism
  preserves the modular character).
* `antidiagonalUnit`: the antidiagonal form matrix `J` (entries `1` when `i.rev = j`) in every
  component, a unit with `J² = 1` (`antidiagonalUnit_mul_self`) and `J^* = J`
  (`adjoint_antidiagonalUnit`). `weylElement`: the similitude `(J, 1)`, of multiplier one; it
  represents the longest Weyl element.
* `adjoint_eq_of_isDiag`: on componentwise diagonal matrices the adjoint is
  `A^* = J · conjugationMatrix(A) · J⁻¹`. Indeed the adjoint is componentwise
  `J · (conjugate transpose of A) · J⁻¹`, and a diagonal matrix equals its transpose.

## The three factors of the Iwasawa decomposition

The standing hypotheses here are `[IsTopologicalRing S] [T2Space S] [NeZero n]`.

* `modularCharacter_eq_one_of_mem_K`: `Δ = 1` on `C.K`, a compact open subgroup
  (`Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen`).
* Torus. `matrixUnit_mul_weyl_conj`: for `t ∈ C.T` with multiplier `λ`, the element
  `t · (w₀ · t̄ · w₀⁻¹)`, with `t̄ = conjugationHom t` and `w₀ = weylElement`, has matrix
  `t · J t̄ J⁻¹ = t t^* = λ`, the scalar matrix of the multiplier (by `adjoint_eq_of_isDiag`
  and the similitude equation). It is therefore central. `modularCharacter_eq_one_of_mem_T`:
  by `modularCharacter_eq_one_of_forall_commute`, `modularCharacter_conj` and
  `modularCharacter_conjugationHom`, `Δ(t)² = 1`, so `Δ(t) = 1` in `ℝ≥0`.
* Unipotent radical. `contractionMatrix y = diag(y^{n-1}, …, y, 1)` in every component (with
  scalar entries `C.scalar y`); `contraction_mem`: for a unit `y` it is a similitude of
  multiplier `y^{n-1}`, giving a homomorphism `contraction : Sˣ →* C.G`.
  `contraction_conj_entry`: conjugation by `contraction y` multiplies the `(i, j)` entry by
  `y^{(n-1-i)} y^{-(n-1-j)} = y^{j-i}`. `tendsto_contraction_conj_val` and
  `tendsto_contraction_conj`: for `v ∈ C.N` (upper unipotent in every component) and `s` as
  above, `contraction(s^m) · v · contraction(s^m)⁻¹ → 1` as `m → ∞`. The diagonal entries
  are `1`, the entries below the diagonal are `0`, and the entry `(i, j)` with `i < j` is
  `(C.scalar s)^{m(j-i)} v_{ij} → 0`. The convergence is checked through the closed embedding
  `SimilitudeModel.isClosedEmbedding_toPi` into `∏_w GL_n(B_w)`, with
  `tendsto_units_of_tendsto` applied to `v` and `v⁻¹ ∈ C.N`.
  `modularCharacter_eq_one_of_mem_N`: since `C.K` is open, some conjugate of `v` lies in
  `C.K`, and `Δ(v) = Δ(conjugate) = 1`.

## Unimodularity

* `modularCharacter_eq_one_of_scalar_tendsto_zero`: for `g ∈ C.G`, choose `k ∈ C.K` with `g k = t u ∈ C.B`; then
  `Δ(g) Δ(k) = Δ(t) Δ(u) = 1` and `Δ(k) = 1`.
* `normalizedHaar_isMulRightInvariant_of_scalar_tendsto_zero`: with the Borel structure
  `SimilitudeModel.borelMeasurableSpace`, `C.normalizedHaar` is a regular Haar measure, so
  `map (· * g) C.normalizedHaar = Δ(g) • C.normalizedHaar = C.normalizedHaar`
  (`isMulLeftInvariant_eq_smul_of_regular`, `modularCharacterFun_eq_haarScalarFactor`).

## Unramified data

For `D : UnramifiedSimilitudeDatum F n` over a non-archimedean local field `F` of
characteristic zero:

* `UnramifiedSimilitudeDatum.exists_tendsto_base_scalar_pow`: a nonzero `x ∈ F` of valuation
  less than one (`Valuation.IsNontrivial.exists_lt_one`) has `x^m → 0`
  (`Langlands.LocalField.valuation_lt_one_iff_tendsto_pow`), hence
  `D.base.scalar x ^ m → 0` by continuity of `D.base.scalar`.
* `UnramifiedSimilitudeDatum.exists_tendsto_upper_scalar_pow`: the image of `x` in
  `D.extension.L` does the same for `D.upper`, by continuity of the coefficient extension and
  `coefficientExtend_scalar`.
