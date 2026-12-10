# Elliptic Cartan subalgebras and compact Cartan subalgebras of `⁰𝔤`

The module `EllipticCartanZeroGroup` relates a θ-stable Cartan subalgebra `𝔥` of split rank `0` of
the Lie algebra `𝔤` of a real reductive group `R` to the compact Cartan subalgebra
`𝔱 = 𝔥 ∩ ⁰𝔤` of the Lie algebra `⁰𝔤` of `⁰G` (the real reductive group `R.zeroReductive hR` for
an inner-type `R`). Here `𝔤 = ⁰𝔤 ⊕ 𝔞_G` with `𝔞_G = R.lieSplitComponent` central
(`isCompl_lieZeroGroup_lieSplitComponent`), `𝔱` is the Lie subalgebra
`𝔥.comap (R.zeroLieInclusion hR)` of `⁰𝔤`, and "split rank `0`" is `R.IsEllipticCartan 𝔥`. This
is the standard picture of a compact Cartan subgroup of `⁰G` (Knapp 1986, §XII.7, printed p. 460;
Harish-Chandra 1966, §41). The proofs are elementary linear algebra and are written for this
module; they follow no particular printed proof.

## `𝔞_G`, `𝔨` and an elliptic Cartan subalgebra

- `lie_eq_zero_of_mem_lieSplitComponent_left`: `[Z, Y] = 0` for `Z ∈ 𝔞_G` and `Y ∈ 𝔤`.
- `lieSplitComponent_le_of_isCartanSubalgebra`: `𝔞_G ⊆ 𝔥` for every Cartan subalgebra `𝔥`. A
  central element normalizes `𝔥`, and `𝔥` is self-normalizing.
- `inf_pSpace_eq_lieSplitComponent`: `𝔥 ∩ 𝔭 = 𝔞_G` when `𝔥` is θ-stable of split rank `0`. The
  split rank is `dim(𝔥 ∩ 𝔭) − dim 𝔞_G`, and `𝔞_G ⊆ 𝔥 ∩ 𝔭`.
- `realKAlgebra_le_lieZeroGroup`: `𝔨 ⊆ ⁰𝔤`. An element of `𝔨` is orthogonal to `𝔞_G` for the
  trace form `involutionTraceForm R.dagger`, whose orthogonal of `𝔞_G` lies in `⁰𝔤`.
- `lieCartan_mem_of_isThetaStableCartan`: `θ Y ∈ 𝔥` for `Y` in a θ-stable `𝔥`.
- `mem_realKAlgebra_of_mem_lieZeroGroup`: `𝔥 ∩ ⁰𝔤 ⊆ 𝔨` for `𝔥` θ-stable of split rank `0`. The
  `𝔭`-component `½(Y − θY)` of `Y ∈ 𝔥` lies in `𝔥 ∩ 𝔭 = 𝔞_G`. If moreover `Y ∈ ⁰𝔤`, that
  component also lies in `⁰𝔤`, because the `𝔨`-component does. Since `⁰𝔤 ∩ 𝔞_G = 0`, it vanishes.
- `lieSplitProjection_zeroLieInclusion` and `lieZeroProjection_zeroLieInclusion`: the projection
  `𝔤 → ⁰𝔤` along `𝔞_G` is a left inverse of the inclusion `⁰𝔤 → 𝔤`.

## The compact Cartan subalgebra `𝔥 ∩ ⁰𝔤` of `⁰𝔤`

- `lieZeroProjection_mem_comap`: for a Cartan subalgebra `𝔥` and `Y ∈ 𝔥`, the `⁰𝔤`-component of
  `Y` lies in `𝔱`. It is `Y` minus its `𝔞_G`-component, and `𝔞_G ⊆ 𝔥`.
- `comapZeroLieInclusion`: the inclusion `𝔱 → 𝔥`, a morphism of real Lie algebras, with
  `coe_comapZeroLieInclusion` and `comapZeroLieInclusion_injective`.
- `isCompactCartan_comap`: **`𝔱` is a compact Cartan subalgebra of `⁰𝔤`**
  (`(R.zeroReductive hR).IsCompactCartan 𝔱`) when `𝔥` is θ-stable of split rank `0`. `𝔱` is
  nilpotent because it embeds into `𝔥`. It is self-normalizing: if `X ∈ ⁰𝔤` normalizes `𝔱`, it
  normalizes `𝔥`, because `𝔥 = 𝔱 + 𝔞_G` with `𝔞_G` central, so `X ∈ 𝔥`. It lies in `𝔨` by
  `mem_realKAlgebra_of_mem_lieZeroGroup`; the involution of `⁰G` is that of `G`
  (`zeroReductive_dagger`).
- `comapZeroProjection`: the projection `q : 𝔥 → 𝔱` along `𝔞_G`, an `ℝ`-linear map, with
  `coe_comapZeroProjection`. `comapZeroProjection_comapZeroLieInclusion`: `q` is a left inverse
  of the inclusion `𝔱 → 𝔥`.

## Roots of `𝔥` and of `𝔱`

The roots of `𝔥` are those of `R.IsCartanRoot` (module `InvariantIntegral`), and the roots of `𝔱`
in `⁰𝔤` are those of `(R.zeroReductive hR).IsRoot` (module `HarishChandraParameter`). Both are
nonzero `ℝ`-linear forms with values in `ℂ` that have a nonzero root space in the complexified
Lie algebra. Write `κ = R.complexZeroLieInclusion hR : ⁰𝔤_ℂ → 𝔤_ℂ`.

- `lie_tmul_eq_zero_of_mem_lieSplitComponent`: `[a ⊗ Z, V] = 0` in `𝔤_ℂ` for `Z ∈ 𝔞_G`.
- `lie_tmul_eq_lie_complexZeroLieInclusion`: `[1 ⊗ Y, V] = [κ(1 ⊗ Y₀), V]`, where `Y₀` is the
  `⁰𝔤`-component of `Y ∈ 𝔤`.
- `isRoot_comp_comapZeroLieInclusion`: **the restriction `α|_𝔱` of a root `α` of a Cartan
  subalgebra `𝔥` is a root of `𝔱`.** Let `V` be a root vector of `α`. Since `[1 ⊗ Y, V]` only
  depends on the `⁰𝔤`-component of `Y`, `α(Y) = α(q Y)` for `Y ∈ 𝔥`, so `α|_𝔱 ≠ 0`. Choose
  `Y₀ ∈ 𝔥` with `α(Y₀) ≠ 0` and `V₀ ∈ ⁰𝔤_ℂ` with `V − κ V₀` central
  (`exists_sub_complexZeroLieInclusion_mem_center`). Then
  `W = α(Y₀)⁻¹ [1 ⊗ q Y₀, V₀]` satisfies `κ W = α(Y₀)⁻¹ [1 ⊗ Y₀, V] = V`. As `κ` is injective and
  preserves brackets, `W` is a nonzero root vector of `α|_𝔱`.
- `isCartanRoot_comp_comapZeroProjection`: **a root `α'` of `𝔱` extends to the root `α' ∘ q` of
  `𝔥`**, which vanishes on `𝔞_G`. If `V'` is a root vector of `α'`, then `κ V'` is a root vector
  of `α' ∘ q`.

## Coroot vectors on a subalgebra of `𝔨`

`R.IsCorootVector 𝔟 α H` says `−Tr(L_{H X}) = Im α(X)` for all `X ∈ 𝔟` (`traceForm`, module
`Parabolic`), and `R.rootPairing 𝔟 λ α = Im λ(H_α)` uses the chosen coroot vector
`H_α = R.corootVector 𝔟 α` (module `HarishChandraParameter`). For a Lie subalgebra `𝔟 ⊆ 𝔨`:

- `neg_traceForm_self_pos`: `−Tr(L_{X X}) > 0` for `0 ≠ X ∈ 𝔨`. Here `X† = −X` and the
  involution `†` is positive (`R.dagger_isPositive`).
- `negTraceFormDual`, `negTraceFormDual_apply`, `isCorootVector_iff`: the linear map
  `H ↦ (X ↦ −Tr(L_{H X}))` from `𝔟` to its dual. `H` is a coroot vector of `α` exactly when this
  map sends `H` to `Im ∘ α`.
- `negTraceFormDual_injective`: the map is injective for `𝔟 ⊆ 𝔨`, by positivity.
- `exists_isCorootVector`: **every form `α` on `𝔟 ⊆ 𝔨` has a coroot vector**, since an injective
  linear map between spaces of the same finite dimension is surjective.
- `corootVector_eq`: `H_α` is the unique coroot vector of `α`.
- `corootVector_add`, `corootVector_neg`: `H_{α+β} = H_α + H_β` and `H_{−α} = −H_α`.
- `rootPairing_add`, `rootPairing_neg`: `⟨λ, α + β⟩ = ⟨λ, α⟩ + ⟨λ, β⟩` and `⟨λ, −α⟩ = −⟨λ, α⟩`.

## Positive systems

- `exists_isCartanPositiveSystem_comap`: let `𝔥` be θ-stable of split rank `0` with a positive
  system `P` (`R.IsCartanPositiveSystem 𝔥 P`), and `λ` a regular form on `𝔱`
  (`IsRegularParameter`). Then there is a positive system `P₀` of `𝔥` such that a form `α'` on
  `𝔱` lies in the positive system `positiveRootsOfForm 𝔱 λ` of `λ` exactly when
  `α'(X) = α(Y)` whenever `X ∈ 𝔱` and `Y ∈ 𝔥` have the same underlying element of `𝔸`, for some
  `α ∈ P₀`. In other words, `α'` is the restriction of some `α ∈ P₀`. The proof takes for `P₀`
  the roots `α ∈ P ∪ −P` with `⟨λ, α|_𝔱⟩ > 0`; `P ∪ −P` is the finite set of all roots of `𝔥`.
  Each root `α` has `⟨λ, α|_𝔱⟩ ≠ 0`, because `α|_𝔱` is a root of `𝔱` and `λ` is regular.
  Negation and additivity of the pairing then give the three conditions of a positive system.
  A positive root `α'` of `λ` is the restriction of the root `α' ∘ q`, which lies in `P₀`.

## References

- Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit determination of the
  characters*, Acta Math. 116 (1966), 1–111, §41.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986, §XII.7, printed p. 460.
