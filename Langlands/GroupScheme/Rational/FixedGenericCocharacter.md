# A fixed generic cocharacter of a maximal split torus

Let `s : S → G` be a maximal split torus of a connected reductive group `G` over a field `k`
and `δ` an automorphism of `G`. This module shows that `δ` followed by conjugation by a
suitable rational point `g ∈ G(k)` preserves `S` and fixes a cocharacter of `S` that vanishes
on no relative root (`exists_twist_fixed_generic`). Mathematically this says that
`Int(g) ∘ δ` preserves `S` and the minimal parabolic subgroup attached to that cocharacter, a
normalization of the twisting automorphism used for the relative root datum of a twisted group
(Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), §2.1). The
module states and proves only the cocharacter form: it works with cocharacters and the signs of
the roots on them, not with parabolic subgroups.

## Main declarations

All declarations are in the namespace `Langlands.GroupScheme.FixedSubtorusReflection`; `s` is
a monomorphism from a torus `S`, `D` reflection data for `s`, and `⟨β, ν⟩` denotes
`latticePairing S β ν`.

* `exists_coroot_combination D hcompl ν`: if the real cocharacter space is the sum of the
  central directions and the real span of the coroots (`hcompl`), then for every cocharacter
  `ν` there are integers `c_α` such that `y = Σ_α c_α α^∨` has the same sign as `ν` on every
  root on which `ν` does not vanish.
* `exists_fixed_of_coroot_combination D σS e he hcoe c h0 hsign`: for an automorphism `σS` of
  `S` permuting the roots (through `e`) and the coroots compatibly, an integral coroot
  combination `y` vanishing on no root, whose sign on `β` equals its sign on `e β` for every
  root `β`, yields a `σS`-fixed cocharacter `z` vanishing on no root.
* `exists_fixed_generic_cocharacter hG hs σ σS hσ ν hν0 hνσ`: for a maximal split torus `s` of
  a connected reductive `G` and an automorphism `σ` of `G` acting on `S` through `σS`, a
  cocharacter `ν` vanishing on no root whose set of positive roots is `σS`-stable (`hνσ`)
  yields a `σS`-fixed cocharacter vanishing on no root.
* `rootForm s x y = Σ_β ⟨β, x⟩ ⟨β, y⟩`, summed over the relative roots: an integral symmetric
  positive semidefinite form on cocharacters. Its lemmas: `comp_normalizingAut_single` (the
  reflection representative of `α` acts on cocharacters by `y ↦ y - ⟨α, y⟩ α^∨`),
  `rootForm_comp` (invariance under automorphisms of `S` induced by automorphisms of `G`),
  `rootForm_comm`, `rootForm_sub_smul_left`, `rootForm_sub_smul_right`,
  `two_mul_rootForm_le` (`2 B(x, y) ≤ B(x, x) + B(y, y)`), `rootForm_self_nonneg`, and
  `four_le_rootForm_coroot` (`B(α^∨, α^∨) ≥ 4`, from the term `⟨α, α^∨⟩² = 4`).
* `exists_normalizing_sign_eq D hS ν ν' hν hν'`: **chambers are conjugate under rational
  normalizing points.** For two cocharacters `ν`, `ν'` vanishing on no root, some rational
  point `n` of `G` normalizing `S`, acting on `S` by `τ`, makes `ν' ≫ τ` positive on exactly the
  roots on which `ν` is positive.
* `exists_twist_fixed_generic hG hs δ`: there are a rational point `g` and an automorphism
  `σS` of `S` with `s ≫ δ ≫ Int(g) = σS ≫ s`, and a `σS`-fixed cocharacter of `S` vanishing on
  no relative root.

## Proofs

**`exists_coroot_combination`.** Write `1 ⊗ ν = x + Σ_α r_α (1 ⊗ α^∨)` with `x` central (so
every root vanishes on `x`) and real `r_α`; then `⟨β, ν⟩ = Σ_α r_α ⟨β, α^∨⟩` for every root
`β`. Let `B = Σ_{β,α} |⟨β, α^∨⟩|` and choose an integer `K > B`. Put `c_α = ⌊K r_α⌋`. Since
`|c_α - K r_α| ≤ 1`, we get `|⟨β, Σ_α c_α α^∨⟩ - K ⟨β, ν⟩| ≤ B < K`, while `|K ⟨β, ν⟩| ≥ K`
when `⟨β, ν⟩ ≠ 0`, so the signs agree.

**`exists_fixed_of_coroot_combination`.** Let `N` be the order of the permutation `e` and set
`z = Σ_{i < N} σS^i(y)`. Then `z` is `σS`-fixed because `σS^N(y) = y`: the coroots are permuted
by `σS` through `e`, and `e^N = 1`. For each root `β`, `⟨β, z⟩ = Σ_{i < N} ⟨e^i β, y⟩`, a sum of
nonzero integers which all have the same sign by `hsign`, hence nonzero.

**`exists_fixed_generic_cocharacter`.** Take reflection data `D` for `s`
(`relativeRootReflectionExistence`). By `relativeRealCoroot` the roots are finite, the
coroots of reflection data are unique, and the real cocharacter space is the sum of the
central directions and the coroot span. Uniqueness gives the `σS`-equivariance of the coroots
(`coroot_transport`, in `Langlands.GroupScheme.Rational.FixedSubtorusReflections`). Apply
`exists_coroot_combination` to `ν` and then `exists_fixed_of_coroot_combination`; `hνσ`
provides the sign condition.

**`exists_normalizing_sign_eq`.** Over all rational normalizing points `n` with induced
automorphism `τ`, the integers `rootForm s (ν' ≫ τ) ν` are bounded by
`B(ν', ν') + B(ν, ν)` (`two_mul_rootForm_le` and the invariance `rootForm_comp`), so some `(n, τ)`
attains the maximum. Let `x = ν' ≫ τ`, let `β` be a root, `a = ⟨β, ν⟩`, `b = ⟨β, x⟩`, and
`R = B(β^∨, ν)`, `Q = B(β^∨, β^∨) ≥ 4`. Composing with the reflection representative of `β`
replaces `x` by `x - b β^∨`, so maximality gives `b R ≥ 0`; invariance of the form under the
reflection gives `2 R = a Q`. If `a b < 0` then `b (2R) = a b Q < 0`, a contradiction; hence
`a` and `b` have the same sign.

**`exists_twist_fixed_generic`.** By the conjugacy of maximal split tori
(`maximalSplitTorusConjugacy`), `s ≫ δ` is conjugate to `s` by a rational point `g`, so
`δ ≫ Int(g)` acts on `S` by an automorphism `σS₀`. Choose a cocharacter `ν` vanishing on no
root (`IsSplitTorus.exists_genericCocharacter`); then `ν ≫ σS₀` also vanishes on no root. By
`exists_normalizing_sign_eq` there is a rational normalizing point `n` with automorphism `τ`
such that `ν ≫ σS₀ ≫ τ` has the same positive roots as `ν`. With `σS = σS₀ ≫ τ`, the twist
`δ ≫ Int(n g)` acts on `S` by `σS`, and `ν` satisfies the hypothesis of
`exists_fixed_generic_cocharacter`, which yields the fixed cocharacter.
