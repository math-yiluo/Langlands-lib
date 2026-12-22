# Fact 4.1 of Kaletha 2016: norm-zero representatives of `Ȳ_{+,tor}`

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), Fact 4.1 (printed p. 578), first assertion.

The theorem `Langlands.Endoscopy.Rigid.ybarPlusTorNorm` proves the statement
`Langlands.Endoscopy.Rigid.YbarPlusTorNormStatement` of
`Langlands.Endoscopy.Rigid.TateNakayamaStatement`: let `K/F` be a Galois extension,
`X = [Z → S]` with `q : S → S̄` a valid torus object (`TorusObject.IsValid`: `S`, `S̄` are
tori and `q` is surjective on `K`-points, among other conditions), and `i` a level whose
subgroup `Gal(K/E)` acts trivially on `Ȳ = X_*(S̄_K)`. Write
`N = Σ_{τ ∈ Γ_{E/F}} τ`, computed with chosen representatives `Quotient.out τ`. Then

1. every class in `Ȳ_{+,tor}` (the torsion of `Ȳ_+ = Ȳ / I Y`) has a representative `ȳ` with
   `N ȳ = 0`;
2. every `ȳ ∈ Ȳ` with `N ȳ = 0` has torsion class in `Ȳ_+`.

## Auxiliary declarations

In the namespace `Langlands.Endoscopy.Rigid.YbarPlusTorNorm`:

- `levelNorm i S`: the endomorphism `N` of `X_*(S_K)`, with `levelNorm_apply`.
- `levelNorm_torusAction`: if `Gal(K/E)` acts trivially, then `N(σx) = N x` for every
  `σ ∈ Gal(K/F)`. Right multiplication by the class of `σ` permutes `Γ_{E/F}`, and the
  representatives of `τσ` and `τ` times `σ` differ by an element of `Gal(K/E)`.
- `levelNorm_eq_zero_of_mem`: consequently `N` vanishes on `I Y`, which is spanned by the
  elements `σ(q y) − q y`.
- `baseChange_surjective`: surjectivity of `q` on `K`-points, transported to the `K`-points of
  the base change `q_K : S_K → S̄_K`.

## Proof

The lattice `Ȳ` is torsion-free (`RationalCocharacterLift.torsionFree_cocharacterLattice`).

1. Let `y ∈ Ȳ_{+,tor}` and choose any representative `ȳ`. Some `a ≠ 0` has `a ȳ ∈ I Y`, so
   `a N ȳ = N(a ȳ) = 0` and hence `N ȳ = 0` because `Ȳ` is torsion-free.
2. Let `N ȳ = 0`.
   - If `K` has a unit different from `1`, apply
     `RationalCocharacterLift.exists_cocharacterMapInt_eq_smul` over `K` to `q_K` (which is
     surjective on `K`-points by `baseChange_surjective`): there are `m ≠ 0` and `λ ∈ Y` with
     `q λ = m ȳ`. Then
     `|Γ_{E/F}| · m ȳ = Σ_τ (q λ − τ(q λ)) + N(q λ)`, where `N(q λ) = m N ȳ = 0` and each
     `q λ − τ(q λ)` lies in `I Y`. So `|Γ_{E/F}| · m` kills the class of `ȳ`.
   - Otherwise every unit of `K` is `1`, so `K = 𝔽₂` and every `σ ∈ Gal(K/F)` is the identity.
     Then `N ȳ = |Γ_{E/F}| · ȳ`, so `|Γ_{E/F}| ȳ = 0` and the class of `ȳ` is torsion.
