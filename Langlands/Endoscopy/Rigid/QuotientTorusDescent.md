# Descent of homomorphisms over `K` to quotient tori

Module `Langlands.Endoscopy.Rigid.QuotientTorusDescent`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), proof of
Proposition 5.6 (second assertion), pp. 604–606, compares the refined endoscopic elements
`ṡ_{γ,δ}` attached to two maximal tori of `H̄` that are conjugate over `K`, and uses quotient tori
such as `(T₁ × T₂)/Z` on which homomorphisms are given by prescribing them on points. The module
proves the descent and transport statements needed for this. They are derived lemmas; none is a
numbered statement of the source.

## Setting

`F` is a field and `K` an `F`-algebra that is a field. The statements from
`exists_latticeSection_of_surjective` to `exists_baseChange_descent_iso` assume that `F` has
characteristic `0` and that `K` is a separable closure of `F` (`IsSepClosure F K`);
`comp_innerIso_eq_of_baseChange_comp` and `IsTransportedRefinement.apply_mk_of_conj` assume only
the latter, and `IsTorusProjection.of_conj` neither. `S`, `S'`, `S̄`, `S̄'` are
commutative group schemes over `F`, assumed to be tori where stated (`IsTorus`), and
`q : S ⟶ S̄`, `q' : S' ⟶ S̄'` are homomorphisms; `honto` says that `q` is surjective on `K`-points
(`affinePointsTarget`). `S_K = baseChanged F K S` is the base change, `q_K` the base change of
`q`, `X_*(S_K) = Ylat F K S` the cocharacter lattice, `latticeMap q` the induced map of cocharacter
lattices, `basePointsEquiv` the identification of rational points of `S_K` with `K`-points of `S`,
and `cocharacterEval ν x` the value of a cocharacter `ν` at `x ∈ Kˣ`. For a group scheme `H̄`,
`Int(g)` is the inner automorphism `innerIso g` of `H̄_K` defined by `g ∈ H̄(K)`.

## Contents

- `cocharacterEval_comp_baseChange`: `(c ≫ g)(x)` is the image of `c(x)` under `g`, for a
  cocharacter `c` and a homomorphism `g` over `K`. Proof: unfold `cocharacterEval`.
- `basePointsEquiv_map_baseChange`: `basePointsEquiv` carries the map of rational points induced by
  `q_K` to the map of `K`-points induced by `q`
  (`GaloisPointComparison.baseChangeCoeffEquiv_map`).
- `exists_latticeSection_of_surjective`: if `S`, `S̄` are tori and `q` is surjective on `K`-points,
  there are `n > 0` and a linear map `s : X_*(S̄_K) → X_*(S_K)` with `q_* (s ν) = n • ν` for all
  `ν`. Proof: `exists_section_nsmul_of_onto` (module
  `Langlands.Endoscopy.Rigid.TorusPointFactorization`) applied to the pair `(q, q)`, and
  `s = s₁ + s₂`.
- `baseChange_cancel_of_surjective`: under the same hypotheses and for a torus `V`, two
  homomorphisms `a, b : S̄_K → V_K` with `q_K ≫ a = q_K ≫ b` are equal. Proof: `S̄_K` is split, so
  it suffices to compare `ν ≫ a` and `ν ≫ b` for cocharacters `ν`; multiplication by `n` is
  injective on `X_*(V_K)` (`ylat_smul_injective`) and `n • ν = q_*(s ν)`.
- `exists_baseChange_descent`: let `S`, `S̄`, `S̄'` be tori and `q` surjective on `K`-points. A
  homomorphism `φ : S_K → S'_K` such that `q_K(x) = 1` implies `q'_K(φ(x)) = 1` for every rational
  point `x` of `S_K` (hypothesis `hker`) has a descent `φ̄ : S̄_K → S̄'_K` with
  `q_K ≫ φ̄ = φ ≫ q'_K`.
- `exists_baseChange_descent_iso`: if moreover `S'` is a torus, `q'` is surjective on `K`-points,
  `φ` is an isomorphism, and `φ⁻¹` satisfies the corresponding kernel condition, then the descent
  is an isomorphism `φ̄ : S̄_K ≅ S̄'_K` with `q_K ≫ φ̄ = φ ≫ q'_K`. Proof: descend `φ` and `φ⁻¹`
  separately; both composites are identities by `baseChange_cancel_of_surjective`.
- `comp_innerIso_eq_of_baseChange_comp`: let `S̄` be a torus, `q` surjective on `K`-points,
  `j : S̄ → H̄` and `j' : S̄' → H̄` homomorphisms into an affine group scheme `H̄`,
  `φ̄ : S̄_K → S̄'_K`, and `g ∈ H̄(K)`. If `q_K ≫ j_K ≫ Int(g) = (q_K ≫ φ̄) ≫ j'_K`, then
  `j_K ≫ Int(g) = φ̄ ≫ j'_K`. Proof: `K` is infinite and `S̄_K` is a split torus, hence integral
  with dense rational points (`IsTorus.hasDenseRationalPoints_of_finiteGaloisSplitting`), so two
  homomorphisms out of `S̄_K` agreeing on rational points are equal
  (`hom_ext_of_denseRationalPoints`); every rational point of `S̄_K` is `q_K` of a rational point
  of `S_K`, where the hypothesis applies.
- `IsTorusProjection.of_conj`: if `p` is the canonical projection `X_*(T_K) → π₁(H)` for the
  maximal torus `j : T → H` (`IsTorusProjection`), `φ : T'_K ≅ T_K` is an isomorphism and
  `g ∈ H(K)` satisfies `j'_K ≫ Int(g) = φ ≫ j_K`, then `ν ↦ p(ν ≫ φ)` is the canonical projection
  for `j' : T' → H`. Proof: if `g₀` and `e` witness `IsTorusProjection` for `j`, then `g₀ g` and
  `φ ≫ e` witness it for `j'`, using `Int(g₀ g) = Int(g) ≫ Int(g₀)` (`innerIso_mul_hom`).
- `IsTransportedRefinement.apply_mk_of_conj`: let `ṡ_S` and `ṡ_{S'}` be the images of
  `ṡ ∈ Z(Ĥ̄)⁺` for maximal tori `j̄ : S̄ → H̄` and `j̄' : S̄' → H̄` (`IsTransportedRefinement`). If
  `φ̄ : S̄'_K ≅ S̄_K` and `g ∈ H̄(K)` satisfy `j̄'_K ≫ Int(g) = φ̄ ≫ j̄_K`, then
  `ṡ_{S'}(ν) = ṡ_S(ν ≫ φ̄)` for every cocharacter `ν` of `S̄'_K`, both sides evaluated at the
  classes in `Ȳ_+`. Proof: by `IsTorusProjection.of_conj` and the uniqueness of the canonical
  projection of a maximal torus (`IsTorusProjection.unique`, module
  `Langlands.Endoscopy.Rigid.TorusProjection`), the projection for `j̄'` is `ν ↦ p(ν ≫ φ̄)`, where
  `p` is the projection for `j̄`.

## Proof of `exists_baseChange_descent`

1. By `exists_latticeSection_of_surjective` there are `n > 0` and `s` with `q_* (s ν) = n • ν`.
   Put `g = φ ≫ q'_K : S_K → S̄'_K`.
2. Kernel condition on cocharacters: for a cocharacter `y` of `S_K` and `x ∈ Kˣ`, if
   `(q_* y)(x) = 1` then `(y ≫ g)(x) = 1`. This is `hker` applied to the rational point
   corresponding to `y(x)`, using `cocharacterEval_comp_baseChange`. Consequently
   `q_* y = 0` implies `y ≫ g = 0`, since a cocharacter of the torus `S̄'_K` is determined by its
   values on `Kˣ` (`cocharacterEvalHom_injective`).
3. For every cocharacter `ν` of `S̄_K`, `s ν ≫ g` takes the value `1` at all `n`-th roots of unity
   (by step 2, as `(q_*(s ν))(x) = ν(x^n)`), so it is `n • w` for some `w`
   (`exists_eq_zsmul_of_cocharacterEval_eq_one`). Since multiplication by `n` is injective, this
   defines a linear map `l : X_*(S̄_K) → X_*(S̄'_K)` with `n • l ν = s ν ≫ g`.
4. `S̄_K` is split (`AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure`), so `l`
   is the cocharacter map of a homomorphism `φ̄` (`exists_hom_of_cocharacterMap`).
5. `q_K ≫ φ̄ = g` is checked on cocharacters `ν` of the split torus `S_K`, after multiplying by `n`:
   `n • (ν ≫ q_K ≫ φ̄) = s(q_* ν) ≫ g`, and `s(q_* ν) − n • ν` lies in the kernel of `q_*`, so by
   step 2 `s(q_* ν) ≫ g = n • (ν ≫ g)`.
