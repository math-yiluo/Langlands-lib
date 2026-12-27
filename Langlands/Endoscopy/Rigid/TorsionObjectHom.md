# Morphisms of `𝒯` into the object `[V[n] → V]` of a torus

Module `Langlands.Endoscopy.Rigid.TorsionObjectHom`.

## Source

Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §3.2 and §4:
the category `𝒯` has as objects the injections `[Z → S]` of a finite multiplicative group `Z` into
a torus `S`, and as morphisms the homomorphisms of tori `S → S'` carrying `Z` into `Z'`. For a torus
`V` and `n ≥ 1`, `[V[n] → V]` is such an object. The module proves that any homomorphism
`f : S → V` defines a morphism `[Z → S] → [V[n] → V]` once `n` kills `Z`, together with the map of
quotient tori that goes with it. This is a derived lemma used in the proof of Proposition 5.6
(second assertion), where a pairing on a quotient torus `V` is compared with the pairing on
`[Z → S]` by functoriality; it is not a numbered statement of the source.

## Setting

`F` is a field of characteristic `0` and `K` a separable closure of `F`. An object of `𝒯` is a
`TorusObject F`: group schemes `Z`, `S`, `S̄` with homomorphisms `z : Z → S` and `q : S → S̄`; validity
(`TorusObject.IsValid K`) says that `S` and `S̄` are tori, `z` is a monomorphism, `Z` is finite, `q`
is onto on `K`-points and its kernel on `K`-points is `Z(K)`. `torusTorsionObject V n` is the object
`[V[n] → V]`, whose quotient map is multiplication by `n` on `V`.

## Contents

- `exists_torusTorsionObject_hom`: let `X = [Z → S]` be a valid object, `V` a torus,
  `f : S → V` a homomorphism and `n` a natural number with `x ^ n = 1` for every point `x` of `Z`
  (over every `F`-scheme). Then there are `g : Z → V[n]` with `z ≫ f = g ≫ ι` (`ι : V[n] → V` the
  inclusion) and `f̄ : S̄ → V` with `q ≫ f̄ = f ≫ [n]`.

## Proof

The map `g` comes from `torusTorsionObject_factor`: `z ≫ f` takes values in the `n`-torsion,
because `(x ≫ z ≫ f) ^ n = x ^ n ≫ z ≫ f = 1` (`MonObj.pow_comp`, `MonObj.one_comp`).

The map `f̄` comes from `exists_hom_factor_of_points` (module
`Langlands.Endoscopy.Rigid.TorusPointFactorization`), applied with both given maps equal to `q`
and both target maps equal to `f ≫ [n]`. Surjectivity holds because `q` is onto on `K`-points. For
the kernel condition, `q(x) q(y) = 1` puts `xy` in the kernel of `q` on `K`-points, which is `Z(K)`
by validity; for `w = z(y)` with `y ∈ Z(K)`, `comp_groupHom_comp_nsmul` rewrites `(f ≫ [n])(w)` as
`f(z(y)) ^ n`, which is `1` by the first step.
