# Roots of unity and equivariant characters of `u(K)` through a finite level

Module `Langlands.Endoscopy.Rigid.ClassMap.Elements`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
§3.1 and the proof of Theorem 3.1 (printed p. 571). There `u = lim u_{E/F,n}` and the Galois-invariant characters of
`u_{E/F,n}` are the characters `a · N_{E/F}` with `n ∣ a [E : F]`. Here these facts are used on
`K`-points: for the Library's `U F K`, the projections `levelProj i : U F K →* LevelU i`, and the
characters `levelCharacter i a ha` of `Langlands.Endoscopy.Rigid.Gerbe`.

## Declarations

- `exists_isPrimitiveRoot_units K n hn`: a separably closed field `K` of characteristic `0` has a
  primitive `n`-th root of unity in `Kˣ` for every `n ≠ 0`. It is obtained from
  `HasEnoughRootsOfUnity`.
- `exists_pow_eq_of_pow_eq_one K hζ hy`: if `ζ` is a primitive `n`-th root of unity in `Kˣ` and
  `y ^ n = 1`, then `y = ζ ^ k` for some `k : ℕ` (`IsPrimitiveRoot.eq_pow_of_pow_eq_one`).
- `levelProj_smul` from `LevelTopology` gives Galois equivariance of the projection to each level.
- `exists_eq_levelCharacter_of_comp i l hl`: for `K` separably closed of characteristic `0`, take
  a character `l : LevelU i →* Kˣ` such that `l ∘ levelProj i` is Galois equivariant on `u(K)`.
  Then `l = levelCharacter i a ha` for some `a` and some `ha : n ∣ a · [Γ : N]`.

## Proof of `exists_eq_levelCharacter_of_comp`

The projection `levelProj i` is surjective. This is `levelProj_surjective` of
`Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof`. Therefore the equivariance of
`l ∘ levelProj i` on `u(K)` is equivariance of `l` on `u_{E/F,n}(K)`. Then
`exists_eq_levelCharacter` of `Langlands.Endoscopy.Rigid.ClassMap.Characters` identifies `l`
with a character `a · N_{E/F}`.
