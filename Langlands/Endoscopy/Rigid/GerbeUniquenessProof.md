# Uniqueness of the canonical extension of `Γ` by `u`

Module `Langlands.Endoscopy.Rigid.GerbeUniquenessProof`, namespace
`Langlands.Endoscopy.Rigid`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016),
559–632, §3.2 (printed p. 572): since `H²(Γ, u)` classifies extensions of `Γ` by `u` with a
continuous section up to isomorphism, the extension with the canonical class `ξ` is unique up
to isomorphism. The statement proved is `CanonicalExtensionUniquenessStatement` of
`Langlands.Endoscopy.Rigid.GerbeStatement`: for a local field `F` of characteristic `0` with
separable closure `K` and local invariant `inv` (`IsLocalInvariant F K inv`), any two
extensions `W`, `W'` with `W.IsCanonical inv` and `W'.IsCanonical inv` admit a group
isomorphism `W ≃* W'`, continuous with continuous inverse, restricting to the identity on
`u(K)` and inducing the identity on `Γ`.

## Declarations

- `finite_crossedHom_levelU (hinv : IsLocalInvariant F K inv) (harch) (i : Level F K)`: the
  locally constant crossed homomorphisms `z : Γ → u_{E/F,n}(K)`
  (`z(στ) = z(σ) · σ z(τ)`) are finitely many, given that `Γ` is finite when `F ≅ ℝ` or `ℂ`
  (hypothesis `harch`).
- `canonicalExtensionUniqueness_of (hL : LevelSecondCohomologyStatement) (hfinΓ) (hadd)`:
  `CanonicalExtensionUniquenessStatement` follows from `LevelSecondCohomologyStatement`, from
  finiteness of `Γ` for archimedean `F` (`hfinΓ`) and from additivity of every local invariant
  (`hadd`).
- `canonicalExtensionUniqueness_of_levelSecondCohomology (hL : LevelSecondCohomologyStatement)`:
  `CanonicalExtensionUniquenessStatement` follows from `LevelSecondCohomologyStatement` alone.
- `canonicalExtensionUniqueness : CanonicalExtensionUniquenessStatement`: the statement itself,
  from `levelSecondCohomology` of `Langlands.Endoscopy.Rigid.LevelSecondCohomology`.

## Proofs

`finite_crossedHom_levelU` treats the two constructors of `IsLocalInvariant`. For a
nonarchimedean local field `F`, the representation `levelRep i` of
`Langlands.Endoscopy.Rigid.LevelCocycles` (the Galois module `u_{E/F,n}(K)` written
additively) is smooth and finite, and its order is nonzero in `F` (characteristic `0`), so
`H¹(Γ, u_{E/F,n})` is finite by `Langlands.GaloisCohomology.Local.finite_cohomology`. By
`finite_crossedHom_of_finite_cohomology` the additive crossed homomorphisms
`Γ → levelRep i` are finitely many, and `z ↦ Additive.ofMul ∘ z` maps the multiplicative ones
injectively to them. For archimedean `F` the group `Γ` is finite, hence so is the set of all
maps `Γ → u_{E/F,n}(K)`.

`canonicalExtensionUniqueness_of` applies `exists_mulEquiv_of_isCanonical` of
`Langlands.Endoscopy.Rigid.GerbeUniqueness`. `K` is separably closed (`IsSepClosure`) and of
characteristic `0` (`IsLocalInvariant.charZero_sepClosure`). Its three hypotheses are:
the finiteness of crossed homomorphisms, `finite_crossedHom_levelU`; the vanishing criterion,
the forward direction of the first half of `LevelSecondCohomologyStatement` (a locally
constant `2`-cocycle all of whose pairings with the characters `a · N_{E/F}` have invariant `0`
is a coboundary); and the difference of two classes with equal invariant `q`, which has
invariant `q - q = 0` by `HasInvariant.mul_inv`, using `inv (x - y) = inv x - inv y` derived
from `hadd`.

`canonicalExtensionUniqueness_of_levelSecondCohomology` supplies the two remaining hypotheses
of `canonicalExtensionUniqueness_of` from `Langlands.Endoscopy.Rigid.ArchimedeanGalois`:
`ArchimedeanGalois.finite_of_archimedean` (the Galois group of a separable closure of a field
isomorphic to `ℝ` or `ℂ` is finite) and `IsLocalInvariant.map_add` (every local invariant is
additive).

`canonicalExtensionUniqueness` applies `canonicalExtensionUniqueness_of_levelSecondCohomology`
to `levelSecondCohomology`, the proof of `LevelSecondCohomologyStatement` (Kaletha 2016, proof
of Theorem 3.1: the computation of `H²(Γ, u_{E/F,n})` by local Tate duality).
