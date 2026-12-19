# The Euclidean realization of the cover from the torus of `R_sc`

Source: J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*,
Math. Ann. 343 (2009), §4.4, p. 146: the space \(\mathfrak a_{R_{sc}}\) is
normalized by the inner product deduced from that of \(\mathfrak a_R\) through
the cover \(A_{R_{sc}}\to A_R\).

The module proves

```
theorem coverArrangement_of_coverLeviTorus
    (h : CoverLeviTorusStatement.{u, v, w, w'}) :
    CoverArrangementStatement.{u, v, w, w'}
```

so the existence of a `CoverArrangement` (module
`Langlands.Endoscopy.Weighted.SimplyConnectedLevi`) follows from the
group-theoretic statement `CoverLeviTorusStatement` (module
`Langlands.Endoscopy.Weighted.CoverArrangementInputs`). The construction is
Euclidean linear algebra; the group theory is all in that statement.

## The construction

Given the data of `CoverArrangementStatement`, the statement `h` provides a
split torus `S`, `fM : S.toGrp ⟶ CL.small`, `τ : S ⟶ V.torus` with finite
relative roots in \(L_{sc}\), centralizer \(R_{sc}\), the two character
conditions, `fM ≫ CL.πR = groupHom τ ≫ V.fM` and `cocharacterMapReal τ`
injective. The proof takes

- `Es := E`, the Euclidean space of the realization of \(D\);
- `A₀s := S` and `i₀s := fM ≫ CL.rIncl`: the torus `S` itself is the split
  torus of \(L_{sc}\) that is realized (a `RootRealization` does not ask for a
  maximal split torus);
- the injective linear map
  `emb := (Rr.space.subtype ∘ₗ Rr.equiv) ∘ₗ cocharacterMapReal (τ ≫ V.f)`
  from \(\mathbb R\otimes X_*(S)\) to `E`, sending `1 ⊗ ν` to
  `Rr.vector (ν ≫ τ ≫ V.f)`;
- the root realization `Rrs` given by `exists_rootRealization` for `emb`
  (below), so that `Rrs.vector ν = emb (1 ⊗ ν)`;
- the Levi torus `Vs` with `torus := S`, `f := 𝟙 S`, `fM := fM`: its fields
  `inLevi`, `fixed` and `centralizer` hold because `groupHom (𝟙 S)` is the
  identity and the automorphism of \(L_{sc}\) is the identity, and
  `injective`, `finiteIndex` are the character conditions of `h`;
- `τ := τ` and `compat` from `h`.

Then `inner_eq` holds because both sides are inner products of the same
vectors: `Rrs.vector (ν ≫ 𝟙 S) = emb (1 ⊗ ν) = Rr.vector (ν ≫ τ ≫ V.f)`.

## Injectivity of `emb`

`cocharacterMapReal (τ ≫ V.f)` is the composite of `cocharacterMapReal τ`
(injective by `h`) and `cocharacterMapReal V.f` (`cocharacterMapReal_comp`),
and `Rr.equiv` is a linear equivalence onto `Rr.space`. The map
`cocharacterMapReal V.f` is injective for every Levi torus:

- `leviTorus_cocharacterMapInt_injective`: for `W : LeviTorus Rr m δ θ`, if
  `ν ≫ W.f = ν' ≫ W.f`, then by `W.inLevi` the composites
  `groupHom ν ≫ W.fM ≫ m` and `groupHom ν' ≫ W.fM ≫ m` agree; `m` is a
  monomorphism (first half of `W.centralizer`, an `IsRepresentedBy`), so
  `groupHom ν ≫ W.fM = groupHom ν' ≫ W.fM`. Hence `ν` and `ν'` have the same
  pairing with every restricted character `restrictCharacter W.fM χ`. By
  `W.finiteIndex` every character `ψ` of `W.torus` has a multiple
  `n • ψ`, `n > 0`, of that form, so `n ⟨ψ, ν⟩ = n ⟨ψ, ν'⟩` and
  `⟨ψ, ν⟩ = ⟨ψ, ν'⟩`. The pairing of a split torus is perfect
  (`latticePairing_isPerfPair_of_split`), so `ν = ν'`.
- `leviTorus_cocharacterMapReal_injective`: \(\mathbb R\) is flat over
  \(\mathbb Z\), so the base change of the injective map of lattices is
  injective (`Module.Flat.lTensor_preserves_injective_linearMap`).

## The root realization through an injective map

`exists_rootRealization`: for a split torus `i : A.toGrp ⟶ G` with finitely
many relative roots and an injective `emb : ℝ ⊗ X_*(A) →ₗ[ℝ] E`, there are a
finite set `R` and `Rr : RootRealization i R` with
`Rr.vector ν = emb (1 ⊗ ν)`. The realization has

- `space := range emb` and `equiv := LinearEquiv.ofInjective emb`;
- `pad := padRoots emb`, the vectors \(\pm e_j\) of the standard orthonormal
  basis \((e_j)\) of `(range emb)ᗮ`; they form a root set
  (`isRootSet_signed`, from `isRootSet_of_unit_signed`: unit vectors closed
  under negation, pairwise orthogonal or equal up to sign) and span
  `(range emb)ᗮ` (`span_padRoots`);
- `R := pad ∪ charVector '' (relative roots)`, where `charVector emb χ` is the
  vector of `range emb` representing evaluation at the character `χ` through
  the Riesz representation (`inner_charVector`:
  `⟪charVector emb χ, emb v⟫ = eval A χ v`). A vector of `range emb` pairing
  with every `emb (1 ⊗ ν)` as `χ` does equals `charVector emb χ`
  (`eq_charVector`, from `eq_of_inner_tmul` and
  `realCocharacter_linearMap_ext`), which gives the field `roots`.

`R` is not claimed to be a root set: `RootRealization` asks this only of
`pad`.
