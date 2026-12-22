# Associated cocharacters over a separable closure

The module `Langlands.Endoscopy.Weighted.AssociatedCocharacterData` makes two definitions and
states one proposition, `AssociatedCocharacterDataStatement`, which it does not prove. It
formalizes what is used of the cocharacters associated to a nilpotent element in the sense of
Jantzen, *Nilpotent orbits in representation theory*, in *Lie Theory*, Progress in Mathematics 228
(2004) (source `jantzen-2004-nilpotent-orbits-lie-theory`, SHA-256
`2b8f3570af54070c176c0eb16cfe6767b613032deb2d3dec0c4f5c8c303c1ff3`), §5, and Premet, *Nilpotent
orbits in good characteristic and the Kempf–Rousseau theory*, J. Algebra 260 (2003) (source
`premet-2003-nilpotent-orbits-good-characteristic`, SHA-256
`db6a8570be6efbe3ecbe4b12784b8c1ee59b1ffbf32d51c96cc9ef6ddcf3a457`). Page numbers below are
printed page numbers.

## Definitions

Let `k ⊆ L` be fields, `G` an affine group scheme over `k` and `G_L` its base change
`(GroupScheme.baseChange (algebraBaseMap k L)).obj G`.

* `baseChange_isAffineHom` (a theorem, used as a local instance): `G_L` is affine over `L`.
* `lieBaseChange k L G X` is the image `X_L ∈ Lie(G_L)(L)` of `X ∈ Lie(G)(k)`: the image of `X` in
  `Lie(G)(L)` under `Algebra.ofId k L`, transported by the inverse of
  `Lie.kernelBaseChangeLinearEquiv k L G L`.
* `IsAssociatedCocharacterData k L G X φ`, for a cocharacter `φ : 𝔾_m ⟶ G_L` over `L`, is the
  conjunction of four conditions. Write `P(φ)` for the parabolic subgroup
  `Dynamic.parabolic φ` and `P(φ)(L)` for its points over `𝟙 (Spec L)`.
  1. `X_L ∈ weightSpace φ (Gm.powerHom _ 2)`: `X_L` has weight `2`.
  2. For every `i < 0` and every `c` in the weight space of `φ` of the character `t ↦ t ^ i`,
     `⁅c, X_L⁆ = 0` implies `c = 0`.
  3. For every automorphism `α : G_L ≅ G_L` with `Lie.targetMapLinear α.hom L X_L = c • X_L` for
     some unit `c ∈ Lˣ`, there is `g ∈ P(φ)(L)` with `φ ≫ α.hom = φ ≫ (G_L.innerIso g).hom`.
  4. For every `σ : L ≃ₐ[k] L` there is `g ∈ P(φ)(L)` such that the Galois transport
     `transportCocharacter (algebraBaseMap k L) (galoisBaseMap k L σ) (galoisBaseMap_over k L σ) G φ`
     equals `φ ≫ (G_L.innerIso g).hom`.

## Statement

`AssociatedCocharacterDataStatement`: let `k` be a finite field, `G` a connected reductive group
over `k` with `WaldspurgerGood N (ringChar k)` and
`splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ N` (absolute rank at most
`N`), and `L` a field with `[Algebra k L] [IsGalois k L] [IsSepClosed L]`, i.e. a separable
closure of `k`. For every `X ∈ Lie(G)(k)` that is nilpotent in the sense that
`X ∈ Geometry.Building.cocharacterPositiveLie ν` for some cocharacter `ν : 𝔾_m ⟶ G` over `k`,
there is a cocharacter `φ : 𝔾_m ⟶ G_L` with `IsAssociatedCocharacterData k L G X φ`. The
hypotheses on `k`, `G` and `X` are those of `GradedAssociatedCocharacterStatement` in the module
`Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter`, without the action of `μ_m`.

## Relation to the sources

Since `k` is finite, hence perfect, the separable closure `L` is algebraically closed, so the
theory of Jantzen, §5 and Premet applies to `G_L` and `X_L`. The prime `p = ringChar k` is good
for `G`: `WaldspurgerGood` gives `p > 3(h - 1)` for the largest Coxeter number `h` of a simple
factor of the root system of `G` (`Ngo.coxeterBound`, one plus the largest root height), and
every bad prime of a simple factor is smaller than this bound.

A cocharacter `φ` of `G_L` is *associated* to `X_L` (Jantzen, §5.3, p. 49) if `X_L ∈ 𝔤(2; φ)` and
there is a Levi subgroup `M` of `G_L` such that `X_L` is distinguished nilpotent in `Lie(M)` and
`φ` takes values in the derived group of `M`. In good characteristic such cocharacters exist
(Jantzen, Lemma 5.3(a), p. 49), and two of them are conjugate under `C_G(X_L)°` (Lemma 5.3(b)).
The proposition holds for every associated cocharacter `φ`, condition by condition:

1. Condition 1 is part of the definition.
2. Condition 2 says `𝔤_{X_L} ⊆ ⨁_{i ≥ 0} 𝔤(i; φ)`. This is Jantzen, Proposition 5.8 (p. 53) when
   the derived group of `G` is simply connected, and Premet, Theorem A(i) (p. 339) when moreover
   `Lie(G)` has a nondegenerate invariant trace form; see also Premet, Theorem 2.3(iv) (p. 345).
   For general `G` take the central isogeny `π : Z(G)° × (𝒟G)ˢᶜ → G`. Its kernel embeds in the
   centre of `(𝒟G)ˢᶜ`, a finite group of multiplicative type whose order is that of the
   fundamental group `P/Q` of the root system; every prime factor of `|P/Q|` is at most `h`. So
   `p` does not divide the order of the kernel, and `dπ` is an equivariant isomorphism of Lie
   algebras. Then `π ∘ φ'` is associated to
   `X_L` for an associated cocharacter `φ'` of the cover (Jantzen, §5.6, p. 52), and condition 2
   for the cover passes to `G`. Since associated cocharacters are conjugate under `C_G(X_L)°`,
   condition 2 then holds for all of them.
3. For an automorphism `α` with `dα(X_L) = c X_L`, the cocharacter `α ∘ φ` (in Lean
   `φ ≫ α.hom`) is associated to `dα(X_L) = c X_L`, hence to `X_L`, since `𝔤(2; α ∘ φ)` is a
   subspace and `α` maps Levi subgroups to Levi subgroups. By Lemma 5.3(b) it equals `Int(g) ∘ φ`
   for some `g ∈ C_G(X_L)°(L)`, and `C_G(X_L) ⊆ P(φ)` by Jantzen, Proposition 5.9(b) (p. 54);
   see also Premet, Theorem 2.3(ii) (p. 345).
4. For `σ ∈ Gal(L/k)` the Galois transport of `φ` is associated to `σ(X_L) = X_L`, because `X`
   is defined over `k`, and condition 4 follows as condition 3 did.

The notion of an associated cocharacter is not formalized; the four conditions are the
properties of it that the module `Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter`
and the descent from `L` to `k` need.
