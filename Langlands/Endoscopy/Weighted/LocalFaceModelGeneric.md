# Generic-fibre face embeddings of unramified Levi data

Module `Langlands.Endoscopy.Weighted.LocalFaceModelGeneric` proves, over the generic fibre, the
group-theoretic part of the face comparison used for the ordinary terms in Halleck-Dubé,
Lemma 16.14, equation (16.2.2), p. 154. Its integral counterpart is the module
`Langlands.Endoscopy.Weighted.LocalFaceModelReduction`.

## Declarations

- `Langlands.Endoscopy.Weighted.RootPairing.Equiv.mem_support_iff_of_isPos` shows that
  an equivalence `f : RootPairing.Equiv P P'` of finite root data taking the positive roots
  for a base `b` bijectively to those for a base `c` matches the simple roots. Indeed,
  both `f` and its inverse preserve decompositions into sums of two positive roots, and
  the simple roots are the indecomposable positive roots.
- `LocalLevi.ambientChamberDirection C : D.X →ₗ[ℤ] ℤ` is the linear form on the common
  character lattice `D.X` obtained by pairing `C.A.weight x` with the principal cocharacter
  `Ngo.principalCocharacter` of the ambient split pinning `C.Q`.
- `LocalLevi.ambientChamberDirection_invariant` proves invariance under every `ρ g` by
  lifting `g : Γ` through `π` and applying `KostantGalois.principal_pairing` to `C.Q`.
- `LocalLevi.ambientChamberDirection_root` applies `Ngo.pairing_principalCocharacter`
  to evaluate this form on the root of `D` indexed by a root `a` of `C.Q`. Its value is
  `2 * C.Q.base.height a`.

## Statement of `LocalLevi.exists_genericFace`

Let `C` and `C'` be `LocalLevi` data for based data `D`, `D'` with unramified actions
`ρ`, `ρ'`. Assume `C.Integral` and fix `ν : cocharacterLattice C.P.torus`. Suppose given
a linear isomorphism `d : D'.X ≃ₗ[ℤ] D.X` and a bijection `r` from the roots of `D'` to
the roots of `D` vanishing on `ν` (`(C.direction ν).zeros`) such that `d` carries each
root of `D'` to its image root under `r`, pairings with coroots correspond (`hcoroot`),
and `d` intertwines `ρ'` with `ρ` (`hgal`). Then there are a homomorphism
`j : C'.G ⟶ C.G` and an isomorphism of tori `iso : C.P.torus ≅ C'.P.torus` over `F`
with the following properties.

- `j` represents the centralizer `Dynamic.centralizer (C.torusMap ν)` of the cocharacter
  `ν` of `C.G`.
- `groupHom iso.hom ≫ C'.P.inclusion ≫ C'.i ≫ j = C.P.inclusion ≫ C.i`, so the torus of
  `C'` is carried onto the torus of `C` through `iso`.
- For every `χ : D'.X`, the base change of `iso.hom` to the separable closure followed by the
  character `C'.L.weight χ` is the character `C.L.weight (d χ)`.

## Proof of `exists_genericFace`

1. The face chart `C.faceChart h ν` provides a connected reductive group `W.L` over `F` and a
   closed subgroup `W.i : W.L ⟶ C.G` representing the centralizer of `C.torusMap ν`. The maximal
   torus of the ambient pinning `C.Q` factors through `W.i` (`Dynamic.torusFactor`), and after
   base change to the separable closure `K` its factor `m` is a maximal torus of `W.L_K`. By
   `dynamicCentralizerRoots` and `IsRootDatumOf.orthogonalRootPairing`, the root datum of
   `(W.L_K, m_K)` is the sub-datum `R` of the roots of `C.Q` orthogonal to `ν`. Through
   `C.A.index` and `C.root_direction` its index set is the set of roots of `D` vanishing on
   `ν`.
2. The linear form `y = C'.ambientChamberDirection ∘ d⁻¹` on `D.X` is `Γ`-invariant by `hgal`
   and `ambientChamberDirection_invariant`, so `LocalModel.exists_direction` gives a cocharacter
   `ξ` of the ambient torus, defined over `F`, whose pairing with each weight is given by `y`.
   For the root of `R` corresponding to a root `a` of `C'.Q` this pairing is
   `2 * C'.Q.base.height a` (`ambientChamberDirection_root`), which is nonzero, so `ξ` is regular
   for `R`. `LocalModel.regularPinning` then gives a Galois pinning `P` of `W.L` with torus
   through `m`, whose positive roots are the roots positive on `ξ`.
3. The isomorphism `w = C.A.weight ∘ d ∘ C'.A.weight⁻¹` of character lattices, the bijection of
   roots obtained from `C'.A.index`, `r` and the identification of step 1, and the inverse
   transpose of `w` on cocharacters form an equivalence `f` of root data from that of `C'.Q` to
   that of `P`. The hypotheses `hroot` and `hcoroot` give the root and coroot conditions. By step 2 the roots of
   `C'.Q` positive for its base go exactly to the roots positive on `ξ`, so
   `RootPairing.Equiv.mem_support_iff_of_isPos` shows that `f` matches the simple roots. The
   Galois compatibility of `f` follows from `C.ambient.action`, `C'.ambient.action` and `hgal`.
4. `quasiSplitPinnedRealization` realizes `f` by an isomorphism `eG : C'.G ≅ W.L` and an
   isomorphism `τ` of the pinned tori compatible with the torus inclusions (`hinc`) and inducing
   `f` on cocharacters (`hcow`).
5. Put `j = eG.hom ≫ W.i` and `iso = C.torus ≪≫ τ.symm ≪≫ C'.torus.symm`. The centralizer
   condition is `W.centralizer` precomposed with the isomorphism `eG`. The torus equation follows
   from `C'.commutes`, `hinc`, the factorization of step 1 and `C.commutes`. For the weights,
   dualizing `hcow` under the perfect pairing of `R` shows that `τ.inv` induces `w` on
   characters. Rewriting with `C.lattice` and `C'.lattice` gives the weight equation.
