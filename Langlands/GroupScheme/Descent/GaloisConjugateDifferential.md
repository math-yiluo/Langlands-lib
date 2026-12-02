# Galois conjugates of homomorphisms of base-changed groups and their differentials

Module `Langlands.GroupScheme.Descent.GaloisConjugateDifferential` defines the conjugate of a
homomorphism of base-changed group schemes by an endomorphism of the base (for arbitrary group
schemes over an arbitrary base), and proves that, for a ring extension `K / k`, `σ ∈ Aut_k(K)` and
group schemes `G`, `H` over `Spec k` whose structure morphisms are affine, the differential of the
conjugate of a homomorphism `G_K ⟶ H_K` by `Spec σ` is the conjugate of its differential by the
canonical `σ`-semilinear Galois maps on the Lie algebras of `G_K` and `H_K`. These
are internal consequences of the Library's canonical descent identifications
(`descentBaseChangeIso`, `descentPoint`, module `Langlands.GroupScheme.Torus.LatticeGalois` and its
imports) and of the Galois maps on Lie kernels (`Lie.baseChangeGaloisEquiv`,
`Lie.galoisTestPoint`, module `Langlands.GroupScheme.Lie.WeightSupportGalois`). The mathematics is
the standard fact that the differential of the Galois conjugate `σ(f) = σ ∘ f ∘ σ⁻¹` of a morphism
`f` of affine `K`-group schemes defined over `k` is `σ ∘ df ∘ σ⁻¹` on Lie algebras. The affine
hypothesis is the one under which the Library defines the canonical Galois maps
`Lie.baseChangeGaloisEquiv`. The file adds no axioms.

## Conjugation by an endomorphism of the base

Throughout this section `b : S ⟶ B` is a morphism of schemes, `a : S ⟶ S` is an endomorphism
with `ha : a ≫ b = b`, and `G`, `H`, `C` are group schemes over `B`; `G_S` denotes
`(GroupScheme.baseChange b).obj G`.

- `descentConjugate b a ha f`, for a homomorphism `f : G_S ⟶ H_S`, is
  `(descentBaseChangeIso b a ha G).inv ≫ (GroupScheme.baseChange a).map f ≫
  (descentBaseChangeIso b a ha H).hom`: the base change of `f` along `a`, transported back to
  `G_S ⟶ H_S` by the canonical identifications `(G_S)_a ≅ G_S` coming from `a ≫ b = b`.
- `descentConjugate_eq_iff`: `descentConjugate b a ha f = f` if and only if
  `(GroupScheme.baseChange a).map f ≫ (descentBaseChangeIso b a ha H).hom =
  (descentBaseChangeIso b a ha G).hom ≫ f`. The right-hand side is the compatibility hypothesis
  of the Library's Galois descent of homomorphisms (`Descent.GaloisHom.iso` for `a = Spec σ`).
- `descentConjugate_id`: conjugation sends the identity of `G_S` to itself.
- `descentConjugate_comp`: `descentConjugate (f ≫ g) = descentConjugate f ≫ descentConjugate g`
  for `f : G_S ⟶ H_S` and `g : H_S ⟶ C_S`.
- `descentConjugate_baseChange`: for a homomorphism `f : G ⟶ H` over `B`, the base change
  `(GroupScheme.baseChange b).map f` is its own conjugate (naturality of
  `descentBaseChangeIso`, `descentBaseChangeIso_naturality`).

On points (for `T : Over S`; `descentPoint b a ha G T y` is the point `y` of `G_S` over `T`
regarded over `(Over.map a).obj T`, that is, with its `S`-structure changed by `a`):

- `descentPoint_comp_descentBaseChangeIso_hom`: for a point `z` over `T` of the base change of
  `G_S` along `a`, `descentPoint b a ha G T (z ≫ (descentBaseChangeIso b a ha G).hom.hom.hom)`
  equals `baseChangePointsEquiv a G_S T z`.
- `descentPoint_comp_descentConjugate`: for `f : G_S ⟶ H_S` and a point `y` of `G_S` over `T`,
  `descentPoint b a ha H T (y ≫ (descentConjugate b a ha f).hom.hom) =
  descentPoint b a ha G T y ≫ f.hom.hom`. So the conjugate of `f` evaluates `f` on the same point
  of `G` over `B` with its `S`-structure changed by `a`.

Proof of the two point formulas: injectivity of the base-change point bijection
`baseChangePointsEquiv b G` reduces the first to the defining properties
`baseChangePointsEquiv_descentPoint` and `baseChangePointsEquiv_descent` of the descent
identification. For the second, the point `y ≫ (descentConjugate f)` is rewritten as
`(y ≫ iso_G.inv ≫ f_a) ≫ iso_H.hom`, the first formula applies on both sides, and naturality of
`baseChangePointsEquiv a` with respect to `f` (`baseChangePointsEquiv_comp`) finishes the proof.

## Galois conjugation and differentials

Here `K / k` is an extension of commutative rings, `σ : K ≃ₐ[k] K`, `G`, `H` are group schemes
over `Spec k`, `G_K` is the base change along `algebraBaseMap k K`, and conjugation is by
`galoisBaseMap k K σ = Spec σ` with `galoisBaseMap_over k K σ`. The first two lemmas below hold for
arbitrary `G` and `H`; every lemma involving `Lie.baseChangeGaloisEquiv` assumes that the structure
morphisms of the groups involved are affine (`IsAffineHom G.X.hom`, `IsAffineHom H.X.hom`).

- `galoisTestPoint_comp_of_descentPoint`: let `f f' : G_K ⟶ H_K` satisfy, for every
  `U : Over (Spec K)` and point `y` of `G_K` over `U`,
  `descentPoint … H U (y ≫ f'.hom.hom) = descentPoint … G U y ≫ f.hom.hom`. Then for every
  `K`-algebra `A` and every affine point `x` of `G_K` over `A`,
  `Lie.galoisTestPoint k K σ A H (x ≫ f'.hom.hom) = Lie.galoisTestPoint k K σ A G x ≫ f.hom.hom`
  (unfold `Lie.galoisTestPoint`, which is a fixed isomorphism followed by `descentPoint`).
- `galoisTestPoint_injective`: `Lie.galoisTestPoint k K σ A G` is injective, since `descentPoint`
  is injective (`descentPoint_injective`) and the first factor is an isomorphism.
- `galoisDualNumberAlgHom k K σ : DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K)` is
  the ring map `a + bε ↦ σ(a) + σ(b)ε` (`GeneralLinear.DualNumber.coefficientMap σ`), which is
  `K`-linear for the twisted algebra structure on the target, whose `K`-algebra structure is
  precomposed by `σ`.
- `galoisTestPoint_baseChangeGaloisEquiv` (for `G` with affine structure morphism): for `x` in the
  Lie kernel of `G_K` over `K`, the twisted point of the dual-number point of
  `Lie.baseChangeGaloisEquiv k K G σ x` is the image of the dual-number point of `x` under
  `galoisDualNumberAlgHom k K σ` (`Lie.affineMap`). The proof compares both sides through the
  injective affine base-change identification `Lie.affineBaseChangeEquiv` and its compatibility
  with twisted points and with algebra maps, then unfolds `Lie.baseChangeGaloisEquiv` as
  `kernelBaseChangeLinearEquiv`, coefficient map by `σ`, inverse `kernelBaseChangeLinearEquiv`.
- `targetMapLinear_baseChangeGaloisEquiv_of_descentPoint` (for `G`, `H` with affine structure
  morphisms): if `f f' : G_K ⟶ H_K` satisfy the hypothesis of
  `galoisTestPoint_comp_of_descentPoint`, then for every `x` in the Lie kernel of `G_K` over `K`,
  `Lie.targetMapLinear f' K (Lie.baseChangeGaloisEquiv k K G σ x) =
  Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear f K x)`. By injectivity of twisted
  points, it suffices to compare twisted dual-number points; the two previous lemmas turn both
  sides into the image of the dual-number point of `x` under `f` followed by
  `galoisDualNumberAlgHom`.
- `targetMapLinear_descentConjugate_baseChangeGaloisEquiv` (for `G`, `H` with affine structure
  morphisms): for every `f : G_K ⟶ H_K` and every `x` in the Lie kernel of `G_K` over `K`,
  `Lie.targetMapLinear (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
  (galoisBaseMap_over k K σ) f) K (Lie.baseChangeGaloisEquiv k K G σ x) =
  Lie.baseChangeGaloisEquiv k K H σ (Lie.targetMapLinear f K x)`: the differential of the
  conjugate of `f` by `Spec σ` is the conjugate of the differential of `f` by the Galois maps.
  This is the previous lemma with `f' = descentConjugate … f`, whose hypothesis is
  `descentPoint_comp_descentConjugate`.
- `baseChangeGaloisEquiv_symm_apply` (for `G` with affine structure morphism): the inverse of
  `Lie.baseChangeGaloisEquiv k K G σ` is
  `Lie.baseChangeGaloisEquiv k K G σ.symm` (pointwise, by definition).

The lemmas over a hypothesis `hf` relating two arbitrary homomorphisms `f` and `f'` are stated in
that form, and only then applied to the constructed conjugate, because unfolding the constructed
morphism `descentConjugate … f` inside the twisted point formulas makes kernel type checking
very expensive.
