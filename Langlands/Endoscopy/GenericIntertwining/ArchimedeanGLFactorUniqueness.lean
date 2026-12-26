import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters
import Langlands.Representation.Archimedean.SmoothIntertwiner

/-!
# Invariance and uniqueness of Langlands parameters of Hilbert representations of `GL_n`

For the predicates `IsRealHilbertParameter` and `IsComplexHilbertParameter` of
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactorParameters`, this module proves:

* infinitesimal equivalence with a space of functions transports along a bounded linear
  equivalence intertwining two representations (`isInfinitesimallyEquivalent_of_equiv`), so
  the Hilbert parameters of equivalent Hilbert representations agree
  (`IsRealHilbertParameter.of_isEquivalent`, `IsComplexHilbertParameter.of_isEquivalent`);
* two blocks infinitesimally equivalent to one representation have isomorphic
  `(𝔤, K)`-modules (`IsBlockGKEquiv`, `exists_blockEquiv`), and Langlands parameters of
  blocks transport along such isomorphisms;
* a Hilbert representation of `GL_n(ℂ)` has its Langlands parameter unique up to order, and a
  Hilbert representation of `GL_n(ℝ)` with a bounded parameter has every parameter equal to it
  up to order, hence bounded (`IsRealHilbertParameter.perm`, `IsComplexHilbertParameter.perm`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

-- As in `Langlands.Archimedean.StandardModule`: the charts on units need reduction through the
-- normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

universe u𝔤 uH uG uE uE' v w

/-! ## Transport of infinitesimal equivalence -/

section Transport

variable {𝔤 : Type u𝔤} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {H : Type uH} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
  {G : Type uG} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {E' : Type uE'} [NormedAddCommGroup E'] [NormedSpace ℂ E']

/-- A bounded intertwiner maps smooth `K`-finite vectors to smooth `K`-finite vectors. -/
theorem map_mem_kFiniteSmoothVectors {π : G →* (E →L[ℂ] E)} {π' : G →* (E' →L[ℂ] E')}
    (L : E →L[ℂ] E') (hL : ∀ g v, L (π g v) = π' g (L v)) (K : Subgroup G) {v : E}
    (hv : v ∈ kFiniteSmoothVectors I π K) : L v ∈ kFiniteSmoothVectors I π' K := by
  obtain ⟨hs, hf⟩ := (mem_kFiniteSmoothVectors_iff I π K v).1 hv
  refine (mem_kFiniteSmoothVectors_iff I π' K (L v)).2
    ⟨SmoothIntertwiner.isSmoothVector_map I π π' L hL hs, ?_⟩
  have h : Submodule.span ℂ (Set.range fun k : K => π' (k : G) (L v)) =
      (Submodule.span ℂ (Set.range fun k : K => π (k : G) v)).map (L : E →ₗ[ℂ] E') := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext k
    simp only [Function.comp_apply, ContinuousLinearMap.coe_coe, hL]
  rw [h]
  have := hf
  infer_instance

/-- Infinitesimal equivalence with a space of functions transports along a bounded linear
equivalence intertwining two representations. -/
theorem isInfinitesimallyEquivalent_of_equiv {π : G →* (E →L[ℂ] E)}
    {π' : G →* (E' →L[ℂ] E')} (L : E ≃L[ℂ] E') (hL : ∀ g v, L (π g v) = π' g (L v))
    {K : Subgroup G} {V : Submodule ℂ (G → ℂ)} (h : IsInfinitesimallyEquivalent I π K V) :
    IsInfinitesimallyEquivalent I π' K V := by
  obtain ⟨e, hK, hX⟩ := h
  have hL' : ∀ g v, L.symm (π' g v) = π g (L.symm v) :=
    SmoothIntertwiner.intertwining_symm π π' L hL
  have hmap : (kFiniteSmoothVectors I π K).map (L.toLinearEquiv : E →ₗ[ℂ] E') =
      kFiniteSmoothVectors I π' K := by
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact map_mem_kFiniteSmoothVectors I L.toContinuousLinearMap hL K hv
    · intro w hw
      exact ⟨L.symm w,
        map_mem_kFiniteSmoothVectors I L.symm.toContinuousLinearMap hL' K hw,
        L.apply_symm_apply w⟩
  let T := L.toLinearEquiv.ofSubmodules _ _ hmap
  have hT : ∀ w, ((T.symm w : kFiniteSmoothVectors I π K) : E) = L.symm w := fun w =>
    LinearEquiv.ofSubmodules_symm_apply L.toLinearEquiv hmap w
  refine ⟨T.symm.trans e, ?_, ?_⟩
  · intro k w
    obtain ⟨hv, he⟩ := hK k (T.symm w)
    have hw : π' (k : G) w ∈ kFiniteSmoothVectors I π' K := by
      have h1 := map_mem_kFiniteSmoothVectors I L.toContinuousLinearMap hL K hv
      rwa [ContinuousLinearEquiv.coe_coe, hL, hT, L.apply_symm_apply] at h1
    refine ⟨hw, ?_⟩
    have h2 : T.symm ⟨π' (k : G) w, hw⟩ = ⟨π (k : G) (T.symm w), hv⟩ :=
      Subtype.ext ((hT _).trans (by
        show L.symm (π' (k : G) (w : E')) = π (k : G) (T.symm w : E)
        rw [hL', hT]))
    rw [LinearEquiv.trans_apply, h2, he, LinearEquiv.trans_apply]
  · intro X w
    obtain ⟨hv, he⟩ := hX X (T.symm w)
    have hs := ((mem_kFiniteSmoothVectors_iff I π K _).1 (T.symm w).2).1
    have hder : lieDerivative I π' X w = L (lieDerivative I π X (T.symm w : E)) := by
      have h1 := SmoothIntertwiner.lieDerivative_map I π π' L.toContinuousLinearMap hL X hs
      rwa [ContinuousLinearEquiv.coe_coe, hT, L.apply_symm_apply] at h1
    have hw : lieDerivative I π' X w ∈ kFiniteSmoothVectors I π' K := by
      rw [hder]
      exact map_mem_kFiniteSmoothVectors I L.toContinuousLinearMap hL K hv
    refine ⟨hw, ?_⟩
    have h2 : T.symm ⟨lieDerivative I π' X w, hw⟩ =
        ⟨lieDerivative I π X (T.symm w : E), hv⟩ :=
      Subtype.ext ((hT _).trans (by
        show L.symm (lieDerivative I π' X (w : E')) = lieDerivative I π X (T.symm w : E)
        rw [hder, L.symm_apply_apply]))
    rw [LinearEquiv.trans_apply, h2, he, LinearEquiv.trans_apply]

end Transport

/-! ## Blocks infinitesimally equivalent to one representation -/

section Blocks

variable {F : Type} [RCLike F] {n : ℕ}

/-- `T` is an isomorphism of the `(𝔤, K)`-modules of two blocks: it commutes with right
translation by every element `k` of the unitary group and with the right derivative along every
real direction `X`. -/
def IsBlockGKEquiv {b b' : Block F n} (T : b.KFinite ≃ₗ[ℂ] b'.KFinite) : Prop :=
  (∀ k v, T (b.gkRep k v) = b'.gkRep k (T v)) ∧
    ∀ (X : Matrix (Fin n) (Fin n) F) v, T (b.gkLie (1 ⊗ₜ X) v) = b'.gkLie (1 ⊗ₜ X) (T v)

/-- Two blocks infinitesimally equivalent to the same representation have isomorphic
`(𝔤, K)`-modules: a linear isomorphism of their `K`-finite functions commuting with right
translation by `K` and with the right derivatives. -/
theorem exists_blockEquiv {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {π : Langlands.GeneralLinear n F →* (E →L[ℂ] E)} {b b' : Block F n}
    (h : IsInfinitesimallyEquivalent (matrixModel F n) π (unitaryCompact F n) b.space)
    (h' : IsInfinitesimallyEquivalent (matrixModel F n) π (unitaryCompact F n) b'.space) :
    ∃ T : b.KFinite ≃ₗ[ℂ] b'.KFinite, IsBlockGKEquiv T := by
  obtain ⟨e, heK, heX⟩ := h
  obtain ⟨e', he'K, he'X⟩ := h'
  refine ⟨e.symm.trans e', ?_, ?_⟩
  · intro k f
    let k' : unitaryCompact F n := ⟨Unitary.toUnits k, k.2⟩
    obtain ⟨hv, hev⟩ := heK k' (e.symm f)
    obtain ⟨_, hev'⟩ := he'K k' (e.symm f)
    have h1 : b.gkRep k f = e ⟨π (k' : Langlands.GeneralLinear n F) (e.symm f), hv⟩ := by
      apply Subtype.ext
      rw [hev, LinearEquiv.apply_symm_apply]
      rfl
    apply Subtype.ext
    rw [LinearEquiv.trans_apply, h1, LinearEquiv.symm_apply_apply, hev']
    rfl
  · intro X f
    obtain ⟨hv, hev⟩ := heX X (e.symm f)
    obtain ⟨_, hev'⟩ := he'X X (e.symm f)
    have h1 : b.gkLie (1 ⊗ₜ X) f =
        e ⟨lieDerivative (matrixModel F n) π X (e.symm f), hv⟩ := by
      apply Subtype.ext
      rw [hev, LinearEquiv.apply_symm_apply]
      exact kFiniteLie_one_tmul_apply_coe _ _ _ _ X f
    apply Subtype.ext
    rw [LinearEquiv.trans_apply, h1, LinearEquiv.symm_apply_apply, hev']
    exact (kFiniteLie_one_tmul_apply_coe _ _ _ _ X _).symm

end Blocks

/-- A real Langlands parameter of a block is a Langlands parameter of every block with an
isomorphic `(𝔤, K)`-module. -/
theorem isRealLanglandsParameter_of_blockEquiv {n : ℕ} {b b' : Block ℝ n}
    {T : b.KFinite ≃ₗ[ℂ] b'.KFinite} (hT : IsBlockGKEquiv T)
    {ds : List RealBlock} (h : IsRealLanglandsParameter b ds) :
    IsRealLanglandsParameter b' ds := by
  obtain ⟨hK, hX⟩ := hT
  obtain ⟨hr, ho, hp, A, ha, hA⟩ := h
  refine ⟨hr, ho, hp, T.toLinearMap.comp A, ?_, ?_⟩
  · intro h0
    apply ha
    apply LinearMap.ext
    intro v
    apply T.injective
    have he := LinearMap.congr_fun h0 v
    change T (A v) = 0 at he
    exact he.trans T.map_zero.symm
  · constructor
    · intro k v
      obtain ⟨hv, he⟩ := hA.1 k v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hK]⟩
    · intro X v
      obtain ⟨hv, he⟩ := hA.2 X v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hX]⟩

/-- A complex Langlands parameter of a block is a Langlands parameter of every block with an
isomorphic `(𝔤, K)`-module. -/
theorem isComplexLanglandsParameter_of_blockEquiv {n : ℕ} {b b' : Block ℂ n}
    {T : b.KFinite ≃ₗ[ℂ] b'.KFinite} (hT : IsBlockGKEquiv T)
    {ds : List ComplexCharacterData} (h : IsComplexLanglandsParameter b ds) :
    IsComplexLanglandsParameter b' ds := by
  obtain ⟨hK, hX⟩ := hT
  obtain ⟨hr, ho, A, ha, hA⟩ := h
  refine ⟨hr, ho, T.toLinearMap.comp A, ?_, ?_⟩
  · intro h0
    apply ha
    apply LinearMap.ext
    intro v
    apply T.injective
    have he := LinearMap.congr_fun h0 v
    change T (A v) = 0 at he
    exact he.trans T.map_zero.symm
  · constructor
    · intro k v
      obtain ⟨hv, he⟩ := hA.1 k v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hK]⟩
    · intro X v
      obtain ⟨hv, he⟩ := hA.2 X v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hX]⟩

/-! ## Hilbert parameters -/

/-- Equivalent Hilbert representations of `GL_n(ℝ)` have the same Langlands parameters. -/
theorem IsRealHilbertParameter.of_isEquivalent {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℝ)}
    {τ' : HilbertRepresentation.{0, w} (Langlands.GeneralLinear n ℝ)} (hτ : τ.IsEquivalent τ')
    {ds : List RealBlock} (h : IsRealHilbertParameter τ ds) : IsRealHilbertParameter τ' ds := by
  obtain ⟨L, hL⟩ := hτ
  obtain ⟨bl, hbl, he, hp⟩ := h
  exact ⟨bl, hbl, isInfinitesimallyEquivalent_of_equiv _ L hL he, hp⟩

/-- Equivalent Hilbert representations of `GL_n(ℂ)` have the same Langlands parameters. -/
theorem IsComplexHilbertParameter.of_isEquivalent {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℂ)}
    {τ' : HilbertRepresentation.{0, w} (Langlands.GeneralLinear n ℂ)} (hτ : τ.IsEquivalent τ')
    {ds : List ComplexCharacterData} (h : IsComplexHilbertParameter τ ds) :
    IsComplexHilbertParameter τ' ds := by
  obtain ⟨L, hL⟩ := hτ
  obtain ⟨bl, hbl, he, hp⟩ := h
  exact ⟨bl, hbl, isInfinitesimallyEquivalent_of_equiv _ L hL he, hp⟩

/-- If a Hilbert representation of `GL_n(ℝ)` has a bounded Langlands parameter `ds`, every
Langlands parameter of it is a permutation of `ds`. -/
theorem IsRealHilbertParameter.perm {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℝ)} {ds es : List RealBlock}
    (hd : IsRealHilbertParameter τ ds) (he : IsRealHilbertParameter τ es)
    (hb : IsBoundedReal ds) : ds.Perm es := by
  obtain ⟨b, hb₁, hbτ, hbd⟩ := hd
  obtain ⟨b', -, hb'τ, hb'e⟩ := he
  obtain ⟨T, hT⟩ := exists_blockEquiv hb'τ hbτ
  exact realLanglandsParameter_perm_of_tempered hb₁ hbd
    (isRealLanglandsParameter_of_blockEquiv hT hb'e) hb

/-- Two Langlands parameters of a Hilbert representation of `GL_n(ℂ)` are permutations of each
other. -/
theorem IsComplexHilbertParameter.perm {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℂ)}
    {ds es : List ComplexCharacterData} (hd : IsComplexHilbertParameter τ ds)
    (he : IsComplexHilbertParameter τ es) : ds.Perm es := by
  obtain ⟨b, hb₁, hbτ, hbd⟩ := hd
  obtain ⟨b', -, hb'τ, hb'e⟩ := he
  obtain ⟨T, hT⟩ := exists_blockEquiv hb'τ hbτ
  exact complexLanglandsParameter_perm hb₁ hbd
    (isComplexLanglandsParameter_of_blockEquiv hT hb'e)

/-- Boundedness of a list of real blocks depends only on the blocks up to order. -/
theorem IsBoundedReal.of_perm {ds es : List RealBlock} (h : IsBoundedReal ds)
    (hp : ds.Perm es) : IsBoundedReal es :=
  fun x hx => h x (hp.mem_iff.2 hx)

/-- Boundedness of a list of characters of `ℂ^×` depends only on the characters up to
order. -/
theorem IsBoundedComplex.of_perm {ds es : List ComplexCharacterData} (h : IsBoundedComplex ds)
    (hp : ds.Perm es) : IsBoundedComplex es :=
  fun d hd => h d (hp.mem_iff.2 hd)

/-- If a Hilbert representation of `GL_n(ℝ)` has a bounded Langlands parameter, all its
Langlands parameters are bounded. -/
theorem IsRealHilbertParameter.isBoundedReal {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℝ)} {ds es : List RealBlock}
    (hd : IsRealHilbertParameter τ ds) (hb : IsBoundedReal ds)
    (he : IsRealHilbertParameter τ es) : IsBoundedReal es :=
  hb.of_perm (hd.perm he hb)

/-- If a Hilbert representation of `GL_n(ℂ)` has a bounded Langlands parameter, all its
Langlands parameters are bounded. -/
theorem IsComplexHilbertParameter.isBoundedComplex {n : ℕ}
    {τ : HilbertRepresentation.{0, v} (Langlands.GeneralLinear n ℂ)}
    {ds es : List ComplexCharacterData} (hd : IsComplexHilbertParameter τ ds)
    (hb : IsBoundedComplex ds) (he : IsComplexHilbertParameter τ es) : IsBoundedComplex es :=
  hb.of_perm (hd.perm he)

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
