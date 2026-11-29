import Langlands.Global.LocalWavePacketMainTermChamberStatement
import Langlands.Global.ArthurParabolicSpacesProof
import Langlands.GroupScheme.Rational.ArthurRelativeCombinatorics
import Langlands.GroupScheme.Rational.RelativeRealCorootProof
import Langlands.GroupScheme.Rational.RelativeCentralDirectionsProof

/-! # The Euclidean model of `𝔞_0` for the main terms of Lapid's §8

Linear algebra relating the actual spaces `𝔞_0 = V T`, `𝔞_0^* = Vstar T` and `𝔞_S^*` of a
connected reductive group to a Euclidean space `E` with a linear isomorphism `eV : 𝔞_0 ≃ E` in
which the relative Weyl group acts by isometries.

* `exists_linearEquiv_euclidean`: a symmetric positive definite form on a finite-dimensional
  real space is the pullback of the inner product of `ℝⁿ`.
* `exists_weylInvariant_euclidean`: such an `eV` exists with the relative Weyl group acting by
  isometries.
* `inner_rootVectorIn`, `standardChamberSpace_eq_orthogonal`, `mem_centralSpace_iff`: the
  Riesz vectors of characters, `𝔞_S` as an orthogonal complement, and `𝔞_G` in `E`.
* `pair_corootVector_of_simpleRootTranspose`, `bijective_chamberParamLinear`: coroot pairings
  in a chamber and the identification `𝔞_J^* ≅ (𝔞_J)^*`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Global.MainTermEuclidean

section Abstract

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Euclidean coordinates for a positive form.** A symmetric positive definite bilinear form
`C` on a finite-dimensional real space `V` is `⟪eV x, eV y⟫` for a linear isomorphism
`eV : V ≃ ℝⁿ` onto Euclidean space. -/
theorem exists_linearEquiv_euclidean [FiniteDimensional ℝ V] (C : LinearMap.BilinForm ℝ V)
    (hsymm : ∀ x y, C x y = C y x) (hpos : ∀ x, x ≠ 0 → 0 < C x x) :
    ∃ eV : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ x y, ⟪eV x, eV y⟫ = C x y := by
  have hC : LinearMap.IsSymm C := ⟨fun x y => by simpa using hsymm x y⟩
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis hC
  have hvpos (i : Fin (Module.finrank ℝ V)) : 0 < C (v i) (v i) := hpos _ (v.ne_zero i)
  let s : Fin (Module.finrank ℝ V) → ℝ := fun i => Real.sqrt (C (v i) (v i))
  have hs (i : Fin (Module.finrank ℝ V)) : s i ≠ 0 := (Real.sqrt_pos.mpr (hvpos i)).ne'
  let D : (Fin (Module.finrank ℝ V) → ℝ) ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℝ ℝ (s i) (hs i)
  refine ⟨(v.equivFun.trans D).trans (WithLp.linearEquiv 2 ℝ _).symm, fun x y => ?_⟩
  have hx : x = ∑ i, v.repr x i • v i := (v.sum_repr x).symm
  have hy : y = ∑ i, v.repr y i • v i := (v.sum_repr y).symm
  have hCxy : C x y = ∑ i, v.repr x i * v.repr y i * C (v i) (v i) := by
    conv_lhs => rw [hx, hy]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [hv hji]
      ring
    · simp
  rw [hCxy, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  change (s i * v.repr y i) * (s i * v.repr x i) = _
  have hsq : s i * s i = C (v i) (v i) := Real.mul_self_sqrt (hvpos i).le
  rw [← hsq]
  ring

end Abstract

section Group

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces Langlands.GMFamily

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (eV : V T ≃ₗ[ℝ] E)

omit [IsAffineHom G.X.hom] in
/-- **Euclidean coordinates invariant under the relative Weyl group.** For a split torus `T`
with finite relative Weyl group there is a linear isomorphism `eV : 𝔞_0 = V T ≃ ℝʳ` onto
Euclidean space in which the relative Weyl group acts by isometries. -/
theorem exists_weylInvariant_euclidean [Mono i.hom.hom.left] (hT : IsSplitTorus T.toGrp)
    [Finite (relativeWeylGroup i)] :
    ∃ eV : V T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ (V T))),
      ∀ (w : relativeWeylGroup i) (x y : V T),
        ⟪eV (relativeWeylRealAction i w x), eV (relativeWeylRealAction i w y)⟫ =
          ⟪eV x, eV y⟫ := by
  have := hT.finite_realCocharacterSpace
  obtain ⟨-, C, hsymm, hpos, hinv⟩ := exists_relativeWeyl_realInnerProducts (i := i) hT
  obtain ⟨eV, heV⟩ := exists_linearEquiv_euclidean C hsymm hpos
  exact ⟨eV, fun w x y => by rw [heV, heV, hinv]⟩

/-- The Riesz vector of `χ` pairs with `h` as `χ` pairs with `eV⁻¹ h`. -/
theorem inner_rootVectorIn (χ : characterLattice T) (h : E) :
    ⟪rootVectorIn eV χ, h⟫ = eval T χ (eV.symm h) := by
  rw [rootVectorIn, InnerProductSpace.toDual_symm_apply]
  rfl

omit [FiniteDimensional ℝ E] in
theorem mem_standardChamberSpace (S : Set (characterLattice T)) (h : E) :
    h ∈ standardChamberSpace eV S ↔ ∀ α ∈ S, eval T α (eV.symm h) = 0 := by
  rw [standardChamberSpace, Submodule.mem_map_equiv, mem_rootAnnihilator]

/-- `𝔞_S` is the orthogonal complement of the span of the Riesz vectors of the roots in `S`. -/
theorem standardChamberSpace_eq_orthogonal (S : Set (characterLattice T)) :
    standardChamberSpace eV S = (Submodule.span ℝ (rootVectorIn eV '' S))ᗮ := by
  ext h
  rw [mem_standardChamberSpace, Submodule.mem_orthogonal]
  constructor
  · intro H u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨α, hα, rfl⟩ := hu
      rw [inner_rootVectorIn, H α hα]
    | zero => simp
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul r u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  · intro H α hα
    rw [← inner_rootVectorIn]
    exact H _ (Submodule.subset_span ⟨α, hα, rfl⟩)

/-- `𝔞_S^⊥` is spanned by the Riesz vectors of the roots in `S`. -/
theorem orthogonal_standardChamberSpace (S : Set (characterLattice T)) :
    (standardChamberSpace eV S)ᗮ = Submodule.span ℝ (rootVectorIn eV '' S) := by
  rw [standardChamberSpace_eq_orthogonal, Submodule.orthogonal_orthogonal]

/-- `𝔞_G = centralSpace R` is the image of the common kernel of the relative roots. -/
theorem mem_centralSpace_iff {R : Finset E}
    (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i) (h : E) :
    h ∈ centralSpace R ↔ eV.symm h ∈ relativeCentralDirections i := by
  simp only [centralSpace, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right,
    mem_relativeCentralDirections]
  constructor
  · intro H α hα
    have hmem : rootVectorIn eV α ∈ R := by
      rw [← Finset.mem_coe, hR]
      exact ⟨α, hα, rfl⟩
    rw [← inner_rootVectorIn]
    exact H _ hmem
  · intro H β hβ
    have hmem : β ∈ rootVectorIn eV '' relativeRoots i := by
      rw [← hR]
      exact hβ
    obtain ⟨α, hα, rfl⟩ := hmem
    rw [inner_rootVectorIn]
    exact H α hα

variable [Mono i.hom.hom.left]

/-- A parameter map realized by a Weyl element preserves the pairing with a Weyl-fixed vector
of `𝔞_0`, in particular with `𝔞_G`. -/
theorem pair_restrictToTorus_of_weyl {J S : Set (characterLattice T)}
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S))
    (w : relativeWeylGroup i)
    (hw : ∀ y, restrictToTorus F i ν S (σ y) =
      relativeWeylRealCharacterAction i w (restrictToTorus F i ν J y))
    {c : V T} (hc : relativeWeylRealAction i w c = c)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    pair T (restrictToTorus F i ν S (σ y)) c = pair T (restrictToTorus F i ν J y) c := by
  have h := Langlands.GroupScheme.RealTorusSpace.pair_relativeWeyl i w
    (restrictToTorus F i ν J y) c
  rw [hc] at h
  rw [hw, h]

/-- Restrictions of characters of `P_S` vanish on the coroots of `S`. -/
theorem pair_restrictToTorus_corootVector (D : RelativeRootReflectionData i)
    {S : Set (characterLattice T)}
    (hrange : LinearMap.range (restrictToTorus F i ν S) = corootAnnihilator i D S)
    (m : RealCharacterParameter F (Standard.parabolicScheme i ν S))
    {β : characterLattice T} (hβ : β ∈ S) :
    pair T (restrictToTorus F i ν S m) (corootVector D β) = 0 := by
  have hm : restrictToTorus F i ν S m ∈ corootAnnihilator i D S :=
    hrange ▸ LinearMap.mem_range_self _ m
  rw [mem_corootAnnihilator] at hm
  unfold corootVector
  split_ifs with h
  · exact hm ⟨β, h⟩ hβ
  · simp

/-- From `eV(α^∨) = (2/‖α‖²) α`: `eV⁻¹ α = (‖α‖²/2) α^∨`. -/
theorem symm_rootVectorIn (D : RelativeRootReflectionData i)
    (h0 : ∀ α ∈ relativeRoots i,
      eV (corootVector D α) = (2 / ‖rootVectorIn eV α‖ ^ 2) • rootVectorIn eV α)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) (hne : rootVectorIn eV α ≠ 0) :
    eV.symm (rootVectorIn eV α) = (‖rootVectorIn eV α‖ ^ 2 / 2) • corootVector D α := by
  apply eV.injective
  have hn : ‖rootVectorIn eV α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  rw [LinearEquiv.apply_symm_apply, map_smul, h0 α hα, smul_smul, div_mul_div_comm,
    mul_comm (‖rootVectorIn eV α‖ ^ 2) 2, div_self (mul_ne_zero two_ne_zero hn), one_smul]

/-- **Pairings only see the projection to `𝔞_S`.** For `m ∈ 𝔞_S^*` and `h' ∈ E`,
`⟨m, eV⁻¹ h'⟩ = ⟨m, eV⁻¹ pr_{𝔞_S} h'⟩`. -/
theorem pair_restrictToTorus_restrictedRoot (D : RelativeRootReflectionData i)
    {S : Set (characterLattice T)} (hS : S ⊆ relativeRoots i)
    (h0 : ∀ α ∈ relativeRoots i,
      eV (corootVector D α) = (2 / ‖rootVectorIn eV α‖ ^ 2) • rootVectorIn eV α)
    (hne : ∀ α ∈ relativeRoots i, rootVectorIn eV α ≠ 0)
    (hrange : LinearMap.range (restrictToTorus F i ν S) = corootAnnihilator i D S)
    (m : RealCharacterParameter F (Standard.parabolicScheme i ν S)) (h' : E) :
    pair T (restrictToTorus F i ν S m)
        (eV.symm ((restrictedRoot (standardChamberSpace eV S) h' : standardChamberSpace eV S) : E)) =
      pair T (restrictToTorus F i ν S m) (eV.symm h') := by
  let φ : E →ₗ[ℝ] ℝ := (pair T (restrictToTorus F i ν S m)).comp eV.symm.toLinearMap
  have hspan : Submodule.span ℝ (rootVectorIn eV '' S) ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    rintro _ ⟨β, hβ, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, φ, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    rw [symm_rootVectorIn i eV D h0 (hS hβ) (hne β (hS hβ)), map_smul,
      pair_restrictToTorus_corootVector i ν D hrange m hβ, smul_zero]
  have hmem : h' - (standardChamberSpace eV S).starProjection h' ∈
      (standardChamberSpace eV S)ᗮ := Submodule.sub_starProjection_mem_orthogonal h'
  rw [orthogonal_standardChamberSpace] at hmem
  have h1 := hspan hmem
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h1
  rw [restrictedRoot, Submodule.coe_orthogonalProjectionOnto_apply]
  exact h1.symm

/-- **The coroot pairing in the chamber of `σ`.** If `v` is the transpose image `σ⁻¹(α_S)` of
the restricted root `α_S`, then `⟨σ y, α^∨⟩ = (2/‖α‖²) ⟨y, eV⁻¹ v⟩`. -/
theorem pair_corootVector_of_simpleRootTranspose (D : RelativeRootReflectionData i)
    {J S : Set (characterLattice T)} (hS : S ⊆ relativeRoots i)
    (h0 : ∀ α ∈ relativeRoots i,
      eV (corootVector D α) = (2 / ‖rootVectorIn eV α‖ ^ 2) • rootVectorIn eV α)
    (hne : ∀ α ∈ relativeRoots i, rootVectorIn eV α ≠ 0)
    (hrange : LinearMap.range (restrictToTorus F i ν S) = corootAnnihilator i D S)
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S))
    {α : characterLattice T} (hα : α ∈ relativeRoots i) {v : E}
    (hv : IsSimpleRootTranspose i ν eV J S σ α v)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    pair T (restrictToTorus F i ν S (σ y)) (corootVector D α) =
      (2 / ‖rootVectorIn eV α‖ ^ 2) * pair T (restrictToTorus F i ν J y) (eV.symm v) := by
  have hc : corootVector D α = eV.symm ((2 / ‖rootVectorIn eV α‖ ^ 2) • rootVectorIn eV α) := by
    rw [← h0 α hα, LinearEquiv.symm_apply_apply]
  rw [hc, map_smul, map_smul, smul_eq_mul,
    ← pair_restrictToTorus_restrictedRoot i ν eV D hS h0 hne hrange, hv.2 y]

/-- The linear map `𝔞_J^* → (𝔞_J)^*`, `μ ↦ (h ↦ ⟨μ|_T, eV⁻¹ h⟩)`. -/
def chamberParamLinear (J : Set (characterLattice T)) :
    RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      StrongDual ℝ (standardChamberSpace eV J) where
  toFun μ := LinearMap.toContinuousLinearMap
    ((pair T (restrictToTorus F i ν J μ)).comp
      (eV.symm.toLinearMap.comp (standardChamberSpace eV J).subtype))
  map_add' μ μ' := by
    ext h
    simp
  map_smul' r μ := by
    ext h
    simp

omit [Mono i.hom.hom.left] in
@[simp] theorem chamberParamLinear_apply (J : Set (characterLattice T))
    (μ : RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (h : standardChamberSpace eV J) :
    chamberParamLinear i ν eV J μ h = pair T (restrictToTorus F i ν J μ) (eV.symm h) := rfl

/-- **`𝔞_J^* ≅ (𝔞_J)^*`.** If restriction of characters `𝔞_J^* → 𝔞_0^*` is injective with
image the annihilator of the coroots of `J`, and this annihilator is in perfect pairing with
`𝔞_J = rootAnnihilator J`, then `chamberParamLinear` is bijective. -/
theorem bijective_chamberParamLinear (D : RelativeRootReflectionData i)
    (J : Set (characterLattice T))
    (hinj : Function.Injective (restrictToTorus F i ν J))
    (hrange : LinearMap.range (restrictToTorus F i ν J) = corootAnnihilator i D J)
    (hperf : ((pair T).domRestrict₁₂ (corootAnnihilator i D J) (rootAnnihilator T J)).IsPerfPair) :
    Function.Bijective (chamberParamLinear i ν eV J) := by
  set P := (pair T).domRestrict₁₂ (corootAnnihilator i D J) (rootAnnihilator T J) with hP
  have hmemJ (μ : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
      restrictToTorus F i ν J μ ∈ corootAnnihilator i D J :=
    hrange ▸ LinearMap.mem_range_self _ μ
  have hsymm (h : standardChamberSpace eV J) : eV.symm (h : E) ∈ rootAnnihilator T J := by
    obtain ⟨x, hx, hxe⟩ := h.2
    rw [← hxe]
    simpa using hx
  constructor
  · rw [injective_iff_map_eq_zero]
    intro μ hμ
    have hp : P ⟨_, hmemJ μ⟩ = 0 := by
      ext H
      have hH : eV (H : V T) ∈ standardChamberSpace eV J := Submodule.mem_map_of_mem H.2
      have := congrArg (fun Λ : StrongDual ℝ (standardChamberSpace eV J) => Λ ⟨_, hH⟩) hμ
      simpa [hP, LinearMap.domRestrict₁₂_apply] using this
    have h0 : (⟨_, hmemJ μ⟩ : corootAnnihilator i D J) = 0 :=
      (LinearMap.IsPerfPair.bijective_left P).1 (hp.trans (map_zero P).symm)
    apply hinj
    rw [map_zero]
    exact congrArg Subtype.val h0
  · intro Λ
    let f : Module.Dual ℝ (rootAnnihilator T J) :=
      Λ.toLinearMap.comp (eV.submoduleMap (rootAnnihilator T J)).toLinearMap
    obtain ⟨p, hp⟩ := (LinearMap.IsPerfPair.bijective_left P).2 f
    obtain ⟨μ, hμ⟩ : (p : Vstar T) ∈ LinearMap.range (restrictToTorus F i ν J) := by
      rw [hrange]
      exact p.2
    refine ⟨μ, ?_⟩
    ext h
    have := congrArg (fun g : Module.Dual ℝ (rootAnnihilator T J) => g ⟨_, hsymm h⟩) hp
    simp only [hP, LinearMap.domRestrict₁₂_apply, f] at this
    rw [chamberParamLinear_apply, hμ, this]
    have he : (eV.submoduleMap (rootAnnihilator T J)) ⟨eV.symm h, hsymm h⟩ = h :=
      Subtype.ext (by simp)
    exact congrArg Λ he

end Group

end Langlands.Global.MainTermEuclidean
