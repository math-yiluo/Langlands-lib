import Langlands.Global.LocalWavePacketMainTermEuclideanModel
import Langlands.Global.LocalWavePacketMainTermCoordinateChange
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.AdelicWavePacketChamberDecayReduction
import Langlands.LinearAlgebra.GMFamilyCentralSlice
import Langlands.LinearAlgebra.GMFamilyChamberFaces

/-! # The terms of the main term in the chamber model

Lapid 2011, §8, p.328. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace Classical ENNReal

set_option autoImplicit false

namespace Langlands.Global.MainTermEuclidean

section Dual

/-- In finite dimension every linear functional on the dual is evaluation at a vector. -/
theorem exists_apply_eq_of_dual {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [FiniteDimensional ℝ U] (φ : StrongDual ℝ U →ₗ[ℝ] ℝ) :
    ∃ v : U, ∀ Λ : StrongDual ℝ U, Λ v = φ Λ := by
  let ψ : Module.Dual ℝ (Module.Dual ℝ U) :=
    φ ∘ₗ (LinearMap.toContinuousLinearMap : Module.Dual ℝ U ≃ₗ[ℝ] StrongDual ℝ U).toLinearMap
  refine ⟨(Module.evalEquiv ℝ U).symm ψ, fun Λ => ?_⟩
  have h := Module.apply_evalEquiv_symm_apply ℝ U (Λ : Module.Dual ℝ U) ψ
  rw [ContinuousLinearMap.coe_coe] at h
  rw [h]
  simp only [ψ, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1

end Dual

section Imaginary

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints

variable {F : Type} [Field F] [NumberField F]
  {P M P' M' Q M₁ : GroupScheme (Spec (CommRingCat.of F))}

/-- The paired parameter at imaginary inputs is the image of their real difference.
Here `z` is the second parameter carried back to the first parameter space. -/
theorem weylParameter_add_conj_imaginary (l : M ⟶ P) (l' : M' ⟶ P')
    (c : M₁ ⟶ M) (c' : M₁ ⟶ M') (π : Q ⟶ M₁)
    (y z : RealCharacterParameter F P) (y' : RealCharacterParameter F P')
    (h : realWeylParameter l' c' π y' = realWeylParameter l c π z) :
    weylParameter l c π (imaginaryParameter F P y) +
      weylParameter l' c' π (parameterConj F P' (imaginaryParameter F P' y')) =
      imaginaryParameter F Q (realWeylParameter l c π (y - z)) := by
  rw [parameterConj_imaginaryParameter, map_neg, weylParameter_imaginaryParameter,
    weylParameter_imaginaryParameter, h, ← sub_eq_add_neg, ← map_sub, ← map_sub]

end Imaginary

section Group

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints ArthurTruncation
  Langlands.Global.ArthurParabolicSpaces Langlands.GMFamily

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (eV : V T ≃ₗ[ℝ] E)

/-- The functionals `chamberParamLinear y` separate the points of `𝔞_J` when they exhaust
`(𝔞_J)^*`. -/
theorem eq_of_chamberParamLinear_eq {J : Set (characterLattice T)}
    (hι : Function.Surjective (chamberParamLinear i ν eV J))
    {v v' : standardChamberSpace eV J}
    (h : ∀ y, chamberParamLinear i ν eV J y v = chamberParamLinear i ν eV J y v') : v = v' := by
  obtain ⟨y, hy⟩ := hι (innerSL ℝ (v - v'))
  have h1 := h y
  rw [hy, innerSL_apply_apply, innerSL_apply_apply] at h1
  have h2 : ⟪v - v', v - v'⟫ = 0 := by rw [inner_sub_right, h1, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

/-- **Transposes.** When `chamberParamLinear : 𝔞_J^* → (𝔞_J)^*` is bijective, every linear
functional `f` on `𝔞_J^*` is `y ↦ ⟨y, v⟩` for a vector `v ∈ 𝔞_J`. -/
theorem exists_chamberParamLinear_eq {J : Set (characterLattice T)}
    (hι : Function.Bijective (chamberParamLinear i ν eV J))
    (f : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ] ℝ) :
    ∃ v : standardChamberSpace eV J, ∀ y, chamberParamLinear i ν eV J y v = f y := by
  let ιe := LinearEquiv.ofBijective (chamberParamLinear i ν eV J) hι
  obtain ⟨v, hv⟩ := exists_apply_eq_of_dual (f ∘ₗ ιe.symm.toLinearMap)
  refine ⟨v, fun y => ?_⟩
  have := hv (chamberParamLinear i ν eV J y)
  rw [this]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  congr 1
  exact ιe.symm_apply_apply y

variable [Mono i.hom.hom.left]

/-- `chamberParamLinear` is bijective for a standard parabolic subgroup. -/
theorem bijective_chamberParamLinear_standard (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
    {J : Set (characterLattice T)} (hJ : J ⊆ simpleRelativeRoots i ν) :
    Function.Bijective (chamberParamLinear i ν eV J) := by
  obtain ⟨hinj, hrange, -⟩ := parabolicSpacesComparison F G hG T i hi ν hν D J hJ
  have hperf :=
    ((standardLeviRealDecomposition F G hG T i hi ν hν D).2.2.2 J J subset_rfl hJ).2.2.1
  exact bijective_chamberParamLinear i ν eV D J hinj hrange hperf

/-- Riesz representatives of the real parameters in the chamber space. -/
def chamberParamEquiv (J : Set (characterLattice T))
    (hι : Function.Bijective (chamberParamLinear i ν eV J)) :
    RealCharacterParameter F (Standard.parabolicScheme i ν J) ≃ₗ[ℝ] standardChamberSpace eV J :=
  (LinearEquiv.ofBijective _ hι).trans
    (InnerProductSpace.toDual ℝ (standardChamberSpace eV J)).symm.toLinearEquiv

omit [Mono i.hom.hom.left] in
@[simp] theorem inner_chamberParamEquiv {J : Set (characterLattice T)}
    (hι : Function.Bijective (chamberParamLinear i ν eV J))
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (v : standardChamberSpace eV J) :
    ⟪chamberParamEquiv i ν eV J hι y, v⟫ = chamberParamLinear i ν eV J y v :=
  InnerProductSpace.toDual_symm_apply

omit [Mono i.hom.hom.left] in
/-- **The simple roots of the chamber of `(S, σ)`.** If the simple roots of the chamber `Q` are
the transposes `σ⁻¹(α_S)`, `α ∈ Δc`, of distinct roots, then `α ↦ σ⁻¹(α_S)` is a bijection
`Δc ≃ Δ_Q`. -/
theorem exists_simpleRootTranspose_equiv {J S : Set (characterLattice T)}
    (hι : Function.Bijective (chamberParamLinear i ν eV J))
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S))
    (Q : Finset E) (Δc : Finset (characterLattice T))
    (h3 : ∀ v : standardChamberSpace eV J, v ∈ simpleRoots (standardChamberSpace eV J) Q ↔
      ∃ α ∈ Δc, IsSimpleRootTranspose i ν eV J S σ α v)
    (h3' : ∀ α ∈ Δc, ∀ β ∈ Δc, ∀ v : E, IsSimpleRootTranspose i ν eV J S σ α v →
      IsSimpleRootTranspose i ν eV J S σ β v → α = β) :
    ∃ vS : Δc ≃ simpleRoots (standardChamberSpace eV J) Q,
      ∀ α : Δc, IsSimpleRootTranspose i ν eV J S σ α
        (((vS α : standardChamberSpace eV J)) : E) := by
  -- the functional `y ↦ ⟨σ y, α_S⟩`
  let f (α : characterLattice T) : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ] ℝ :=
    ((pair T).flip (eV.symm ((restrictedRoot (standardChamberSpace eV S) (rootVectorIn eV α) :
      standardChamberSpace eV S) : E))) ∘ₗ (restrictToTorus F i ν S) ∘ₗ σ
  choose v hv using fun α => exists_chamberParamLinear_eq i ν eV hι (f α)
  have htr (α : characterLattice T) : IsSimpleRootTranspose i ν eV J S σ α (v α : E) :=
    ⟨(v α).2, fun y => by
      have := hv α y
      rw [chamberParamLinear_apply] at this
      rw [this]
      rfl⟩
  have hmem (α : Δc) : v α ∈ simpleRoots (standardChamberSpace eV J) Q :=
    (h3 (v α)).mpr ⟨α, α.2, htr α⟩
  refine ⟨Equiv.ofBijective (fun α => ⟨v α, hmem α⟩) ⟨fun α β hαβ => ?_, fun w => ?_⟩,
    fun α => htr α⟩
  · have h := congrArg (fun x : simpleRoots (standardChamberSpace eV J) Q =>
      ((x : standardChamberSpace eV J) : E)) hαβ
    simp only at h
    exact Subtype.ext (h3' α α.2 β β.2 _ (htr α) (h ▸ htr β))
  · obtain ⟨α, hα, hw⟩ := (h3 w).mp w.2
    refine ⟨⟨α, hα⟩, Subtype.ext ?_⟩
    simp only
    refine eq_of_chamberParamLinear_eq i ν eV hι.2 fun y => ?_
    rw [hv α y, chamberParamLinear_apply, ← hw.2 y]
    rfl

variable [NumberField F]

omit [Mono i.hom.hom.left] in
/-- Transport the imaginary pairing to the chamber point using the transpose identity. -/
theorem complexParameterPairing_eq_chamberPoint {J S : Set (characterLattice T)}
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S))
    {H : V T} {Y : standardChamberSpace eV J}
    (hY : IsParameterTranspose i ν eV J S σ (Y : E) (eV H))
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    complexParameterPairing F _ (imaginaryParameter F _ (σ y))
        (toCharacterDual F i ν S H) =
      Complex.I * (chamberParamLinear i ν eV J y Y : ℂ) := by
  rw [ChamberDecay.complexParameterPairing_imaginaryParameter,
    realParameterPairing_toCharacterDual, chamberParamLinear_apply, mul_comm]
  rw [← hY y, LinearEquiv.symm_apply_apply]

/-- The factor converting a relative root vector to its coroot vector. -/
def corootScale (α : characterLattice T) : ℝ :=
  2 / ‖rootVectorIn eV α‖ ^ 2

omit [Mono i.hom.hom.left] [NumberField F] in
theorem corootScale_pos {α : characterLattice T} (hα : rootVectorIn eV α ≠ 0) :
    0 < corootScale eV α :=
  div_pos (by norm_num) (pow_pos (norm_pos_iff.mpr hα) _)

/-- **Denominator of a main term.** The product of the imaginary coroot pairings is the
chamber denominator multiplied by the Gram volume of the simple roots and the product of the
positive root-to-coroot factors. -/
theorem corootPairing_prod_eq_theta (D : RelativeRootReflectionData i)
    {J S : Set (characterLattice T)} (hS : S ⊆ relativeRoots i)
    (h0 : ∀ α ∈ relativeRoots i, eV (corootVector D α) = corootScale eV α • rootVectorIn eV α)
    (hne : ∀ α ∈ relativeRoots i, rootVectorIn eV α ≠ 0)
    (hrange : LinearMap.range (restrictToTorus F i ν S) = corootAnnihilator i D S)
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) →ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S))
    {Δc : Finset (characterLattice T)} (hΔ : ∀ α ∈ Δc, α ∈ relativeRoots i)
    {Q : Finset E} (vS : Δc ≃ simpleRoots (standardChamberSpace eV J) Q)
    (hvS : ∀ α : Δc, IsSimpleRootTranspose i ν eV J S σ α
      (((vS α : standardChamberSpace eV J)) : E))
    (hgram : gramVolume (fun v : simpleRoots (standardChamberSpace eV J) Q =>
      ((v : standardChamberSpace eV J) : E)) ≠ 0)
    (y : RealCharacterParameter F (Standard.parabolicScheme i ν J)) :
    (∏ α ∈ Δc, complexParameterPairing F _ (imaginaryParameter F _ (σ y))
        (toCharacterDual F i ν S (corootVector D α))) =
      (((∏ α : Δc, corootScale eV α) * gramVolume
        (fun v : simpleRoots (standardChamberSpace eV J) Q =>
          ((v : standardChamberSpace eV J) : E)) : ℝ) : ℂ) *
        theta (standardChamberSpace eV J) Q (chamberParamLinear i ν eV J y) := by
  rw [← Finset.prod_coe_sort]
  have hfactor (α : Δc) :
      complexParameterPairing F _ (imaginaryParameter F _ (σ y))
          (toCharacterDual F i ν S (corootVector D α)) =
        (corootScale eV α : ℂ) *
          (Complex.I * (chamberParamLinear i ν eV J y (vS α : _) : ℂ)) := by
    rw [ChamberDecay.complexParameterPairing_imaginaryParameter, realParameterPairing_toCharacterDual,
      pair_corootVector_of_simpleRootTranspose i ν eV D hS h0 hne hrange σ (hΔ α α.2) (hvS α),
      chamberParamLinear_apply]
    change ((corootScale eV α * _ : ℝ) : ℂ) * Complex.I = _
    push_cast
    ring
  simp only [hfactor]
  rw [Finset.prod_mul_distrib, vS.prod_comp
    (fun v : simpleRoots (standardChamberSpace eV J) Q =>
      Complex.I * (chamberParamLinear i ν eV J y (v : _) : ℂ))]
  simp only [Complex.ofReal_mul, Complex.ofReal_prod, theta, thetaOf]
  rw [mul_assoc (∏ α : Δc, (corootScale eV α : ℂ)),
    ← mul_assoc ((_ : ℝ) : ℂ), mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hgram), one_mul]

omit [Mono i.hom.hom.left] [NumberField F] in
/-- The center of the Euclidean model has the dimension of the split center. -/
theorem finrank_centralSpace {R : Finset E} (hR : (R : Set E) = rootVectorIn eV '' relativeRoots i)
    {m : ℕ} (cd : Fin m → V T) (hcd : LinearIndependent ℝ cd)
    (hspan : Submodule.span ℝ (Set.range cd) = relativeCentralDirections i) :
    Module.finrank ℝ (centralSpace R) = m := by
  have hZ : (relativeCentralDirections i).map eV.toLinearMap = centralSpace R := by
    ext x
    rw [Submodule.mem_map_equiv, mem_centralSpace_iff i eV hR]
  rw [← hZ, LinearEquiv.finrank_map_eq, ← hspan, finrank_span_eq_card hcd, Fintype.card_fin]

omit [NumberField F] in
/-- **Volume of the coroots in transported coordinates.** The covolume is the product of the
Gram volumes of the Riesz representatives of the coordinate basis, the central directions,
and the simple roots rescaled to the coroots. -/
theorem corootCovolume_transported (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (D : RelativeRootReflectionData i) {J : Set (characterLattice T)} (S : StandardIndex hG hi ν)
    {n m : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J))
    (σ : RealCharacterParameter F (Standard.parabolicScheme i ν J) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (hι : Function.Bijective (chamberParamLinear i ν eV J))
    (cd : Fin m → V T) (hcd : LinearIndependent ℝ cd)
    (hspan : Submodule.span ℝ (Set.range cd) = relativeCentralDirections i)
    (hpair : ∀ y k, pair T (restrictToTorus F i ν S.roots (σ y)) (cd k) =
      pair T (restrictToTorus F i ν J y) (cd k))
    {R Q : Finset E} (hRset : (R : Set E) = rootVectorIn eV '' relativeRoots i)
    (hR : IsRootSet R) (ha : IsLeviSpace R (standardChamberSpace eV J))
    (hQ : Q ∈ parabolics R (standardChamberSpace eV J))
    (hS : S.roots ⊆ relativeRoots i)
    (h0 : ∀ α ∈ relativeRoots i, eV (corootVector D α) = corootScale eV α • rootVectorIn eV α)
    (hne : ∀ α ∈ relativeRoots i, rootVectorIn eV α ≠ 0)
    (hrange : LinearMap.range (restrictToTorus F i ν S.roots) = corootAnnihilator i D S.roots)
    (vS : ↥(simpleFinset ν hG hi \ S.1) ≃ simpleRoots (standardChamberSpace eV J) Q)
    (hvS : ∀ α : ↥(simpleFinset ν hG hi \ S.1), IsSimpleRootTranspose i ν eV J S.roots σ α
      (((vS α : standardChamberSpace eV J)) : E)) :
    corootCovolume hG hi ν D S (e.trans σ) cd =
      gramVolume (fun k => chamberParamEquiv i ν eV J hι (e (Pi.single k 1))) *
        gramVolume (fun k => eV (cd k)) *
        ((∏ α : ↥(simpleFinset ν hG hi \ S.1), corootScale eV α) *
          gramVolume (fun v : simpleRoots (standardChamberSpace eV J) Q =>
            ((v : standardChamberSpace eV J) : E))) := by
  let a := standardChamberSpace eV J
  let Δc := simpleFinset ν hG hi \ S.1
  let Ψ := chamberParamEquiv i ν eV J hι
  have hα (α : Δc) : (α : characterLattice T) ∈ relativeRoots i :=
    simpleRelativeRoots_subset_relativeRoots i ν
      ((mem_simpleFinset hG hi).mp (Finset.mem_sdiff.mp α.2).1)
  have hz (k : Fin m) : eV (cd k) ∈ centralSpace R :=
    (mem_centralSpace_iff i eV hRset _).2 (by
      rw [LinearEquiv.symm_apply_apply, ← hspan]
      exact Submodule.subset_span (Set.mem_range_self k))
  have hZa : centralSpace R ≤ a := centralSpace_le_of_isLeviSpace ha
  let z (k : Fin m) : a := ⟨eV (cd k), hZa (hz k)⟩
  let v (α : Δc) : a := corootScale eV α • (vS α : a)
  have hB := simpleRoots_basis hR ha hQ
  have hQdim : Fintype.card (simpleRoots a Q) = Module.finrank ℝ (a ⊓ (centralSpace R)ᗮ :
      Submodule ℝ E) := by
    rw [← hB.2, finrank_span_eq_card hB.1]
  have hdim : Module.finrank ℝ a = n := by
    rw [← LinearEquiv.finrank_eq (e.trans Ψ), Module.finrank_fin_fun]
  have hcard : Fintype.card (Δc ⊕ Fin m) = n := by
    have h := Submodule.finrank_add_inf_finrank_orthogonal hZa
    rw [finrank_centralSpace i eV hRset cd hcd hspan, inf_comm, ← hQdim,
      ← Fintype.card_congr vS, hdim, add_comm m] at h
    simpa only [Fintype.card_sum, Fintype.card_fin] using h
  have hvz (α : Δc) (k : Fin m) : ⟪v α, z k⟫ = 0 := by
    have hv : ((vS α : a) : E) ∈ a ⊓ (centralSpace R)ᗮ := by
      rw [← hB.2]
      exact Submodule.subset_span (Set.mem_range_self (vS α))
    have ho := (Submodule.mem_orthogonal _ _).mp hv.2 _ (hz k)
    change ⟪corootScale eV α • ((vS α : a) : E), eV (cd k)⟫ = 0
    rw [real_inner_smul_left, real_inner_comm (eV (cd k)) ((vS α : a) : E), ho, mul_zero]
  have hcoords :
      (fun b : Δc ⊕ Fin m => parameterCoordinates F _ (e.trans σ)
        (toCharacterDual F i ν S.roots (Sum.elim (fun α : Δc => corootVector D α) cd b))) =
      (fun b k => ⟪Ψ (e (Pi.single k 1)), Sum.elim v z b⟫) := by
    funext b k
    simp only [parameterCoordinates, LinearEquiv.trans_apply, realParameterPairing_toCharacterDual,
      Ψ, inner_chamberParamEquiv]
    rcases b with α | j
    · simp only [Sum.elim_inl, v, map_smul, smul_eq_mul]
      rw [chamberParamLinear_apply]
      exact pair_corootVector_of_simpleRootTranspose i ν eV D hS h0 hne hrange σ
        (hα α) (hvS α) (e (Pi.single k 1))
    · simp only [Sum.elim_inr, hpair, chamberParamLinear_apply, z, LinearEquiv.symm_apply_apply]
  unfold corootCovolume
  rw [hcoords, volume_parallelepiped_inner _ _ hcard hdim, ENNReal.toReal_ofReal
    (show 0 ≤ gramVolume (fun k => Ψ (e (Pi.single k 1))) * gramVolume (Sum.elim v z) by
      unfold gramVolume
      exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
    gramVolume_sumElim_of_orthogonal v z hvz, ← gramVolume_subtype a v, ← gramVolume_subtype a z]
  change _ * (gramVolume (fun α : Δc => corootScale eV α • ((vS α : a) : E)) *
    gramVolume (fun k => eV (cd k))) = _
  rw [gramVolume_smul (fun α : Δc => ((vS α : a) : E)) (fun α => corootScale eV α)
    (fun α => corootScale_pos eV (hne α (hα α)))]
  have hreindex := gramVolume_reindex vS (fun v : simpleRoots a Q => ((v : a) : E))
  dsimp only [Function.comp_def] at hreindex
  rw [hreindex]
  ring

open InducedInnerProductCoordinates

/-- A change of spectral basis scales the coroot covolume by the absolute determinant. -/
theorem corootCovolume_trans (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (D : RelativeRootReflectionData i) (S : StandardIndex hG hi ν) {n m : ℕ}
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (cd : Fin m → V T) :
    corootCovolume hG hi ν D S (A.trans e) cd =
      |LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| * corootCovolume hG hi ν D S e cd := by
  let L := Matrix.toLin' (Matrix.transpose (LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))))
  let v (f : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
      (b : ↥(simpleFinset ν hG hi \ S.1) ⊕ Fin m) :=
    parameterCoordinates F _ f
      (toCharacterDual F i ν S.roots (Sum.elim (fun α => corootVector D α.1) cd b))
  have hvec : v (A.trans e) = L ∘ v e := by
    funext b
    exact parameterCoordinates_trans A e _
  change (volume (parallelepiped (v (A.trans e)))).toReal = _
  rw [hvec, ← image_parallelepiped L, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), show LinearMap.det L = _ from det_transpose_toLin' A]
  rfl

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- The product of the coroot covolume and the induced inner product is independent of the
spectral basis and of the continuous weight of integral one. -/
theorem corootCovolume_mul_inner_eq (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i) (S : StandardIndex hG hi ν)
    (K : Subgroup (AdelicGroupPoints F G)) (hKc : IsCompact (K : Set (AdelicGroupPoints F G)))
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth)
    (μM : Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))) [μM.IsHaarMeasure]
    {n n' m : ℕ} (cd : Fin m → V T)
    (e₁ : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (e₂ : (Fin n' → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    {β₁ : (Fin n → ℝ) → ℝ} {β₂ : (Fin n' → ℝ) → ℝ}
    (hβ₁c : Continuous β₁) (hβ₂c : Continuous β₂) (hβ₁ : ∫ y, β₁ y = 1) (hβ₂ : ∫ y, β₂ y = 1)
    {φ ψ : AdelicGroupPoints F G → ℂ}
    (hφ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (Standard.parabolicHom i ν S.roots)
      (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots) φ)
    (hψ : IsSquareIntegrableInducedForm K hKc rho hsmooth hcalc (Standard.parabolicHom i ν S.roots)
      (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots) ψ) :
    (corootCovolume hG hi ν D S e₁ cd : ℂ) *
        inducedInnerProduct K hKc (Standard.parabolicHom i ν S.roots)
          (Standard.leviToParabolic i ν S.roots) μM e₁ β₁ φ ψ =
      (corootCovolume hG hi ν D S e₂ cd : ℂ) *
        inducedInnerProduct K hKc (Standard.parabolicHom i ν S.roots)
          (Standard.leviToParabolic i ν S.roots) μM e₂ β₂ φ ψ := by
  have hn : n' = n := by simpa only [Module.finrank_fin_fun] using (e₂.trans e₁.symm).finrank_eq
  subst n'
  let A := e₂.trans e₁.symm
  have he : A.trans e₁ = e₂ := by ext x; simp [A]
  have hS : S.roots ⊆ simpleRelativeRoots i ν :=
    fun _ h => (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp S.2) h)
  have hl := (Standard.parabolicStructure i ν hG hi hν S.roots hS).2.1
  have hdet : |LinearMap.det (A : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))| ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' A).ne_zero
  rw [← he, corootCovolume_trans i ν hG hi D S,
    inducedInnerProduct_trans_of_squareIntegrable K hKc rho hsmooth hcalc μM hl e₁ A
      hβ₁c hβ₂c hβ₁ hβ₂ hφ hψ, Complex.ofReal_mul, Complex.ofReal_inv]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hdet), one_mul]

end Group

/-- Cancel the common coroot factor after replacing the covolume, pairing, exponential and
denominator. The equality also holds on the walls with Lean's total division. -/
theorem mainTerm_summand_eq {cov₀ cov₁ f₀ f₁ E₀ E₁ K a den θ : ℂ}
    (hinv : cov₀ * f₀ = cov₁ * f₁) (hcov : cov₁ = K * a) (hexp : E₀ = E₁)
    (hden : den = a * θ) (ha : a ≠ 0) :
    cov₀ * E₀ * f₀ / den = K * (E₁ * f₁ / θ) := by
  calc
    cov₀ * E₀ * f₀ / den = E₀ * (cov₀ * f₀) / den := by ring
    _ = a * (K * E₁ * f₁) / (a * θ) := by
      rw [hinv, hcov, hexp, hden]
      ring
    _ = K * (E₁ * f₁ / θ) := by
      rw [mul_div_mul_left _ _ ha, mul_assoc K E₁ f₁, mul_div_assoc]

end Langlands.Global.MainTermEuclidean
