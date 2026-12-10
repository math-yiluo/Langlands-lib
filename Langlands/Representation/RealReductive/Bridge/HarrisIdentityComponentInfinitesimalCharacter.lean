import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentSummandDifferentiation
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentDiagonalCartan
import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryInfinitesimalCharacter
import Langlands.Algebra.LieEnvelopingEquiv

/-!
# Infinitesimal character on an identity-component Harris summand

The matrix chart identifies the differentiated action on the Hilbert closure with the action
on the stable summand, including on the block enveloping centres.
-/

noncomputable section

open scoped Classical TensorProduct
open Langlands.Algebra Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal
open VermaGL
open UniversalEnvelopingAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.RealReductive.Bridge

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "G" => AlgebraInvolution.Points D.rationalInvolution ℝ
local notation "R" => harrisSimilitude D C
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" =>
  (harrisSimilitude D C).identityComponent.zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "B" => SimilitudeAmbient A
local notation "I" => (E →+* ℝ)
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "j" => (harrisPacketUnitaryPairInclusion D C).lieHom

local notation "T" => harrisIdentityComponentTorus D C
local notation "Tₖ" => ((T) ⊓ (S°).realKAlgebra : LieSubalgebra ℝ (S°).lieAlgebra)
local notation "iT" => (S°).compactPartInclusion (harrisIdentityComponentTorus D C)
local notation "eM" => harrisIdentityComponentComplexLieEquiv D C

private theorem packetInclusion_chart_tmul
    (e : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲)
    (he : ∀ X : (S°).lieAlgebra,
      (e ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices = harrisAmbientMatrices D C (X : B))
    (X : (S°).lieAlgebra) :
    j (e ((1 : ℂ) ⊗ₜ[ℝ] X)) = (1 : ℂ) ⊗ₜ[ℝ] harrisIdentityComponentRealDirection D C X := by
  apply (D.complexLieChartEquiv C).injective
  let Y := harrisIdentityComponentRealDirection D C X
  change D.complexLieChartEquiv C ((D.complexLieChartEquiv C).symm
    (harrisUnitaryLieInclusion n I (e ((1 : ℂ) ⊗ₜ[ℝ] X)))) =
    D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] Y)
  rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_tmul C, one_smul]
  have hgraph := harrisIdentityComponentRealDirection_graph D C X
  have hν :
      (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real Y = 0 :=
    (congrArg (fun a : B => SimilitudeAmbient.snd a) hgraph).trans
      ((mem_harrisIdentityComponent_lieAlgebra_iff D C).mp X.2).2
  have hmat := congrArg (harrisAmbientMatrices D C) hgraph
  change D.realMatrixEquiv C (Y : ℝ ⊗[ℚ] A) = harrisAmbientMatrices D C (X : B) at hmat
  change HarrisLieAlgebra.mk 0 (e ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices = _
  rw [he X, hν, Complex.ofReal_zero, hmat]

private theorem intertwines_lift {L M N : Type*} [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (α : L →ₗ⁅ℂ⁆ Module.End ℂ M) (β : L →ₗ⁅ℂ⁆ Module.End ℂ N)
    (f : M →ₗ[ℂ] N) (hf : ∀ X x, f (α X x) = β X (f x))
    (u : UniversalEnvelopingAlgebra ℂ L) (x : M) :
    f (lift ℂ α u x) = lift ℂ β u (f x) := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ L t = u := RingCon.mkₐ_surjective (α := ℂ) _ u
  induction t using TensorAlgebra.induction generalizing x with
  | algebraMap r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
      Module.algebraMap_end_apply, map_smul]
  | «ι» X =>
    change f (lift ℂ α (ι ℂ X) x) = lift ℂ β (ι ℂ X) (f x)
    rw [lift_ι_apply, lift_ι_apply, hf]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]

private theorem lift_comp_equiv {L L' W : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRing L'] [LieAlgebra ℂ L'] [AddCommGroup W] [Module ℂ W]
    (e : L ≃ₗ⁅ℂ⁆ L') (π : L' →ₗ⁅ℂ⁆ Module.End ℂ W) :
    lift ℂ (π.comp e.toLieHom) =
      (lift ℂ π).comp (LieEnvelopingEquiv.enveloping e).toAlgHom := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun X => ?_
  simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    lift_ι_apply, LieEnvelopingEquiv.enveloping_generator, LieEquiv.coe_toLieHom]

section Summand

variable {D C}
  (P : RealRepresentation.{u,v,w,h} D C) (hP : P.IsUnitaryOnNormOne)
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : KottwitzReal.HasCentralCharacter D.rationalInvolution P.linearAction χ)
  (S : Submodule ℂ P.finitePart.toSubmodule)
  (hK : ∀ k x, x ∈ S → P.compactAction k x ∈ S) (hL : ∀ X x, x ∈ S → P.lie X x ∈ S)

private theorem summandEmbedding_intertwines_enveloping
    (e : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲)
    (he : ∀ X : (S°).lieAlgebra,
      (e ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices = harrisAmbientMatrices D C (X : B))
    {ρ : Representation ℂ (S°).maximalCompact (harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet)}
    {dπ : (S°).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet)}
    (hModule : IsHarishChandraModuleOf (S°)
      (harrisIdentityComponentZeroRepresentation P hP hχ S hK hL).toFrechet ρ dπ)
    (u : UniversalEnvelopingAlgebra ℂ 𝔲) (x : S) :
    let f := harrisIdentityComponentSummandEmbedding P hP hχ S hK hL
    f (lift ℂ ((restrictLieAction P.lie S hL).comp j) u x) =
      envelopingAction dπ (LieEnvelopingEquiv.enveloping e.symm u) (f x) := by
  intro f
  let α := (restrictLieAction P.lie S hL).comp j
  let β := dπ.comp e.symm.toLieHom
  have hintertwine (Y : (S°).complexLieAlgebra) (x : S) :
      f (α (e Y) x) = dπ Y (f x) := by
    let left := f.comp ((LinearMap.applyₗ x).comp (α.comp e.toLieHom).toLinearMap)
    let right := (LinearMap.applyₗ (f x)).comp dπ.toLinearMap
    have h : left = right := by
      apply TensorProduct.AlgebraTensorModule.ext
      intro z X
      have h₁ : left ((1 : ℂ) ⊗ₜ[ℝ] X) = right ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        change f (restrictLieAction P.lie S hL (j (e ((1 : ℂ) ⊗ₜ[ℝ] X))) x) = _
        rw [packetInclusion_chart_tmul D C e he X]
        exact (harrisIdentityComponentSummandEmbedding_intertwines_tmul
          P hP hχ S hK hL (ρ := ρ) (dπ := dπ) hModule X x).symm
      rw [show z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
      rw [map_smul, map_smul, h₁]
    exact LinearMap.congr_fun h Y
  have hβ (Y : 𝔲) (y : S) : f (α Y y) = β Y (f y) := by
    change f (α Y y) = dπ (e.symm Y) (f y)
    simpa only [e.apply_symm_apply] using hintertwine (e.symm Y) y
  have h := intertwines_lift α β f hβ u x
  change f (lift ℂ α u x) = lift ℂ (dπ.comp e.symm.toLieHom) u (f x) at h
  exact h.trans (congrArg (fun a => a u (f x)) (lift_comp_equiv e.symm dπ))

end Summand

private theorem rho_on_coordinate {V J : Type*} [AddCommGroup V] [Module ℝ V] [Fintype J]
    (μ : J → Fin n → ℂ) (root : J × Fin n × Fin n → V →ₗ[ℝ] ℂ)
    (hinj : Set.InjOn root {a | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re})
    (H : V) (τ : J) (c : Fin n)
    (hH : ∀ i a b, root (i, a, b) H =
      if i = τ then Complex.I *
        ((Pi.single a (1 : ℂ) - Pi.single b 1 : Fin n → ℂ) c) else 0) :
    RealReductiveGroup.rho (root '' {a | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re}) H =
      Complex.I * rhoCoeff (μ τ) c := by
  have hP : {a : J × Fin n × Fin n | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re} =
      (Finset.univ.filter (fun a : J × Fin n × Fin n =>
        (μ a.1 a.2.2).re < (μ a.1 a.2.1).re) : Set (J × Fin n × Fin n)) := by
    ext a
    simp
  rw [RealReductiveGroup.rho, finsum_mem_image hinj, hP, finsum_mem_coe_finset]
  simp only [LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply, Finset.sum_filter,
    Fintype.sum_prod_type]
  have happly (i : J) (a b : Fin n) :
      (if (μ i b).re < (μ i a).re then root (i, a, b) else 0) H =
        if (μ i b).re < (μ i a).re then root (i, a, b) H else 0 := by
    split_ifs <;> simp
  simp_rw [happly, hH]
  rw [Finset.sum_eq_single τ]
  · simp only [↓reduceIte]
    have hmul (a b : Fin n) : (if (μ τ b).re < (μ τ a).re then
        Complex.I * ((Pi.single a (1 : ℂ) - Pi.single b 1 : Fin n → ℂ) c) else 0) =
        Complex.I * (if (μ τ b).re < (μ τ a).re then
          ((Pi.single a (1 : ℂ) - Pi.single b 1 : Fin n → ℂ) c) else 0) := by
      split_ifs
      · rfl
      · exact (mul_zero _).symm
    simp_rw [hmul, ← Finset.mul_sum]
    rw [sum_sum_ite_single (fun a b => (μ τ b).re < (μ τ a).re) c, rhoCoeff]
    ring
  · intro i _ hi
    simp [hi]
  · simp

section Parameter

variable [Fintype (E →+* ℝ)]

private theorem torusWeight_angleBasis
    (lam : T →ₗ[ℝ] ℂ) (lamH : I → Fin n → ℝ)
    (h : IsHarrisTorusWeight D C lam lamH) (τ : I) (c : Fin n) :
    lam (harrisIdentityComponentAngleBasis D C τ c) = Complex.I * (lamH τ c : ℂ) := by
  rw [h _, Finset.sum_eq_single τ]
  · rw [Finset.sum_eq_single c]
    · simp [mul_comm]
    · intro a _ ha
      simp [ha]
    · simp
  · intro υ _ hυ
    simp [hυ]
  · simp

omit [Fintype (E →+* ℝ)] in
private theorem rootVector_diagonal (τ : I) (c : Fin n) :
    harrisIdentityComponentRootVector D C τ c c =
      (-Complex.I) ⊗ₜ[ℝ] (harrisIdentityComponentAngleBasis D C τ c : (S°).lieAlgebra) := by
  apply (eM).injective
  change (eM) (harrisIdentityComponentRootVector D C τ c c) =
    (eM) ((-Complex.I) ⊗ₜ[ℝ]
      (harrisIdentityComponentAngleBasis D C τ c : (S°).lieAlgebra))
  rw [harrisIdentityComponentComplexLieEquiv_tmul]
  funext υ a b
  rw [harrisIdentityComponentRootVector_entry, Pi.smul_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst b
    rw [harrisIdentityComponentAngleBasis_entry]
    by_cases h : υ = τ ∧ a = c <;> simp [h, smul_eq_mul, Complex.I_mul_I]
  · have hzero := (harrisIdentityComponentTorus_isDiag D C
      (harrisIdentityComponentAngleBasis D C τ c) υ) hab
    have h : ¬ (υ = τ ∧ a = c ∧ b = c) := fun h => hab (h.2.1.trans h.2.2.symm)
    simp [h, hzero]

omit [Fintype (E →+* ℝ)] in
private theorem positiveRoots_in_angles
    (lam : T →ₗ[ℝ] ℂ) (X₀ : Tₖ) (hreg : (S°).IsRegularElement (Tₖ) X₀)
    (hpos : ((· ∘ₗ (iT)) '' (S°).positiveRootsOfForm (T) lam) =
      (S°).positiveRootsOf (Tₖ) X₀) :
    let μ : I → Fin n → ℂ := fun τ a =>
      ((harrisIdentityComponentAngles D C).symm ((iT) X₀) τ a : ℂ)
    ((S°).positiveRootsOfForm (T) lam =
      (fun a : I × Fin n × Fin n => harrisIdentityComponentRoot D C a.1 a.2.1 a.2.2) ''
        {a | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re}) ∧
      (∀ τ, Function.Injective fun a => (μ τ a).re) := by
  intro μ
  let Δ := (S°).positiveRootsOfForm (T) lam
  let root := harrisIdentityComponentRoot D C
  have hi := (S°).compactPartInclusion_surjective (isCompactCartan_harrisIdentityComponentTorus D C).2
  have hroot (τ : I) (a b : Fin n) (hab : a ≠ b) :
      (S°).IsRoot (Tₖ) (root τ a b ∘ₗ (iT)) := by
    have h := (isRoot_harrisIdentityComponentTorus_iff D C (root τ a b)).mpr ⟨τ, a, b, hab, rfl⟩
    refine ⟨fun hzero => h.1 ?_, fun hbot => h.2 ?_⟩
    · apply LinearMap.ext
      intro Y
      obtain ⟨Z, rfl⟩ := hi Y
      exact LinearMap.congr_fun hzero Z
    · apply le_antisymm ?_ bot_le
      intro Y hY
      have hY' := (S°).mem_rootSpace_compactPart hY
      rwa [hbot] at hY'
  have him (τ : I) (a b : Fin n) :
      ((root τ a b ∘ₗ (iT)) X₀).im = (μ τ a).re - (μ τ b).re := by
    simp only [root, μ, LinearMap.comp_apply, harrisIdentityComponentRoot_apply,
      harrisIdentityComponentAngles_symm_apply, Complex.sub_im, Complex.ofReal_re]
  have hmem (τ : I) (a b : Fin n) :
      root τ a b ∈ Δ ↔ (μ τ b).re < (μ τ a).re := by
    constructor
    · intro h
      have hp : (root τ a b ∘ₗ (iT)) ∈ (S°).positiveRootsOf (Tₖ) X₀ := by
        rw [← hpos]
        exact Set.mem_image_of_mem _ h
      exact sub_pos.mp ((him τ a b) ▸ hp.2)
    · intro h
      have hp : (root τ a b ∘ₗ (iT)) ∈ (S°).positiveRootsOf (Tₖ) X₀ :=
        ⟨hroot τ a b (fun he => (lt_irrefl _ (he ▸ h))), (him τ a b).symm ▸ sub_pos.mpr h⟩
      rw [← hpos] at hp
      obtain ⟨α, ha, heq⟩ := hp
      have he : α = root τ a b := LinearMap.ext fun Y => by
        obtain ⟨Z, rfl⟩ := hi Y
        exact LinearMap.congr_fun heq Z
      exact he ▸ ha
  constructor
  · ext α
    constructor
    · intro h
      obtain ⟨τ, a, b, _, rfl⟩ := (isRoot_harrisIdentityComponentTorus_iff D C α).mp h.1
      exact ⟨(τ, a, b), (hmem τ a b).mp h, rfl⟩
    · rintro ⟨⟨τ, a, b⟩, h, rfl⟩
      exact (hmem τ a b).mpr h
  · intro τ a b h
    by_contra hab
    apply hreg _ (hroot τ a b hab)
    apply Complex.ext
    · simp only [root, LinearMap.comp_apply, harrisIdentityComponentRoot_apply, Complex.sub_re,
        harrisIdentityComponentTorus_diagonal_re D C, sub_zero, Complex.zero_re]
    · change (μ τ a).re = (μ τ b).re at h
      rw [him τ a b, h, sub_self, Complex.zero_im]

private def transportedGel (τ : I) (k : ℕ) : (S°).envelopingCenter :=
  let e : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲 := eM
  LieEnvelopingEquiv.center (LieEnvelopingEquiv.enveloping e.symm)
    ⟨harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k),
      harrisUnitaryBlockEnvelopingInclusion_gel_mem_center τ k⟩

private theorem infinitesimalCharacter_transportedGel
    (lam : T →ₗ[ℝ] ℂ) (lamH : I → Fin n → ℝ)
    (hlam : IsHarrisTorusWeight D C lam lamH) (χ' : (S°).envelopingCenter →ₐ[ℂ] ℂ)
    (hχ' : (S°).IsInfinitesimalCharacterOfParameter (T)
      ((· ∘ₗ (iT)) '' (S°).positiveRootsOfForm (T) lam) (lam ∘ₗ (iT)) 0 χ')
    (τ : I) (k : ℕ) :
    χ' (transportedGel D C τ k) =
      VermaShifted.character n
        (fun c => ((lamH τ c : ℝ) : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2)
        ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩ := by
  obtain ⟨_, ⟨X₀, hreg, hpos⟩, W, _, _, ψ, v, hv, hroot, hdiag, _, hcent⟩ := hχ'
  let μ : I → Fin n → ℂ := fun τ a =>
    ((harrisIdentityComponentAngles D C).symm ((iT) X₀) τ a : ℂ)
  let Δ := (S°).positiveRootsOfForm (T) lam
  let root (a : I × Fin n × Fin n) := harrisIdentityComponentRoot D C a.1 a.2.1 a.2.2
  have hRoots : Δ = root '' {a | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re} :=
    (positiveRoots_in_angles D C lam X₀ hreg hpos).1
  have hinj : Function.Injective fun a => (μ τ a).re :=
    (positiveRoots_in_angles D C lam X₀ hreg hpos).2 τ
  obtain ⟨perm, hperm⟩ := exists_strictMono_re hinj
  have hrootInj : Set.InjOn root {a | (μ a.1 a.2.2).re < (μ a.1 a.2.1).re} := by
    rintro ⟨υ, a, b⟩ hab ⟨ξ, p, q⟩ _ h
    change (μ υ b).re < (μ υ a).re at hab
    have hn : a ≠ b := fun he => lt_irrefl _ (he ▸ hab)
    obtain ⟨rfl, rfl, rfl⟩ := harrisIdentityComponentRoot_injective D C hn h
    rfl
  have hfinite : Δ.Finite := hRoots.symm ▸ (Set.toFinite _).image root
  have hle := (isCompactCartan_harrisIdentityComponentTorus D C).2
  have hρcomp := rho_image_comp (iT) ((S°).compactPartInclusion_surjective hle) hfinite
  have hρ (p : Fin n) :
      RealReductiveGroup.rho Δ (harrisIdentityComponentAngleBasis D C τ (perm p)) =
        Complex.I * ((p.val : ℂ) - ((n : ℂ) - 1) / 2) := by
    have hsorted : rhoCoeff (μ τ ∘ perm) p = (p.val : ℂ) - ((n : ℂ) - 1) / 2 :=
      rhoCoeff_of_strictMono (μ := μ τ ∘ perm) hperm p
    rw [hRoots, rho_on_coordinate μ root hrootInj _ τ (perm p), ← rhoCoeff_comp, hsorted]
    intro i a b
    simp only [root, harrisIdentityComponentRoot_apply, harrisIdentityComponentAngleBasis_entry]
    by_cases hi : i = τ
    · subst i
      by_cases ha : a = perm p <;> by_cases hb : b = perm p <;>
        simp [ha, hb, eq_comm]
    · simp [hi]
  let e : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲 := eM
  let Bτ := harrisUnitaryBlockEnvelopingInclusion (n := n) τ
  let act : glU n →ₐ[ℂ] Module.End ℂ W := ((lift ℂ ψ).comp
    (LieEnvelopingEquiv.enveloping e.symm).toAlgHom).comp Bτ
  have hu (a b : Fin n) :
      act (unitU n a b) v = ψ (harrisIdentityComponentRootVector D C τ a b) v := by
    change lift ℂ ψ (LieEnvelopingEquiv.enveloping e.symm (Bτ (unitU n a b))) v = _
    rw [harrisUnitaryBlockEnvelopingInclusion_unitU, LieEnvelopingEquiv.enveloping_generator,
      lift_ι_apply]
    rfl
  have hl (p q : Fin n) (hpq : q < p) : act (unitU n (perm p) (perm q)) v = 0 := by
    rw [hu]
    have hmem : root (τ, perm p, perm q) ∈ Δ := by
      rw [hRoots]
      exact Set.mem_image_of_mem root (hperm hpq)
    exact hroot _ (Set.mem_image_of_mem (· ∘ₗ (iT)) hmem) _
      ((S°).mem_rootSpace_compactPart (harrisIdentityComponentRootVector_mem D C τ (perm p) (perm q)))
  let wt : Fin n → ℂ := fun c => (lamH τ c : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2
  have hd (p : Fin n) :
      act (unitU n (perm p) (perm p)) v = VermaShifted.shift perm wt p • v := by
    let H := harrisIdentityComponentAngleBasis D C τ (perm p)
    let Hc : Tₖ := ⟨H.val, H.2, hle H.2⟩
    have hHc : (iT) Hc = H := rfl
    have hρHc := LinearMap.congr_fun hρcomp Hc
    change RealReductiveGroup.rho ((· ∘ₗ (iT)) '' Δ) Hc =
      RealReductiveGroup.rho Δ ((iT) Hc) at hρHc
    rw [hu, rootVector_diagonal]
    change ψ ((-Complex.I) ⊗ₜ[ℝ] (Hc : (S°).lieAlgebra)) v = _
    rw [show (-Complex.I) ⊗ₜ[ℝ] (Hc : (S°).lieAlgebra) =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (Hc : (S°).lieAlgebra)) by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    rw [map_smul, LinearMap.smul_apply, hdiag Hc, hρHc, LinearMap.comp_apply, hHc,
      torusWeight_angleBasis D C lam lamH hlam, hρ, smul_smul]
    congr 1
    rw [← mul_sub, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    simp only [VermaShifted.shift, wt]
    ring
  let z : VermaGL.center n := ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩
  have hcalc := VermaShifted.character_action_perm perm (VermaShifted.shift perm wt) act v hl hd z
  rw [VermaShifted.character_shift] at hcalc
  have hχz := hcent (transportedGel D C τ k)
  change act z v = χ' (transportedGel D C τ k) • v at hχz
  exact smul_left_injective ℂ hv (hχz.symm.trans hcalc)

end Parameter

omit [Module.Finite ℚ A] in
/-- The diagonal-torus parameter gives the lower Verma central character on each block of
the Harris summand. -/
theorem harrisIdentityComponentInfinitesimalCharacter :
    HarrisIdentityComponentInfinitesimalCharacterStatement.{u,v,w,h} D C := by
  let : Module.Finite ℚ A := D.finite_rat
  let realPlaces : Fintype (E →+* ℝ) := Fintype.ofFinite (E →+* ℝ)
  intro P hP χ hχ S hK hL
  dsimp only
  intro lam lamH hlam ρ dπ χ' hModule hχ' hcentral τ k
  let e : (S°).complexLieAlgebra ≃ₗ⁅ℂ⁆ 𝔲 := eM
  have he (X : (S°).lieAlgebra) :
      (e ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices = harrisAmbientMatrices D C (X : B) := by
    change (eM) ((1 : ℂ) ⊗ₜ[ℝ] X) = _
    rw [harrisIdentityComponentComplexLieEquiv_tmul, one_smul]
  let b := harrisUnitaryBlockEnvelopingInclusion τ (VermaCentral.gel n k)
  let z := transportedGel D C τ k
  let scalar := VermaShifted.character n
    (fun c => ((lamH τ c : ℝ) : ℂ) - (c.val : ℂ) + ((n : ℂ) - 1) / 2)
    ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩
  have hscalar : χ' z = scalar :=
    infinitesimalCharacter_transportedGel D C lam lamH hlam χ' hχ' τ k
  let f := harrisIdentityComponentSummandEmbedding P hP hχ S hK hL
  apply LinearMap.ext
  intro x
  apply harrisIdentityComponentSummandEmbedding_injective P hP hχ S hK hL
  change f (lift ℂ ((restrictLieAction P.lie S hL).comp j) b x) = f (scalar • x)
  calc
    _ = envelopingAction dπ z (f x) :=
      summandEmbedding_intertwines_enveloping P hP hχ S hK hL e he
        (ρ := ρ) (dπ := dπ) hModule b x
    _ = χ' z • f x := (LinearMap.congr_fun (hcentral z) (f x)).trans
      (Module.algebraMap_end_apply ℂ ℂ _ (χ' z) (f x))
    _ = f (scalar • x) := by rw [hscalar, map_smul]

end Langlands.RealReductive.Bridge
