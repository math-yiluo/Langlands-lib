import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.Bridge.SimilitudeSlices
import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.ZeroReductive
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.Instances.HarrisSimilitudeConnectedRealPointsProof
import Langlands.Shimura.PEL.HarrisNormOneTemperedGeometry

/-!
# The identity component of a real similitude group

For the linear real reductive realization `Rσ = similitudeReal σ h` of a real similitude group,
the identity component `G⁰` carries the realization `Rσ.identityComponent`. On `G⁰` the
multiplier is positive, and the group `⁰(G⁰)` of the identity component is the multiplier-one
subgroup `{g ∈ G⁰ | ν(g) = 1}`; on it the Cartan involution is conjugation by `(h(i), 1)`, so
`⁰(⁰(G⁰)) = ⁰(G⁰)`.

For the Harris similitude group (`harrisSimilitude D C`), the multiplier-one group `H = ker ν`
is connected and contained in `G⁰`, `⁰(G⁰)` is identified with `H`
(`harrisIdentityComponentZeroGroupEquiv`), and `G⁰` is of inner type.

General facts used on the way: compact subgroups lie in `⁰G`, the Cartan involution inverts
`exp(𝔭)`, a group with inner Cartan involution has `⁰G = G`, and the identity component of an
inner-type group is of inner type.
-/

noncomputable section

open scoped TensorProduct
open Langlands.Shimura Langlands.Shimura.KottwitzReal Langlands.LinearLieGroup

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive.Bridge

universe u v w

section General

variable {B G : Type*} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B] [TopologicalSpace B]
  [IsModuleTopology ℝ B] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

open private compact_le_zeroGroup from Langlands.Representation.RealReductive.Bridge.SimilitudeSlices

/-- A compact subgroup lies in `⁰G`: a continuous character to `ℝˣ` has bounded powers on it. -/
theorem le_zeroGroup_of_isCompact (R : RealReductiveGroup B G) (K : Subgroup G)
    (hK : IsCompact (K : Set G)) : K ≤ R.zeroGroup :=
  compact_le_zeroGroup R K hK

/-- The Cartan involution inverts the exponential of an element of `𝔭`. -/
theorem cartan_exp_pSpace (R : RealReductiveGroup B G) (X : R.pSpace) :
    R.cartan (R.exp (X : R.lieAlgebra)) = (R.exp (X : R.lieAlgebra))⁻¹ := by
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  apply R.isEmbedding.injective
  rw [R.toUnits_cartan, R.cartanUnits_apply, map_inv, inv_inj]
  apply Units.ext
  rw [AlgebraInvolution.units_val, R.coe_toUnits_exp, involution_apply_exp,
    R.mem_pSpace.mp X.property]

/-- The Cartan involution of `G⁰` is the restriction of that of `G`. -/
theorem coe_identityComponent_cartan (R : RealReductiveGroup B G)
    (g : Subgroup.connectedComponentOfOne G) :
    ((R.identityComponent.cartan g : Subgroup.connectedComponentOfOne G) : G) = R.cartan g := by
  apply R.toUnits_injective
  rw [← RealReductiveGroup.identityComponent_toUnits, R.identityComponent.toUnits_cartan,
    R.toUnits_cartan]
  rfl

/-- The Cartan involution of `⁰G` (for an inner-type group) is the restriction of that of `G`. -/
theorem coe_zeroReductive_cartan (R : RealReductiveGroup B G) (hR : R.IsInnerType)
    (g : R.zeroGroup) : (((R.zeroReductive hR).cartan g : R.zeroGroup) : G) = R.cartan g := by
  apply R.toUnits_injective
  rw [← RealReductiveGroup.zeroReductive_toUnits_apply R hR, (R.zeroReductive hR).toUnits_cartan,
    R.toUnits_cartan]
  rfl

/-- **A group whose Cartan involution is inner has `⁰G = G`**: if `θ(g) = c⁻¹ g c` for a fixed
`c : G`, write `g = k exp(X)` by the Cartan decomposition; `k` lies in the compact group `K ⊆ ⁰G`,
and for a continuous character `χ`, `χ(exp X) = χ(θ(exp X)) = χ(exp X)⁻¹`. -/
theorem zeroGroup_eq_top_of_cartan_eq_conj (R : RealReductiveGroup B G) (c : G)
    (hc : ∀ g, R.cartan g = c⁻¹ * g * c) : R.zeroGroup = ⊤ := by
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  have hk : R.maximalCompact ≤ R.zeroGroup :=
    le_zeroGroup_of_isCompact R R.maximalCompact R.isCompact_maximalCompact
  refine eq_top_iff.mpr fun g _ => ?_
  obtain ⟨e, he⟩ := (cartanDecomposition B G R).1
  obtain ⟨⟨k, X⟩, hkg⟩ := e.surjective g
  let p := R.exp (X : R.lieAlgebra)
  have hkp : (k : G) * p = g := by
    simpa only [he, R.cartanMap_apply, p] using hkg
  rw [← hkp]
  refine R.zeroGroup.mul_mem (hk k.property) ?_
  intro χ _
  have hχ : χ (R.cartan p) = χ p := by
    rw [hc, map_mul, map_mul, map_inv]
    simp [mul_comm]
  calc
    χ p ^ 2 = χ (R.cartan p) * χ p := by rw [hχ, pow_two]
    _ = 1 := by rw [cartan_exp_pSpace R X, map_inv, inv_mul_cancel]

omit [TopologicalSpace B] [IsModuleTopology ℝ B] in
private theorem mem_innerAutomorphismGroup_of_eq {L₁ L₂ : LieSubalgebra ℝ B} (hL : L₁ = L₂)
    (f₁ : L₁ ≃ₗ[ℝ] L₁) (f₂ : L₂ ≃ₗ[ℝ] L₂)
    (hf : ∀ X : L₁, ((f₁ X : L₁) : B) = (f₂ ⟨X, hL ▸ X.2⟩ : B))
    (h₂ : LinearMap.GeneralLinearGroup.ofLinearEquiv (f₂.baseChange ℝ ℂ L₂ L₂) ∈
      innerAutomorphismGroup (ℂ ⊗[ℝ] L₂)) :
    LinearMap.GeneralLinearGroup.ofLinearEquiv (f₁.baseChange ℝ ℂ L₁ L₁) ∈
      innerAutomorphismGroup (ℂ ⊗[ℝ] L₁) := by
  subst hL
  have : f₁ = f₂ := LinearEquiv.ext fun X => Subtype.ext (hf X)
  subst this
  exact h₂

/-- **The identity component of an inner-type group is of inner type**: `G⁰` and `G` have the
same Lie algebra (`identityComponent_lieAlgebra`), on which `Ad(g)` is the same conjugation. -/
theorem isInnerType_identityComponent (R : RealReductiveGroup B G) (hR : R.IsInnerType) :
    R.identityComponent.IsInnerType := by
  intro g
  have h := hR g
  rw [RealReductiveGroup.complexAdjoint_toLinearEquiv] at h ⊢
  exact mem_innerAutomorphismGroup_of_eq R.identityComponent_lieAlgebra _ _ (fun _ => rfl) h

end General

section Similitude

variable {A : Type w} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A) (h : AlgebraInvolution.PositiveComplexHom (σ.baseChange ℝ))

local notation "Rσ" => similitudeReal σ h
local notation "G⁰" => Subgroup.connectedComponentOfOne (σ.Points ℝ)

/-- The multiplier is positive on the identity component: its values form a connected set of
nonzero reals containing `1`. -/
theorem multiplier_pos_of_mem_connectedComponentOfOne {g : σ.Points ℝ} (hg : g ∈ G⁰) :
    0 < ((multiplier σ g : ℝˣ) : ℝ) := by
  have hc : Continuous fun x : σ.Points ℝ => ((multiplier σ x : ℝˣ) : ℝ) :=
    Units.continuous_val.comp (AlgebraInvolution.Points.continuous_multiplier σ ℝ)
  by_contra hneg
  push Not at hneg
  have hpc := (isPreconnected_connectedComponent (x := (1 : σ.Points ℝ))).image _ hc.continuousOn
  have h1 : (1 : ℝ) ∈ (fun x : σ.Points ℝ => ((multiplier σ x : ℝˣ) : ℝ)) ''
      connectedComponent (1 : σ.Points ℝ) :=
    ⟨1, mem_connectedComponent, by simp⟩
  have hg' : ((multiplier σ g : ℝˣ) : ℝ) ∈ (fun x : σ.Points ℝ => ((multiplier σ x : ℝˣ) : ℝ)) ''
      connectedComponent (1 : σ.Points ℝ) := ⟨g, hg, rfl⟩
  obtain ⟨x, _, hx⟩ := hpc.Icc_subset hg' h1 ⟨hneg, zero_le_one⟩
  exact (multiplier σ x).ne_zero hx

/-- An element of `⁰(G⁰)` has multiplier one. -/
theorem multiplier_eq_one_of_mem_identityComponent_zeroGroup {g : G⁰}
    (hg : g ∈ (Rσ).identityComponent.zeroGroup) : multiplier σ (g : σ.Points ℝ) = 1 := by
  have hχ := hg ((multiplier σ).comp (G⁰).subtype)
    ((AlgebraInvolution.Points.continuous_multiplier σ ℝ).comp continuous_subtype_val)
  have hpos := multiplier_pos_of_mem_connectedComponentOfOne σ g.2
  have hsq : ((multiplier σ (g : σ.Points ℝ) : ℝˣ) : ℝ) ^ 2 = 1 := by
    have := congrArg Units.val hχ
    simpa using this
  apply Units.ext
  rcases sq_eq_one_iff.mp hsq with h1 | h1
  · simpa using h1
  · linarith

local notation "B" => (ℝ ⊗[ℚ] A)

open SimilitudeAmbient

export private imaginaryUnitPoint from Langlands.Representation.RealReductive.Bridge.SimilitudeSlices

open private cartan_eq_conjugation_of_multiplier_one from Langlands.Representation.RealReductive.Bridge.SimilitudeSlices

/-- On multiplier-one similitudes the Cartan involution is conjugation by `(h(i), 1)`. -/
theorem similitudeReal_cartan_eq_conj (g : σ.Points ℝ) (hg : multiplier σ g = 1) :
    (Rσ).cartan g = (imaginaryUnitPoint σ h)⁻¹ * g * imaginaryUnitPoint σ h :=
  cartan_eq_conjugation_of_multiplier_one σ h g hg

open private exp_projections from Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions

/-- `(h(i), 1)` lies in the identity component: it is `exp((π/2) h(i), 0)`. -/
theorem imaginaryUnitPoint_mem_connectedComponentOfOne : imaginaryUnitPoint σ h ∈ G⁰ := by
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  let tB : TopologicalSpace B := moduleTopology ℝ B
  have : IsModuleTopology ℝ B := ⟨rfl⟩
  let := moduleNormedRing B
  let := moduleNormedAlgebra B
  have := moduleNormedRing_completeSpace B
  let Y : SimilitudeAmbient A :=
    (show SimilitudeAmbient A from ((Real.pi / 2 : ℝ) • h.val.hom Complex.I, (0 : ℝ)))
  have hY : Y ∈ (Rσ).lieAlgebra := by
    rw [mem_similitudeReal_lieAlgebra_iff]
    change (Real.pi / 2 : ℝ) • h.val.hom Complex.I +
        σ.baseChange ℝ ((Real.pi / 2 : ℝ) • h.val.hom Complex.I) = algebraMap ℝ B 0
    rw [map_smul, h.val.star_compatible, Complex.star_def, Complex.conj_I, ← smul_add,
      map_neg, add_neg_cancel, smul_zero, map_zero]
  have hcont : Continuous h.val.hom := h.val.hom.toLinearMap.continuous_of_finiteDimensional
  have he : (Rσ).exp ⟨Y, hY⟩ = imaginaryUnitPoint σ h := by
    apply (Rσ).toUnits_injective
    apply Units.ext
    rw [(Rσ).coe_toUnits_exp]
    obtain ⟨hfst, hsnd⟩ := exp_projections Y
    apply SimilitudeAmbient.ext
    · rw [hfst]
      change NormedSpace.exp ((Real.pi / 2 : ℝ) • h.val.hom Complex.I) = h.val.hom Complex.I
      rw [← map_smul, ← NormedSpace.map_exp h.val.hom hcont, ← Complex.exp_eq_exp_ℂ,
        Complex.real_smul]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
    · rw [hsnd]
      change NormedSpace.exp (0 : ℝ) = 1
      exact NormedSpace.exp_zero
  rw [← he]
  exact (Rσ).exp_mem_connectedComponentOfOne _

/-- **The group `⁰(G⁰)` is the multiplier-one subgroup of `G⁰`** (converse direction): write
`g = k exp(X)` by the Cartan decomposition of `G⁰`; `k` is in the compact group `K⁰ ⊆ ⁰(G⁰)`,
and `p = exp(X)` has multiplier one, so its Cartan image `p⁻¹` is also its conjugate by
`(h(i), 1) ∈ G⁰`, whence `χ(p)² = 1` for every continuous character `χ` of `G⁰`. -/
theorem mem_identityComponent_zeroGroup_of_multiplier_eq_one {g : G⁰}
    (hg : multiplier σ (g : σ.Points ℝ) = 1) : g ∈ (Rσ).identityComponent.zeroGroup := by
  let R := (Rσ).identityComponent
  change g ∈ R.zeroGroup
  let := moduleNormedRing (SimilitudeAmbient A)
  let := moduleNormedAlgebra (SimilitudeAmbient A)
  have := moduleNormedRing_completeSpace (SimilitudeAmbient A)
  have hk : R.maximalCompact ≤ R.zeroGroup :=
    le_zeroGroup_of_isCompact R R.maximalCompact R.isCompact_maximalCompact
  obtain ⟨e, he⟩ := (cartanDecomposition (SimilitudeAmbient A) G⁰ R).1
  obtain ⟨⟨k, X⟩, hkg⟩ := e.surjective g
  let p := R.exp (X : R.lieAlgebra)
  have hkp : (k : G⁰) * p = g := by
    simpa only [he, R.cartanMap_apply, p] using hkg
  have hkν : multiplier σ ((k : G⁰) : σ.Points ℝ) = 1 :=
    multiplier_eq_one_of_mem_identityComponent_zeroGroup σ h (hk k.property)
  have hpν : multiplier σ ((p : G⁰) : σ.Points ℝ) = 1 := by
    have hfactor : p = (k : G⁰)⁻¹ * g := by rw [← hkp, inv_mul_cancel_left]
    rw [hfactor, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hkν, hg, inv_one,
      one_mul]
  rw [← hkp]
  refine R.zeroGroup.mul_mem (hk k.property) ?_
  intro χ _
  let c : G⁰ := ⟨imaginaryUnitPoint σ h, imaginaryUnitPoint_mem_connectedComponentOfOne σ h⟩
  have hθ : R.cartan p = c⁻¹ * p * c := by
    apply Subtype.ext
    rw [coe_identityComponent_cartan, similitudeReal_cartan_eq_conj σ h _ hpν]
    rfl
  have hχ : χ (R.cartan p) = χ p := by
    rw [hθ, map_mul, map_mul, map_inv]
    simp [mul_comm]
  calc
    χ p ^ 2 = χ (R.cartan p) * χ p := by rw [hχ, pow_two]
    _ = 1 := by rw [cartan_exp_pSpace R X, map_inv, inv_mul_cancel]

omit [Module.Finite ℚ A] in
/-- `(h(i), 1)` has multiplier one. -/
theorem multiplier_imaginaryUnitPoint : multiplier σ (imaginaryUnitPoint σ h) = 1 :=
  rfl

/-- **`⁰(G⁰)` is the multiplier-one subgroup of `G⁰`.** -/
theorem mem_identityComponent_zeroGroup_iff {g : G⁰} :
    g ∈ (Rσ).identityComponent.zeroGroup ↔ multiplier σ (g : σ.Points ℝ) = 1 :=
  ⟨multiplier_eq_one_of_mem_identityComponent_zeroGroup σ h,
    mem_identityComponent_zeroGroup_of_multiplier_eq_one σ h⟩

/-- **`⁰(⁰(G⁰)) = ⁰(G⁰)`**: on `⁰(G⁰)` every element has multiplier one, so the Cartan
involution is conjugation by `(h(i), 1) ∈ ⁰(G⁰)`. -/
theorem identityComponent_zeroReductive_zeroGroup_eq_top
    (hR : (Rσ).identityComponent.IsInnerType) :
    ((Rσ).identityComponent.zeroReductive hR).zeroGroup = ⊤ := by
  let c : (Rσ).identityComponent.zeroGroup :=
    ⟨⟨imaginaryUnitPoint σ h, imaginaryUnitPoint_mem_connectedComponentOfOne σ h⟩,
      mem_identityComponent_zeroGroup_of_multiplier_eq_one σ h (multiplier_imaginaryUnitPoint σ h)⟩
  refine zeroGroup_eq_top_of_cartan_eq_conj _ c fun g => ?_
  apply Subtype.ext
  apply Subtype.ext
  rw [coe_zeroReductive_cartan, coe_identityComponent_cartan,
    similitudeReal_cartan_eq_conj σ h _
      (multiplier_eq_one_of_mem_identityComponent_zeroGroup σ h g.2)]
  rfl

end Similitude

/-! ## The Harris similitude group -/

section Harris

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

include C in
/-- The multiplier-one group `H = ker ν` of the Harris similitude group is connected: it is the
connected component of `1` in the norm-one group (`connectedComponent_normOne`). -/
theorem isConnected_multiplier_ker :
    IsConnected ((multiplier D.rationalInvolution).ker : Set (D.rationalInvolution.Points ℝ)) := by
  have hc := (isConnected_connectedComponent (x := (1 : normOne D.rationalInvolution))).image
    (fun x => (x : D.rationalInvolution.Points ℝ)) continuous_subtype_val.continuousOn
  convert hc using 1
  rw [connectedComponent_normOne D C]
  ext g
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_image, Set.mem_ofPred_eq,
    OneMemClass.coe_one, map_one]
  constructor
  · intro hg
    refine ⟨⟨g, ?_⟩, hg, rfl⟩
    change multiplier D.rationalInvolution g ^ 2 = 1
    rw [hg, one_pow]
  · rintro ⟨x, hx, rfl⟩
    exact hx

include C in
/-- `H` is a connected space. -/
theorem connectedSpace_multiplier_ker : ConnectedSpace (multiplier D.rationalInvolution).ker :=
  isConnected_iff_connectedSpace.mp (isConnected_multiplier_ker D C)

include C in
/-- `H` lies in the identity component `G⁰`. -/
theorem multiplier_ker_subset_connectedComponent :
    ((multiplier D.rationalInvolution).ker : Set (D.rationalInvolution.Points ℝ)) ⊆
      connectedComponent 1 := fun _ hg =>
  (isConnected_multiplier_ker D C).isPreconnected.subset_connectedComponent (one_mem _) hg

/-- **`⁰G°` of the Harris similitude group is `H`**: for `R° = (harrisSimilitude D C).identityComponent`,
the group `⁰(G⁰)` is identified with the multiplier-one group `H = ker ν` by the inclusions into
the real similitudes. -/
def harrisIdentityComponentZeroGroupEquiv :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).identityComponent.zeroGroup ≃ₜ* (multiplier D.rationalInvolution).ker :=
  letI : Module.Finite ℚ A := D.finite_rat
  { toFun := fun g => ⟨g.1.1,
      multiplier_eq_one_of_mem_identityComponent_zeroGroup D.rationalInvolution
        (D.realPositiveKottwitzHom C) g.2⟩
    invFun := fun x => ⟨⟨x, multiplier_ker_subset_connectedComponent D C x.2⟩,
      mem_identityComponent_zeroGroup_of_multiplier_eq_one D.rationalInvolution
        (D.realPositiveKottwitzHom C) (MonoidHom.mem_ker.mp x.2)⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- `harrisIdentityComponentZeroGroupEquiv` is the identity on underlying similitudes. -/
@[simp] theorem coe_harrisIdentityComponentZeroGroupEquiv
    (g : letI : Module.Finite ℚ A := D.finite_rat
      (harrisSimilitude D C).identityComponent.zeroGroup) :
    ((harrisIdentityComponentZeroGroupEquiv D C g : (multiplier D.rationalInvolution).ker) :
      D.rationalInvolution.Points ℝ) = g.1.1 :=
  rfl

/-- `⁰G°` of the Harris similitude group is connected. -/
theorem connectedSpace_harrisIdentityComponent_zeroGroup :
    letI : Module.Finite ℚ A := D.finite_rat
    ConnectedSpace (harrisSimilitude D C).identityComponent.zeroGroup :=
  letI : Module.Finite ℚ A := D.finite_rat
  haveI := connectedSpace_multiplier_ker D C
  (harrisIdentityComponentZeroGroupEquiv D C).symm.toHomeomorph.surjective.connectedSpace
    (harrisIdentityComponentZeroGroupEquiv D C).symm.toHomeomorph.continuous

/-- The identity component of the Harris similitude group is of inner type: the Harris similitude
group has connected real points (`harrisSimilitudeConnectedRealPoints`), hence is of inner type
(`connectedRealPointsInnerType`), and so is its identity component. -/
theorem isInnerType_harrisIdentityComponent :
    letI : Module.Finite ℚ A := D.finite_rat
    (harrisSimilitude D C).identityComponent.IsInnerType :=
  letI : Module.Finite ℚ A := D.finite_rat
  isInnerType_identityComponent _
    (connectedRealPointsInnerType _ _ _ (harrisSimilitudeConnectedRealPoints D C))

end Harris

end Langlands.RealReductive.Bridge
