import Langlands.Shimura.PEL.HarrisTaylorCMBettiGroupComparison
import Langlands.Shimura.Unitary.HarrisUnitaryDomainOpen

/-! # Open patches of the actual Harris double quotient -/

noncomputable section

open NumberField _root_.Algebra Topology
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)

local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "X₁" => HarrisUnitaryDomain n (E →+* ℝ) C.distinguished
local notation "X" => Gℝ ⧸ harrisKInfinity n (E →+* ℝ) C.distinguished
local notation "unitary" =>
  harrisUnitaryDomainInclusion (n := n) (I := E →+* ℝ) (d := C.distinguished)
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
local notation "π" => cmHarrisComplexProjection D C U

variable (t : HarrisRealGroup n (E →+* ℝ) C.distinguished)
  (g : D.rationalInvolution.FiniteAdelicPoints)

local notation "Δ" => cmHarrisComponentLattice D C U t g

/-- The arithmetic lattice and its rational stabilizer are isomorphic by the actual
archimedean map. -/
def cmHarrisRationalComponentEquiv : cmHarrisRationalComponentGroup D U g ≃*
    cmHarrisComponentLattice D C U t g :=
  MulEquiv.ofBijective ((cmHarrisRealComponentMap D C U t g).codRestrict
    (cmHarrisComponentLattice D C U t g) fun γ => ⟨γ, rfl⟩)
    ⟨fun _ _ h => cmHarrisRealComponentMap_injective D C U t g (congrArg Subtype.val h),
      fun δ => by
        obtain ⟨γ, hγ⟩ := δ.property
        exact ⟨γ, Subtype.ext hγ⟩⟩

@[simp]
theorem cmHarrisRationalComponentEquiv_apply_val (γ : cmHarrisRationalComponentGroup D U g) :
    (cmHarrisRationalComponentEquiv D C U t g γ).val = cmHarrisRealComponentMap D C U t g γ :=
  rfl

/-- A rational map between points of the same archimedean slice, stabilizing the
finite-adelic class, has multiplier one and acts through the component lattice. -/
theorem cmHarrisComponentSlice_relation (x y : X₁) (γ : Γ)
    (hfinite : g⁻¹ * diag γ * g ∈ Kf)
    (hreal : t • (unitary y : X) = C.rationalMap γ • (t • unitary x)) :
    ∃ η : cmHarrisRationalComponentGroup D U g, η.val = γ ∧
      y = (cmHarrisRationalComponentEquiv D C U t g η : Δ) • x := by
  have hpos := harris_multiplier_pos_of_smul_slice (lt_trans Nat.zero_lt_one D.rank_gt_one)
    t (C.rationalMap γ) x y hreal
  rw [C.rationalMap_multiplier] at hpos
  have hγpos : 0 < (D.rationalInvolution.multiplier γ : ℚˣ).val := by
    change 0 < ((D.rationalInvolution.multiplier γ : ℚˣ).val : ℝ) at hpos
    exact_mod_cast hpos
  let η : cmHarrisRationalComponentGroup D U g := ⟨γ,
    (mem_cmHarrisRationalComponentGroup D U g γ).2 ⟨hfinite,
      cmHarris_component_multiplier_eq_one D U g γ hfinite hγpos⟩⟩
  refine ⟨η, rfl, harrisUnitaryDomainInclusion_injective ?_⟩
  change unitary y = unitary (cmHarrisRealComponentMap D C U t g η • x)
  rw [harrisUnitaryDomainInclusion_smul, cmHarrisRealComponentMap_inclusion]
  have he := congrArg (fun z : X => t⁻¹ • z) hreal
  simpa only [mul_smul, inv_smul_smul] using he

/-- The patch in the covering presentation with archimedean translate `γ t`
and finite coordinate in `ι γ g Kf`. -/
def cmHarrisComponentPatch (γ : Γ) (p : X₁ × Kf) : C.Domain × Gf :=
  (show C.Domain from C.rationalMap γ • (t • (unitary p.1 : X)),
    diag γ * g * p.2.val)

omit [IsScalarTower E F A] in
/-- Each component patch is open in the product presentation. -/
theorem isOpenMap_cmHarrisComponentPatch (γ : Γ) :
    IsOpenMap (cmHarrisComponentPatch D C U t g γ) := by
  change IsOpenMap (Prod.map (fun x : X₁ => C.rationalMap γ • (t • (unitary x : X)))
    (fun k : Kf => diag γ * g * k.val))
  exact ((isOpenMap_smul (α := X) (C.rationalMap γ)).comp
    ((isOpenMap_smul (α := X) t).comp (isOpenMap_harrisUnitaryDomainInclusion
      (lt_trans Nat.zero_lt_one D.rank_gt_one)))).prodMap
    ((Homeomorph.mulLeft (diag γ * g)).isOpenMap.comp
      (CompactOpenLevel.inverseOpposite U.obj).openSubgroup.isOpen.isOpenMap_subtype_val)

omit [IsScalarTower E F A] in
theorem continuous_cmHarrisComponentPatch (γ : Γ) :
    Continuous (cmHarrisComponentPatch D C U t g γ) := by
  have hr : Continuous (fun x : X₁ => C.rationalMap γ • (t • (unitary x : X))) :=
    (continuous_harrisUnitaryDomainInclusion.const_smul t).const_smul (C.rationalMap γ)
  exact (hr.comp continuous_fst).prodMk
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd))

omit [IsScalarTower E F A] in
@[simp]
theorem cmHarrisComplexProjection_componentPatch (γ : Γ) (p : X₁ × Kf) :
    π (cmHarrisComponentPatch D C U t g γ p) = cmHarrisComponentPoint D C U t g p.1 := by
  symm
  exact (LevelSpace.mk_eq_mk (ι := diag) Kf _ _).2
    ⟨γ, p.2.val, p.2.property, rfl, rfl⟩

omit [IsScalarTower E F A] in
/-- Every representative of a class in the component is in a rational translate of
its open patch. -/
theorem exists_cmHarrisComponentPatch (y : X₁) (p : C.Domain × Gf)
    (h : cmHarrisComponentPoint D C U t g y = π p) :
    ∃ (γ : Γ) (k : Kf), cmHarrisComponentPatch D C U t g γ (y, k) = p := by
  obtain ⟨γ, k, hk, h₁, h₂⟩ := (LevelSpace.mk_eq_mk (ι := diag) Kf _ _).1 h
  exact ⟨γ, ⟨k, hk⟩, Prod.ext h₁.symm h₂.symm⟩

/-- On an overlap, the lattice element with rational lift `δ⁻¹ γ` relates
coordinates on the two patches. -/
theorem cmHarrisComponentPatch_overlap (γ δ : Γ) (p q : X₁ × Kf)
    (h : cmHarrisComponentPatch D C U t g γ p = cmHarrisComponentPatch D C U t g δ q) :
    ∃ η : cmHarrisRationalComponentGroup D U g, η.val = δ⁻¹ * γ ∧
      q.1 = (cmHarrisRationalComponentEquiv D C U t g η : Δ) • p.1 := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change C.rationalMap γ • (t • (unitary p.1 : X)) =
    C.rationalMap δ • (t • (unitary q.1 : X)) at h₁
  change diag γ * g * p.2.val = diag δ * g * q.2.val at h₂
  apply cmHarrisComponentSlice_relation D C U t g p.1 q.1 (δ⁻¹ * γ)
  · have e : g⁻¹ * diag (δ⁻¹ * γ) * g = q.2.val * p.2.val⁻¹ := by
      rw [map_mul, map_inv]
      calc
        _ = g⁻¹ * (diag δ)⁻¹ * (diag γ * g * p.2.val) * p.2.val⁻¹ := by group
        _ = q.2.val * p.2.val⁻¹ := by rw [h₂]; group
    rw [e]
    exact Subgroup.mul_mem _ q.2.property (Subgroup.inv_mem _ p.2.property)
  · have e := congrArg (fun z : X => (C.rationalMap δ)⁻¹ • z) h₁.symm
    simpa only [map_mul, map_inv, mul_smul, inv_smul_smul] using e

omit [IsScalarTower E F A] in
/-- Applying the double-quotient relation to a patch is multiplication of its rational
label and right translation of its level coordinate. -/
theorem cmHarrisComponentPatch_translate (γ δ : Γ) (p : X₁ × Kf) (k : Kf) :
    cmHarrisComponentPatch D C U t g (δ * γ) (p.1, p.2 * k) =
      (δ • ((cmHarrisComponentPatch D C U t g γ p).1 : C.Domain),
        diag δ * (cmHarrisComponentPatch D C U t g γ p).2 * k.val) := by
  apply Prod.ext
  · change C.rationalMap (δ * γ) • (t • (unitary p.1 : X)) =
      C.rationalMap δ • (C.rationalMap γ • (t • (unitary p.1 : X)))
    rw [map_mul, mul_smul]
  · simp only [cmHarrisComponentPatch, map_mul, Subgroup.coe_mul, mul_assoc]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
