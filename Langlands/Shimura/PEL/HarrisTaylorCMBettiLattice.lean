import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMCoefficientDiagram
import Mathlib.Algebra.Module.Submodule.Equiv

/-! # The transported integral lattice in the Betti frame of the Harris CM level -/

noncomputable section

open CategoryTheory TopologicalSpace Opposite
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.Coefficients

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (p : Langlands.Global.FinitePlace ℚ) (U : SmallCMLevel D)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "R" => HarrisCoefficientIntegers K p
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "V" => B ⊗[K] W
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "act" => ρ.harrisAdelic p
local notation "Λ" => harrisLattice ρ p Kf
local notation "levelAction" => harrisLatticeAction ρ p Kf

/-- The lattice in the Betti frame over `(x,g)` is obtained by acting on the fixed
compact-level lattice by `g`. It depends only on the finite-adelic coordinate. -/
def cmHarrisBettiLattice (g : Gf) : Submodule R V :=
  (Λ).map ((act g).restrictScalars R).toLinearMap

/-- Change from the fixed lattice to the Betti frame at a given adelic coordinate. -/
def cmHarrisBettiLatticeFrame (g : Gf) : Λ ≃ₗ[R] cmHarrisBettiLattice D ρ p U g :=
  ((act g).restrictScalars R).submoduleMap Λ

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisBettiLatticeFrame_apply (g : Gf) (v : Λ) :
    ((cmHarrisBettiLatticeFrame D ρ p U g v : cmHarrisBettiLattice D ρ p U g) : V) =
      act g v := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Acting by an element of the ordinary compact level preserves the whole fixed lattice. -/
private theorem cmHarrisLattice_map_level (k : (Kf).subgroup) :
    (Λ).map ((act k).restrictScalars R).toLinearMap = Λ := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact harrisLattice_stable ρ p Kf k y hy
  · intro hx
    refine ⟨act (k⁻¹ : (Kf).subgroup) x, harrisLattice_stable ρ p Kf k⁻¹ x hx, ?_⟩
    change act k (act (k⁻¹ : (Kf).subgroup) x) = x
    rw [← LinearEquiv.mul_apply, ← map_mul]
    simp

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The Betti-frame lattice is independent of the right-level representative. -/
theorem cmHarrisBettiLattice_mul_level (g : Gf) (k : (Kf).subgroup) :
    cmHarrisBettiLattice D ρ p U (g * k) = cmHarrisBettiLattice D ρ p U g := by
  calc
    cmHarrisBettiLattice D ρ p U (g * k) =
        ((Λ).map ((act k).restrictScalars R).toLinearMap).map
          ((act g).restrictScalars R).toLinearMap := by
      have hmul : ((act (g * k)).restrictScalars R).toLinearMap =
          ((act g).restrictScalars R).toLinearMap ∘ₗ
            ((act k).restrictScalars R).toLinearMap := by
        apply LinearMap.ext
        intro x
        exact congrArg (fun e : V ≃ₗ[B] V => e x) (map_mul act g (k : Gf))
      unfold cmHarrisBettiLattice
      rw [← Submodule.map_comp, ← hmul]
    _ = _ := by rw [cmHarrisLattice_map_level D ρ p U k]; rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The same adelic action transports the entire Betti-frame lattice under left multiplication. -/
theorem cmHarrisBettiLattice_left_mul (a g : Gf) :
    cmHarrisBettiLattice D ρ p U (a * g) =
      (cmHarrisBettiLattice D ρ p U g).map ((act a).restrictScalars R).toLinearMap := by
  unfold cmHarrisBettiLattice
  rw [← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  exact congrArg (fun e : V ≃ₗ[B] V => e x) (map_mul act a g)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The rational action in the extended Betti frame is the scalar extension of the
original rational coefficient action. -/
theorem cmHarrisBettiLattice_diagonal_tmul (γ : D.rationalInvolution.similitudes)
    (b : B) (w : W) :
    act (D.rationalInvolution.finiteAdelicDiagonal γ) (b ⊗ₜ[K] w) =
      b ⊗ₜ[K] cmHarrisRationalAction D ρ γ w := by
  apply (harrisCoefficientEquiv K p W).injective
  funext l
  rw [ρ.harrisCoefficientEquiv_diagonal, harrisCoefficientEquiv_tmul,
    harrisCoefficientEquiv_tmul]
  exact LinearEquiv.baseChange_tmul K (FiniteCompletion K l.1) W W _ _

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- A left translate scales the Betti value, and a right level translate changes its
relative coordinate by the inverse of the right transporter. -/
theorem cmHarrisBettiLatticeFrame_symm_mul {a b h : Gf} (k : (Kf).subgroup)
    (hb : b = h * a * k) (v : cmHarrisBettiLattice D ρ p U a)
    (w : cmHarrisBettiLattice D ρ p U b) (hw : (w : V) = act h v) :
    (cmHarrisBettiLatticeFrame D ρ p U b).symm w =
      ((levelAction).ρ k⁻¹).asHom.hom ((cmHarrisBettiLatticeFrame D ρ p U a).symm v) := by
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  have hv : act a ((cmHarrisBettiLatticeFrame D ρ p U a).symm v : V) = (v : V) :=
    congrArg Subtype.val ((cmHarrisBettiLatticeFrame D ρ p U a).apply_symm_apply v)
  have hinv (y : V) : act k (act (k⁻¹ : (Kf).subgroup) y) = y := by
    rw [← LinearEquiv.mul_apply, ← map_mul]
    simp
  have hmul (y : V) : act b y = act h (act a (act k y)) := by
    rw [hb, map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
  change (w : V) = act b (act (k⁻¹ : (Kf).subgroup)
    ((cmHarrisBettiLatticeFrame D ρ p U a).symm v : V))
  rw [hmul, hinv, hv, hw]

variable (O : Set (cmHarrisComplexPoints D C U))
local notation "Points" => (C.Domain × Gf)
local notation "Up" => cmHarrisComplexProjection D C U ⁻¹' O
local notation "diagonal" => D.rationalInvolution.finiteAdelicDiagonal

/-- Betti-frame functions with the scalar-extended rational action, before imposing
the pointwise lattice condition. -/
def cmHarrisAdicBettiLocalSections : Submodule B (Up → V) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (x y : Up) (γ : D.rationalInvolution.similitudes) (k : Gf),
      k ∈ (Kf).subgroup → (y : Points).1 = γ • (x : Points).1 →
      (y : Points).2 = diagonal γ * (x : Points).2 * k → f y = act (diagonal γ) (f x)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun x y γ k hk h₁ h₂ => by
    simp [hf.2 x y γ k hk h₁ h₂, hg.2 x y γ k hk h₁ h₂]⟩
  smul_mem' b f hf := ⟨hf.1.comp (b • ·), fun x y γ k hk h₁ h₂ => by
    simp [hf.2 x y γ k hk h₁ h₂]⟩

/-- The integral Betti-frame functions take values in the transported lattice at
each point of the preimage. -/
def cmHarrisIntegralBettiLocalSections : Submodule R (Up → V) :=
  (cmHarrisAdicBettiLocalSections D C ρ p U O).restrictScalars R ⊓
    Submodule.pi Set.univ (fun x : Up => cmHarrisBettiLattice D ρ p U (x : Points).2)

/-- The value of an integral section as an element of its local lattice. -/
def cmHarrisIntegralBettiLocalValue (s : cmHarrisIntegralBettiLocalSections D C ρ p U O)
    (x : Up) : cmHarrisBettiLattice D ρ p U (x : Points).2 :=
  ⟨s.1 x, s.property.2 x (Set.mem_univ x)⟩

/-- Restrict integral sections while retaining their Betti frame. -/
def cmHarrisIntegralBettiLocalSectionsRestrict {O' : Set (cmHarrisComplexPoints D C U)}
    (h : O' ⊆ O) :
    cmHarrisIntegralBettiLocalSections D C ρ p U O →ₗ[R]
      cmHarrisIntegralBettiLocalSections D C ρ p U O' where
  toFun s := by
    let f : (cmHarrisComplexProjection D C U ⁻¹' O') → Up := Set.inclusion (Set.preimage_mono h)
    refine ⟨s.val ∘ f, ⟨⟨s.property.1.1.comp_continuous (continuous_inclusion _), ?_⟩, ?_⟩⟩
    · intro x y γ k hk h₁ h₂
      exact s.property.1.2 (f x) (f y) γ k hk h₁ h₂
    · intro x _
      exact s.property.2 (f x) (Set.mem_univ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisIntegralBettiLocalSectionsRestrict_apply
    {O' : Set (cmHarrisComplexPoints D C U)} (h : O' ⊆ O)
    (s : cmHarrisIntegralBettiLocalSections D C ρ p U O)
    (x : cmHarrisComplexProjection D C U ⁻¹' O') :
    (cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U O h s).val x =
      s.val (Set.inclusion (Set.preimage_mono h) x) := rfl

/-- Its relative value in the fixed compact-level lattice. -/
def cmHarrisIntegralBettiRelativeValue (s : cmHarrisIntegralBettiLocalSections D C ρ p U O)
    (x : Up) : Λ :=
  (cmHarrisBettiLatticeFrame D ρ p U (x : Points).2).symm
    (cmHarrisIntegralBettiLocalValue D C ρ p U O s x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- Quotient-level equivariance of the relative values. -/
theorem cmHarrisIntegralBettiRelativeValue_equivariant
    (s : cmHarrisIntegralBettiLocalSections D C ρ p U O)
    (x y : Up) (γ : D.rationalInvolution.similitudes) (k : (Kf).subgroup)
    (h₁ : (y : Points).1 = γ • (x : Points).1)
    (h₂ : (y : Points).2 = diagonal γ * (x : Points).2 * k) :
    cmHarrisIntegralBettiRelativeValue D C ρ p U O s y =
      ((levelAction).ρ k⁻¹).asHom.hom (cmHarrisIntegralBettiRelativeValue D C ρ p U O s x) :=
  cmHarrisBettiLatticeFrame_symm_mul D ρ p U k h₂ _ _
    (s.property.1.2 x y γ k k.property h₁ h₂)

/-- The image of the relative value in the scalar-power quotient `Λ / m ^ j Λ`. For `m ≠ 0`
this is a finite reduction of the lattice (`harrisTorsionAction_finite`). -/
def cmHarrisIntegralBettiRelativeReduction (m j : ℕ)
    (s : cmHarrisIntegralBettiLocalSections D C ρ p U O) (x : Up) :
    (harrisTorsionAction ρ p Kf m j).V :=
  Submodule.Quotient.mk (cmHarrisIntegralBettiRelativeValue D C ρ p U O s x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The relative reduction is locally constant. On the intersection of a constant-value
neighborhood with the inverse image of a right congruence coset, the relative values
change by a kernel element. -/
theorem isLocallyConstant_cmHarrisIntegralBettiRelativeReduction (m : ℕ) (hm : m ≠ 0)
    (j : ℕ) (s : cmHarrisIntegralBettiLocalSections D C ρ p U O) :
    IsLocallyConstant (cmHarrisIntegralBettiRelativeReduction D C ρ p U O m j s) := by
  let N := harrisCongruenceKernel ρ p Kf m j
  let Q : Set Gf := Subtype.val '' (N : Set (Kf).subgroup)
  have hQ : IsOpen Q := (Kf).openSubgroup.isOpen.isOpenMap_subtype_val _
    (harrisCongruenceKernel_isOpen ρ p Kf m hm j)
  apply (IsLocallyConstant.iff_exists_open _).2
  intro x
  obtain ⟨S, hS, hxS, hconst⟩ := s.property.1.1.exists_open x
  let rightRelative : Up → Gf := fun y => (x : Points).2⁻¹ * (y : Points).2
  have hc : Continuous rightRelative :=
    continuous_const.mul (continuous_snd.comp continuous_subtype_val)
  refine ⟨S ∩ rightRelative ⁻¹' Q, hS.inter (hQ.preimage hc), ⟨hxS, ?_⟩, ?_⟩
  · change (x : Points).2⁻¹ * (x : Points).2 ∈ Q
    rw [inv_mul_cancel]
    exact ⟨1, N.one_mem, rfl⟩
  · intro y hy
    obtain ⟨k, hk, hxy⟩ := hy.2
    have hb : (y : Points).2 = 1 * (x : Points).2 * (k : Gf) := by
      change (k : Gf) = (x : Points).2⁻¹ * (y : Points).2 at hxy
      rw [hxy, one_mul, ← mul_assoc, mul_inv_cancel, one_mul]
    have he := cmHarrisBettiLatticeFrame_symm_mul D ρ p U k hb
      (cmHarrisIntegralBettiLocalValue D C ρ p U O s x)
      (cmHarrisIntegralBettiLocalValue D C ρ p U O s y) (by
        simp only [map_one, LinearEquiv.coe_one, id_eq, cmHarrisIntegralBettiLocalValue]
        exact hconst y hy.1)
    have hkinv : k⁻¹ ∈ congruenceKernel (harrisCoefficientScalarIdeal K p m)
        levelAction j := N.inv_mem hk
    have hki := (mem_congruenceKernel _ _ _ _).1 hkinv
    unfold cmHarrisIntegralBettiRelativeReduction cmHarrisIntegralBettiRelativeValue
    rw [he]
    exact hki _

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
