import Langlands.Shimura.PEL.HarrisTaylorCMBettiRationalEvaluation
import Langlands.Shimura.PEL.HarrisTaylorCMBettiSectionLimit

/-! # Comparison of scalar extensions of Betti sections -/

noncomputable section

open CategoryTheory TopologicalSpace Topology
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Global AdelicFunctoriality Langlands.Shimura.Coefficients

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
local notation "Points" => (C.Domain × Gf)
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "q" => cmHarrisComplexProjection D C U
local notation "B" => K ⊗[ℚ] FiniteCompletion ℚ p
local notation "R" => HarrisCoefficientIntegers K p
local notation "V" => B ⊗[K] W
local notation "ℓ" => harrisCoefficientPrime p
local notation "Kf" => CompactOpenLevel.inverseOpposite U.obj
local notation "diag" => D.rationalInvolution.finiteAdelicDiagonal
local notation "ract" => cmHarrisRationalAction D ρ
local notation "act" => ρ.harrisAdelic p

variable (l : FinitePlacesAbove K p)

local notation "S" => FiniteCompletion K (Subtype.val l)
local notation "Vₗ" => S ⊗[K] W
local notation "aₗ(" γ ")" => LinearEquiv.baseChange K S W W (ract γ)
local instance : Algebra R S := harrisCoefficientComponentAlgebra K p l

variable (O : Opens (cmHarrisComplexPoints D C U))
local notation "Up" => q ⁻¹' (O : Set Sh)
local notation "IL" => cmHarrisIntegralBettiLocalSections D C ρ p U (O : Set Sh)
local notation "BS" => cmHarrisLocalSections D C ρ U (O : Set Sh)

/-- The locally constant sections in the Betti frame with completed coefficient values. -/
def cmHarrisCompletedBettiLocalSections : Submodule S (Up → Vₗ) where
  carrier := {f | IsLocallyConstant f ∧
    ∀ (x y : Up) (γ : D.rationalInvolution.similitudes) (k : Gf),
      k ∈ (Kf).subgroup → y.1.1 = γ • x.1.1 → y.1.2 = diag γ * x.1.2 * k →
        f y = aₗ(γ) (f x)}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun x y γ k hk h₁ h₂ => by
    simp [hf.2 x y γ k hk h₁ h₂, hg.2 x y γ k hk h₁ h₂]⟩
  smul_mem' r f hf := ⟨hf.1.comp (r • ·), fun x y γ k hk h₁ h₂ => by
    simp [hf.2 x y γ k hk h₁ h₂]⟩

local notation "CS" => cmHarrisCompletedBettiLocalSections D C ρ p U l O
local instance : Module R CS := Module.compHom CS (algebraMap R S)
local instance : IsScalarTower R S CS := IsScalarTower.of_algebraMap_smul fun _ _ => rfl

/-- The projection to the completed coefficient component acts on an integral section
pointwise in the Betti frame. -/
def cmHarrisIntegralBettiToCompleted : IL →ₗ[R] CS where
  toFun t := ⟨fun x => harrisCoefficientEquiv K p W (t.val x) l,
    t.property.1.1.comp (fun v => harrisCoefficientEquiv K p W v l), by
      intro x y γ k hk h₁ h₂
      beta_reduce
      rw [t.property.1.2 x y γ k hk h₁ h₂, ρ.harrisCoefficientEquiv_diagonal]
      rfl⟩
  map_add' t t' := by
    apply Subtype.ext
    funext x
    exact congrFun (map_add (harrisCoefficientEquiv K p W) (t.val x) (t'.val x)) l
  map_smul' r t := by
    apply Subtype.ext
    funext x
    change harrisCoefficientEquiv K p W (r • t.val x) l =
      (algebraMap R S r) • harrisCoefficientEquiv K p W (t.val x) l
    rw [harrisCoefficientIntegers_smul, harrisCoefficientEquiv_smul,
      harrisCoefficientRingEquiv_integers]
    rfl

/-- Extension of scalars on the rational representation sends a rational section to
its pointwise tensor in the completed Betti frame. -/
def cmHarrisRationalBettiToCompleted : BS →ₗ[K] CS where
  toFun t := ⟨fun x => (1 : S) ⊗ₜ[K] t.val x, t.property.1.comp ((1 : S) ⊗ₜ[K] ·), by
    intro x y γ k hk h₁ h₂
    beta_reduce
    rw [t.property.2 x y γ k hk h₁ h₂, LinearEquiv.baseChange_tmul]⟩
  map_add' t t' := by
    apply Subtype.ext
    funext x
    exact TensorProduct.tmul_add _ _ _
  map_smul' r t := by
    apply Subtype.ext
    funext x
    exact TensorProduct.tmul_smul r (1 : S) (t.val x)

/-- The integral section map after extending scalars to the coefficient field. -/
abbrev cmHarrisIntegralBettiCompletedMap : S ⊗[R] IL →ₗ[S] CS :=
  (cmHarrisIntegralBettiToCompleted D C ρ p U l O).liftBaseChange S

/-- The rational section map after extending scalars to the coefficient field. -/
abbrev cmHarrisRationalBettiCompletedMap : S ⊗[K] BS →ₗ[S] CS :=
  (cmHarrisRationalBettiToCompleted D C ρ p U l O).liftBaseChange S

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- Completed section evaluation is injective on a preconnected open. -/
theorem cmHarrisCompletedBettiEvaluation_injective [PreconnectedSpace O] (x : Up) :
    Function.Injective fun s : CS => s.val x := by
  intro s t hx
  apply Subtype.ext
  funext y
  have he := cmHarrisComplexPreimage_predicate_eq D C U O (fun z => s.val z = t.val z)
    (s.property.1.comp₂ t.property.1 (· = ·)) (by
      intro x' y' γ k hk h₁ h₂
      rw [s.property.2 x' y' γ k hk h₁ h₂, t.property.2 x' y' γ k hk h₁ h₂]
      exact ((aₗ(γ)).injective.eq_iff).symm) x y
  exact Eq.mp he hx

private theorem bijective_from_evaluation {X Y Z : Type} {a : X → Y} {e : Y → Z}
    (he : Function.Injective e) (h : Function.Bijective (e ∘ a)) : Function.Bijective a :=
  ⟨fun _ _ hxy => h.1 (congrArg e hxy), fun y =>
    let ⟨x, hx⟩ := h.2 (e y)
    ⟨x, he hx⟩⟩

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- If integral evaluation at a lift is bijective, the integral section map becomes
bijective after extending scalars to the chosen completed coefficient field. -/
theorem cmHarrisIntegralBettiCompletedMap_bijective [PreconnectedSpace O] (x : Up)
    (hI : Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x)) :
    Function.Bijective (cmHarrisIntegralBettiCompletedMap D C ρ p U l O) := by
  let E := (LinearEquiv.ofBijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x) hI).baseChange
    R S IL (cmHarrisBettiLattice D ρ p U x.val.2)
  let J := cmHarrisBettiLatticeScalarExtension D ρ p U l x.val.2
  let ev : CS →ₗ[S] Vₗ := (LinearMap.proj x).comp (Submodule.subtype _)
  have he : ev.comp (cmHarrisIntegralBettiCompletedMap D C ρ p U l O) = (E.trans J).toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a t
    change a • harrisCoefficientEquiv K p W (t.val x) l = J (E (a ⊗ₜ[R] t))
    rw [LinearEquiv.baseChange_tmul, cmHarrisBettiLatticeScalarExtension_tmul]
    rfl
  apply bijective_from_evaluation (e := ev) (cmHarrisCompletedBettiEvaluation_injective D C ρ p U l O x)
  rw [← LinearMap.coe_comp, he]
  exact (E.trans J).bijective

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- If rational evaluation at a lift is bijective, the rational section map becomes
bijective after extending scalars to the chosen completed coefficient field. -/
theorem cmHarrisRationalBettiCompletedMap_bijective [PreconnectedSpace O] (x : Up)
    (hB : Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x)) :
    Function.Bijective (cmHarrisRationalBettiCompletedMap D C ρ p U l O) := by
  let E := (LinearEquiv.ofBijective (cmHarrisRationalBettiEvaluation D C ρ U O x) hB).baseChange
    K S BS W
  let ev : CS →ₗ[S] Vₗ := (LinearMap.proj x).comp (Submodule.subtype _)
  have he : ev.comp (cmHarrisRationalBettiCompletedMap D C ρ p U l O) = E.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a t
    change a • ((1 : S) ⊗ₜ[K] t.val x) = E (a ⊗ₜ[K] t)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, LinearEquiv.baseChange_tmul]
    rfl
  apply bijective_from_evaluation (e := ev) (cmHarrisCompletedBettiEvaluation_injective D C ρ p U l O x)
  rw [← LinearMap.coe_comp, he]
  exact E.bijective

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem integralCompleted_bijective [PreconnectedSpace O]
    (hI : ∀ x : Up, Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x)) :
    Function.Bijective (cmHarrisIntegralBettiCompletedMap D C ρ p U l O) := by
  cases isEmpty_or_nonempty Up with
  | inl h =>
    have : IsEmpty Up := h
    have : Subsingleton IL := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    have : Subsingleton CS := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  | inr h =>
    obtain ⟨x⟩ := h
    exact cmHarrisIntegralBettiCompletedMap_bijective D C ρ p U l O x (hI x)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem rationalCompleted_bijective [PreconnectedSpace O]
    (hB : ∀ x : Up, Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x)) :
    Function.Bijective (cmHarrisRationalBettiCompletedMap D C ρ p U l O) := by
  cases isEmpty_or_nonempty Up with
  | inl h =>
    have : IsEmpty Up := h
    have : Subsingleton BS := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    have : Subsingleton CS := ⟨fun x y => Subtype.ext (funext isEmptyElim)⟩
    exact ⟨Function.injective_of_subsingleton _, Function.surjective_to_subsingleton _⟩
  | inr h =>
    obtain ⟨x⟩ := h
    exact cmHarrisRationalBettiCompletedMap_bijective D C ρ p U l O x (hB x)

/-- The two scalar extensions identify by their pointwise maps into the completed
Betti sections, using evaluation over a preconnected open. -/
def cmHarrisBettiLocalScalarIso [PreconnectedSpace O]
    (hI : ∀ x : Up, Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x))
    (hB : ∀ x : Up, Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x)) :
    S ⊗[R] IL ≃ₗ[S] S ⊗[K] BS :=
  (LinearEquiv.ofBijective _ (integralCompleted_bijective D C ρ p U l O hI)).trans
    (LinearEquiv.ofBijective _ (rationalCompleted_bijective D C ρ p U l O hB)).symm

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
@[simp] theorem cmHarrisBettiLocalScalarIso_completed [PreconnectedSpace O]
    (hI : ∀ x : Up, Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x))
    (hB : ∀ x : Up, Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x))
    (s : S ⊗[R] IL) :
    cmHarrisRationalBettiCompletedMap D C ρ p U l O
      (cmHarrisBettiLocalScalarIso D C ρ p U l O hI hB s) =
        cmHarrisIntegralBettiCompletedMap D C ρ p U l O s :=
  (LinearEquiv.ofBijective _ (rationalCompleted_bijective D C ρ p U l O hB)).apply_symm_apply _

/-- Restriction of completed Betti sections is pointwise restriction of the same functions. -/
def cmHarrisCompletedBettiLocalSectionsRestrict {O' : Opens Sh} (b : O' ≤ O) :
    CS →ₗ[S] cmHarrisCompletedBettiLocalSections D C ρ p U l O' where
  toFun t := ⟨fun x => t.val (Set.inclusion (Set.preimage_mono b) x),
    t.property.1.comp_continuous (continuous_inclusion _),
    fun _ _ γ k hk h₁ h₂ => t.property.2 _ _ γ k hk h₁ h₂⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem integralCompleted_restrict {O' : Opens Sh} (b : O' ≤ O) (s : S ⊗[R] IL) :
    cmHarrisCompletedBettiLocalSectionsRestrict D C ρ p U l O b
      (cmHarrisIntegralBettiCompletedMap D C ρ p U l O s) =
      cmHarrisIntegralBettiCompletedMap D C ρ p U l O'
        ((cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U (O : Set Sh) b).baseChange S s) := by
  induction s using TensorProduct.inductionOn with
  | tmul a t => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
private theorem rationalCompleted_restrict {O' : Opens Sh} (b : O' ≤ O) (s : S ⊗[K] BS) :
    cmHarrisCompletedBettiLocalSectionsRestrict D C ρ p U l O b
      (cmHarrisRationalBettiCompletedMap D C ρ p U l O s) =
      cmHarrisRationalBettiCompletedMap D C ρ p U l O'
        ((cmHarrisLocalSectionsRestrict D C ρ U b).baseChange S s) := by
  induction s using TensorProduct.inductionOn with
  | tmul a t => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
/-- The comparison after scalar extension commutes with restriction. On both sides
the maps into completed Betti functions restrict the same pointwise values. -/
theorem cmHarrisBettiLocalScalarIso_restrict [PreconnectedSpace O]
    (hI : ∀ x : Up, Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O x))
    (hB : ∀ x : Up, Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O x))
    {O' : Opens Sh} [PreconnectedSpace O'] (b : O' ≤ O)
    (hI' : ∀ x : q ⁻¹' (O' : Set Sh), Function.Bijective (cmHarrisIntegralBettiEvaluation D C ρ p U O' x))
    (hB' : ∀ x : q ⁻¹' (O' : Set Sh), Function.Bijective (cmHarrisRationalBettiEvaluation D C ρ U O' x))
    (s : S ⊗[R] IL) :
    cmHarrisBettiLocalScalarIso D C ρ p U l O' hI' hB'
        ((cmHarrisIntegralBettiLocalSectionsRestrict D C ρ p U (O : Set Sh) b).baseChange S s) =
      (cmHarrisLocalSectionsRestrict D C ρ U b).baseChange S
        (cmHarrisBettiLocalScalarIso D C ρ p U l O hI hB s) := by
  apply (rationalCompleted_bijective D C ρ p U l O' hB').injective
  rw [cmHarrisBettiLocalScalarIso_completed, ← rationalCompleted_restrict,
    cmHarrisBettiLocalScalarIso_completed, integralCompleted_restrict]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
