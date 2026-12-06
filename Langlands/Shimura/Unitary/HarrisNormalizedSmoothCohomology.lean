import Langlands.Shimura.Unitary.HarrisNormalizedSmoothResolution

/-! # The comparison from invariant normalized forms to group cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory CategoryTheory.Limits KottwitzReal
  Langlands.Analysis Langlands.Cohomology groupCohomology
open scoped Classical ContDiff

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) (E →+* ℝ) C.distinguished
local notation "hB" => isOpen_harrisNegativeBallSet r
local notation "Inv" => Rep.invariantsFunctor ℂ Gℚ

attribute [local instance] normalizedBallMulAction

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

private def ballConstantFormsIso (τ : Representation ℂ Gℚ W) :
    Rep.of (τ.comp (MonoidHom.snd Gᵘ Gℚ)) ≅ (D.normalizedBallFormShortComplex C τ 0).X₁ := by
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) W := τ.comp (MonoidHom.snd Gᵘ Gℚ)
  let hMap (a : Gᵘ × Gℚ) := contDiffOn_harrisBallMap a.1
  let hVal (a : Gᵘ × Gℚ) (z : HarrisNegativeBall r) :
      harrisBallMap a.1 z.val = (a • z).val := harrisBallMap_val a.1 z
  exact constFormIso τ₀ hB hMap hVal
    (convex_harrisNegativeBallSet r) (harrisBallOrigin r).property

/-- In degree zero, the cycle representation on normalized sections consists of
pointwise constant forms with coefficients in `τ`. -/
def normalizedConstantFormsIso (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) :
    D.normalizedLevelSections U (Rep.of τ) ≅ (D.normalizedSmoothResolution C hD U τ).cycles 0 :=
  (D.normalizedTransportFunctor C U).mapIso (D.ballConstantFormsIso C τ)

/-- Successive connecting homomorphisms send invariant closed forms to group
cohomology with the original normalized section coefficients. -/
def normalizedInvariantFormsToCohomology (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) (q : ℕ) :
    (Inv).obj ((D.normalizedSmoothResolution C hD U τ).cycles q) ⟶
      groupCohomology (D.normalizedLevelSections U (Rep.of τ)) q :=
  (D.normalizedSmoothResolution C hD U τ).invariantsToGroupCohomology q 0 q (Nat.zero_add q) ≫
    ((groupCohomology.functor ℂ Gℚ q).mapIso (D.normalizedConstantFormsIso C hD U τ)).inv

/-- In degree zero the normalized invariant form comparison is injective. -/
theorem normalizedInvariantFormsToCohomology_zero_injective (hD : D.IsDivision)
    (U : CompactOpenLevel Gf) (τ : Representation ℂ Gℚ W) :
    Function.Injective (D.normalizedInvariantFormsToCohomology C hD U τ 0) := by
  apply (ModuleCat.mono_iff_injective _).mp
  change Mono ((H0Iso ((D.normalizedSmoothResolution C hD U τ).cycles 0)).inv ≫
    ((groupCohomology.functor ℂ Gℚ 0).mapIso (D.normalizedConstantFormsIso C hD U τ)).inv)
  infer_instance

/-- In positive degrees the kernel consists of exterior derivatives of
invariant smooth forms. -/
theorem ker_normalizedInvariantFormsToCohomology (hD : D.IsDivision)
    (U : CompactOpenLevel Gf) (τ : Representation ℂ Gℚ W) (q : ℕ) :
    LinearMap.ker (D.normalizedInvariantFormsToCohomology C hD U τ (q + 1)).hom =
      LinearMap.range ((Inv).map ((D.normalizedSmoothResolution C hD U τ).differential q)).hom := by
  let R := D.normalizedSmoothResolution C hD U τ
  let e := (groupCohomology.functor ℂ Gℚ (q + 1)).mapIso
    (D.normalizedConstantFormsIso C hD U τ)
  have hinj : Function.Injective e.inv := (ModuleCat.mono_iff_injective e.inv).mp inferInstance
  have hker := R.ker_invariantsToGroupCohomology q 0 q (Nat.zero_add q)
  ext x
  rw [← hker, LinearMap.mem_ker, LinearMap.mem_ker]
  change e.inv (R.invariantsToGroupCohomology (q + 1) 0 (q + 1) (Nat.zero_add _) x) = 0 ↔ _
  exact map_eq_zero_iff e.inv.hom hinj

/-- The finite double-coset operator on invariant closed forms. -/
def normalizedInvariantClosedFormsHecke (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) (q : ℕ) (g : Gf) :
    (Inv).obj ((D.normalizedSmoothResolution C hD U τ).cycles q) ⟶
      (Inv).obj ((D.normalizedSmoothResolution C hD U τ).cycles q) :=
  (Inv).map ((D.normalizedTransportFunctorHecke C U g).app
    (D.normalizedBallFormShortComplex C τ q).X₁)

/-- The invariant form comparison intertwines the finite double-coset sums. -/
theorem normalizedInvariantFormsToCohomology_hecke (hD : D.IsDivision)
    (U : CompactOpenLevel Gf) (τ : Representation ℂ Gℚ W) (q : ℕ) (g : Gf) :
    D.normalizedLevelCohomologyHecke U (Rep.of τ) q g ∘ₗ
        (D.normalizedInvariantFormsToCohomology C hD U τ q).hom =
      (D.normalizedInvariantFormsToCohomology C hD U τ q).hom ∘ₗ
        (D.normalizedInvariantClosedFormsHecke C hD U τ q g).hom := by
  let R := D.normalizedSmoothResolution C hD U τ
  let T := D.normalizedTransportFunctorHecke C U g
  let M (i : ℕ) : R.shortComplex i ⟶ R.shortComplex i :=
    (D.normalizedBallFormShortComplex C τ i).mapNatTrans T
  let H := groupCohomology.functor ℂ Gℚ q
  let e := D.normalizedConstantFormsIso C hD U τ
  let P := Rep.of (τ.comp (MonoidHom.snd Gᵘ Gℚ))
  let b := R.invariantsToGroupCohomology q 0 q (Nat.zero_add q)
  have h : b ≫ H.map (M 0).τ₁ = (Inv).map (M q).τ₁ ≫ b :=
    R.invariantsToGroupCohomology_natural M (fun _ => rfl) q 0 q (Nat.zero_add q)
  have he : H.map e.inv ≫ H.map (T.app P) = H.map (M 0).τ₁ ≫ H.map e.inv := by
    rw [← H.map_comp, ← H.map_comp]
    exact congrArg H.map (T.naturality (D.ballConstantFormsIso C τ).inv)
  have hh : (b ≫ H.map e.inv) ≫ H.map (T.app P) =
      (Inv).map (M q).τ₁ ≫ b ≫ H.map e.inv := by
    rw [Category.assoc, he, ← Category.assoc, h, Category.assoc]
  exact congrArg ModuleCat.Hom.hom hh

end Langlands.Shimura.CentralSimpleUnitaryData
