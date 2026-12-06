import Langlands.Shimura.Unitary.HarrisNormalizedRelativeCohomology
import Langlands.Shimura.LevelHeckeRelativeCohomology

/-! # Double-coset operators and the normalized relative comparison -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory CategoryTheory.Limits KottwitzReal
  Langlands.Archimedean HarishChandraPair Langlands.Analysis Langlands.Cohomology groupCohomology
  Langlands.Shimura.LevelHecke
open scoped Classical TensorProduct ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) I d
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "L" => HarrisUnitaryLieAlgebra (r + 1) I
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "B" => harrisNegativeBallSet r
local notation "hB" => isOpen_harrisNegativeBallSet r
local notation "Inv" => Rep.invariantsFunctor ℂ Gℚ
local notation "z" => D.positiveRealScalarStabilizer C
local notation "inc" => D.actualUnitaryPairInclusion C

private local instance : Fintype I := Fintype.ofFinite I

variable {W : Type} [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]

variable (χ : positiveRealScalars →* ℂˣ)
  (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)
  (τ : Representation ℂ (D.rationalInvolution.Points ℝ) W)
  (ξ : HarrisUnitaryLieAlgebra (r + 1) (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ W)
  (e : W ≃ₗ[ℂ] V) (hξ : IsHarrisUnitaryDifferential (D.normalizedUnitaryCoefficientRep C τ) ξ)
  (hτ : ∀ (a : positiveRealScalars) (w : W),
    τ (scalarPoint D.rationalInvolution a.val) w = (χ a : ℂ)⁻¹ • w)
  (hD : D.IsDivision)

local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "σA" => D.automorphicCharacterFiniteAction C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ) (σA) U.subgroup
local notation "ρQ" => D.harrisLevelUnitaryKAction C U χ
local notation "πQ" => D.harrisLevelUnitaryLieAction C U χ
local notation "ρu" => D.normalizedUnitaryCoefficientRep C τ
local notation "ρw" => (ρu).comp (Kc).subtype
local notation "ρT" => (ρQ).tprod ρw
local notation "πT" => lieTensorRepresentation (πQ) ξ
local notation "τn" => D.normalizedRationalCoefficientRep τ e
local notation "R" => D.normalizedSmoothResolution C hD U τn
local notation "Raw(" q ")" => L [⋀^Fin q]→ₗ[ℂ] (Forms ⊗[ℂ] W)
local notation "Hk(" g ")" => (doubleCoset U g : LevelHeckeAlgebra ℂ U.subgroup)

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _
private local instance : AddCommGroup Forms := Submodule.addCommGroup _
private local instance (Δ : Subgroup Gᵘ) :
    AddCommGroup (harrisUnitarySmoothQuotient (r + 1) I d Δ) :=
  Submodule.addCommGroup _
private local instance {X : Type} [AddCommGroup X] [Module ℂ X]
    (ρX : Representation ℂ Kc X) (πX : L →ₗ⁅ℂ⁆ Module.End ℂ X) (q : ℕ) :
    AddCommGroup ((Q).cocycles ρX πX q) :=
  Submodule.addCommGroup _

section CocycleMap

variable {K' L' X Y : Type} [Group K'] [LieRing L'] [LieAlgebra ℂ L']
  [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  {ρX : Representation ℂ K' X} {πX : L' →ₗ⁅ℂ⁆ Module.End ℂ X}
  {ρY : Representation ℂ K' Y} {πY : L' →ₗ⁅ℂ⁆ Module.End ℂ Y}

/-- On a cocycle representative, the map on relative cohomology is represented by the
composite cocycle. -/
private theorem cohomologyMap_mk_exists (P : HarishChandraPair K' L')
    (f : coefficientIntertwiners ρX πX ρY πY) (q : ℕ) (a : P.cocycles ρX πX q) :
    ∃ b : P.cocycles ρY πY q,
      P.cohomologyMap f q (Submodule.Quotient.mk a) = Submodule.Quotient.mk b ∧
        b.val = f.1.compAlternatingMap a.val :=
  ⟨_, Submodule.mapQ_apply _ _ _ _, rfl⟩

end CocycleMap

omit [IsScalarTower ℚ F A] in
/-- The double-coset operator on a fixed-level form, evaluated at an adelic point, is the sum
of the values at the right translates by coset representatives. -/
theorem harrisLevelForm_doubleCoset_apply (g : Gf) (f : Forms) (x : D.AdelicPoints) :
    (Hk(g) • f).val.val.val x =
      ∑ c : HeckeCosets U U g, f.val.val.val (x.1, x.2 * ((c.out : Gf) * g)) := by
  rw [doubleCoset_smul]
  have h := congrArg (fun F : Aχ => F.val.val x) (heckeOperator_apply_out σA U U g f)

  rw [h, Submodule.coe_sum, Submodule.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (D.finiteTranslation ((c.out : Gf) * g) (D.automorphicToSmooth C f.1.1)).1 x = _
  simp only [CentralSimpleUnitaryData.finiteTranslation_apply_coe]
  rfl

omit [IsScalarTower ℚ F A] [Module.Finite ℂ W] in
/-- Evaluation of the double-coset operator on the automorphic tensor factor. -/
theorem normalizedAutomorphicEval_doubleCoset (g : Gf) (x : D.AdelicPoints) (t : Forms ⊗[ℂ] W) :
    D.normalizedAutomorphicEval C χ U τ x ((Algebra.lsmul ℂ ℂ Forms Hk(g)).rTensor W t) =
      ∑ c : HeckeCosets U U g,
        D.normalizedAutomorphicEval C χ U τ (x.1, x.2 * ((c.out : Gf) * g)) t := by
  induction t using TensorProduct.inductionOn with
  | tmul f w =>
    rw [LinearMap.rTensor_tmul, normalizedAutomorphicEval_tmul, Algebra.lsmul_coe,
      D.harrisLevelForm_doubleCoset_apply C χ U g f x, Finset.sum_smul]
    rfl
  | add t t' ht ht' =>
    simp only [map_add, ht, ht', Finset.sum_add_distrib]

/-- The double-coset operator on fixed-level forms intertwines the unitary pair actions. -/
def normalizedFormsHecke (g : Gf) : coefficientIntertwiners ρQ πQ ρQ πQ :=
  ⟨Algebra.lsmul ℂ ℂ Forms Hk(g), by
    obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp
      (hecke_mem_coefficientIntertwiners U.subgroup
        (D.automorphicCharacterKAction C z χ (D.positiveRealScalarStabilizer_commute C))
        (D.automorphicCharacterLieAction C z χ (D.positiveRealScalarStabilizer_ad C))
        (automorphicCharacterFiniteAction_commute_k D C z χ
          (D.positiveRealScalarStabilizer_commute C))
        (automorphicCharacterFiniteAction_commute_lie D C z χ (D.positiveRealScalarStabilizer_ad C))
        Hk(g))
    exact mem_coefficientIntertwiners.mpr
      ⟨fun k => hK ((inc).groupHom k), fun x => hL ((inc).lieHom x)⟩⟩

/-- The double-coset operator on the automorphic factor, tensored with the identity of the
coefficients. -/
abbrev normalizedTensorHecke (g : Gf) : coefficientIntertwiners ρT πT ρT πT :=
  tensorRightCoefficientIntertwiners ρw ξ (D.normalizedFormsHecke C χ U g)

omit [IsScalarTower ℚ F A] [FiniteDimensional ℂ V] in
/-- The ball form of the double-coset image of an alternating map is the sum of the ball forms
at the translated finite points. -/
theorem normalizedCochainBallForm_hecke (s : D.NormalizedRealSign) (g₀ g : Gf) {q : ℕ}
    (a : Raw(q)) :
    D.normalizedCochainBallForm C χ U τ ξ e hξ s g₀
        ((D.normalizedTensorHecke C χ U τ ξ g).1.compAlternatingMap a) =
      ∑ c : HeckeCosets U U g,
        D.normalizedCochainBallForm C χ U τ ξ e hξ s (g₀ * ((c.out : Gf) * g)) a := by
  funext x
  rw [Finset.sum_apply]
  by_cases hx : x ∈ B
  · apply ContinuousAlternatingMap.ext
    intro w
    rw [ContinuousAlternatingMap.sum_apply,
      D.normalizedCochainBallForm_apply C χ U τ ξ e hξ _ _ _ hx]
    simp only [D.normalizedCochainBallForm_apply C χ U τ ξ e hξ _ _ _ hx]
    rw [LinearMap.compAlternatingMap_apply, ← map_sum]
    congr 1
    exact D.normalizedAutomorphicEval_doubleCoset C χ U τ g _ _
  · simp only [normalizedCochainBallForm, harrisCochainForm_of_not_mem _ _ _ hx,
      Finset.sum_const_zero]

private theorem cosetPoint_eq_out {J : Type} [Group J] [TopologicalSpace J] [IsTopologicalGroup J]
    (U : CompactOpenLevel J) (g : J) (c : HeckeCosets U U g) :
    cosetPoint U U g c = (((c.out : J) * g : J) : J ⧸ U.subgroup) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

omit [Module.Finite ℂ W] in
/-- The closed-form double-coset operator is the finite double-coset sum of the sections. -/
theorem normalizedInvariantClosedFormsHecke_val (q : ℕ) (g : Gf)
    (α : (Inv).obj ((R).cycles q)) :
    (((D.normalizedInvariantClosedFormsHecke C hD U τn q g).hom α).val :
        D.NormalizedLevelSet U → closedForms V hB q) =
      D.normalizedLevelHecke (K := ℂ) U g (α.val : D.NormalizedLevelSet U → closedForms V hB q) :=
  rfl

/-- The closed section of the double-coset image of a cocycle is the double-coset sum of the
closed section of the cocycle. -/
theorem normalizedCocycleForms_hecke (q : ℕ) (g : Gf) (a b : (Q).cocycles ρT πT q)
    (hbv : b.val = (D.normalizedTensorHecke C χ U τ ξ g).1.compAlternatingMap a.val) :
    D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q b =
      (D.normalizedInvariantClosedFormsHecke C hD U τn q g).hom
        (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a) := by
  apply Subtype.ext
  refine Eq.trans ?_ (D.normalizedInvariantClosedFormsHecke_val C U τ e hD q g
    (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a)).symm
  funext p
  apply Subtype.ext
  obtain ⟨s, y⟩ := p
  induction y using QuotientGroup.induction_on with
  | H g₀ =>
    rw [D.normalizedCocycleForms_apply C χ U τ ξ e hξ hτ hD q b (s, (g₀ : Gf ⧸ U.subgroup)),
      D.normalizedCochainBallSections_apply_mk C χ U τ ξ e hξ s g₀ b.val, hbv,
      D.normalizedCochainBallForm_hecke C χ U τ ξ e hξ s g₀ g a.val,
      D.normalizedLevelHecke_apply_mk U g, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : ((g₀ : Gf) • cosetPoint U U g c : Gf ⧸ U.subgroup) =
        ((g₀ * ((c.out : Gf) * g) : Gf) : Gf ⧸ U.subgroup) := by
      rw [cosetPoint_eq_out U g c]
      rfl
    rw [hc]
    exact ((D.normalizedCocycleForms_apply C χ U τ ξ e hξ hτ hD q a _).trans
      (D.normalizedCochainBallSections_apply_mk C χ U τ ξ e hξ s _ a.val)).symm

omit [IsScalarTower ℚ F A] [Module.Finite ℂ W] in
private theorem normalizedTensorHecke_cohomologyMap_mk (q : ℕ) (g : Gf)
    (a : (Q).cocycles ρT πT q) :
    ∃ b : (Q).cocycles ρT πT q,
      (Q).cohomologyMap (D.normalizedTensorHecke C χ U τ ξ g) q (Submodule.Quotient.mk a) =
        Submodule.Quotient.mk b ∧
      b.val = (D.normalizedTensorHecke C χ U τ ξ g).1.compAlternatingMap a.val :=
  cohomologyMap_mk_exists (Q) _ q a

private theorem normalizedInvariantFormsToCohomology_hecke_apply (q : ℕ) (g : Gf)
    (a : (Q).cocycles ρT πT q) :
    D.normalizedLevelCohomologyHecke U (Rep.of τn) q g
      ((D.normalizedInvariantFormsToCohomology C hD U τn q).hom
        (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a)) =
      (D.normalizedInvariantFormsToCohomology C hD U τn q).hom
        ((D.normalizedInvariantClosedFormsHecke C hD U τn q g).hom
          (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a)) :=
  LinearMap.congr_fun (D.normalizedInvariantFormsToCohomology_hecke C hD U τn q g) _

private theorem normalizedRelativeToSectionCohomology_mk_hom (q : ℕ)
    (a : (Q).cocycles ρT πT q) :
    D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q (Submodule.Quotient.mk a) =
      (D.normalizedInvariantFormsToCohomology C hD U τn q).hom
        (D.normalizedCocycleForms C χ U τ ξ e hξ hτ hD q a) :=
  D.normalizedRelativeToSectionCohomology_mk C χ U τ ξ e hξ hτ hD q a

private theorem normalizedRelativeToSectionCohomology_hecke_of_cocycle (q : ℕ) (g : Gf)
    (a b : (Q).cocycles ρT πT q)
    (hb : (Q).cohomologyMap (D.normalizedTensorHecke C χ U τ ξ g) q (Submodule.Quotient.mk a) =
      Submodule.Quotient.mk b)
    (hbv : b.val = (D.normalizedTensorHecke C χ U τ ξ g).1.compAlternatingMap a.val) :
    D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q
        ((Q).cohomologyMap (D.normalizedTensorHecke C χ U τ ξ g) q (Submodule.Quotient.mk a)) =
      D.normalizedLevelCohomologyHecke U (Rep.of τn) q g
        (D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q
          (Submodule.Quotient.mk a)) := by
  rw [hb, D.normalizedRelativeToSectionCohomology_mk_hom C χ U τ ξ e hξ hτ hD q b,
    D.normalizedRelativeToSectionCohomology_mk_hom C χ U τ ξ e hξ hτ hD q a]
  exact (congrArg (D.normalizedInvariantFormsToCohomology C hD U τn q).hom
    (D.normalizedCocycleForms_hecke C χ U τ ξ e hξ hτ hD q g a b hbv)).trans
    (D.normalizedInvariantFormsToCohomology_hecke_apply C χ U τ ξ e hξ hτ hD q g a).symm

/-- On a cocycle representative, the relative comparison intertwines the double-coset
operators. -/
theorem normalizedRelativeToSectionCohomology_hecke_mk (q : ℕ) (g : Gf)
    (a : (Q).cocycles ρT πT q) :
    D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q
        ((Q).cohomologyMap (D.normalizedTensorHecke C χ U τ ξ g) q (Submodule.Quotient.mk a)) =
      D.normalizedLevelCohomologyHecke U (Rep.of τn) q g
        (D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q
          (Submodule.Quotient.mk a)) :=
  (D.normalizedTensorHecke_cohomologyMap_mk C χ U τ ξ q g a).elim fun b hb =>
    D.normalizedRelativeToSectionCohomology_hecke_of_cocycle C χ U τ ξ e hξ hτ hD q g a b
      hb.1 hb.2

/-- The comparison from unitary relative cohomology to normalized section cohomology
intertwines the double-coset operators. -/
theorem normalizedRelativeToSectionCohomology_hecke (q : ℕ) (g : Gf) :
    D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q ∘ₗ
        (Q).cohomologyMap (D.normalizedTensorHecke C χ U τ ξ g) q =
      D.normalizedLevelCohomologyHecke U (Rep.of τn) q g ∘ₗ
        D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD q := by
  apply LinearMap.ext
  intro c
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  exact D.normalizedRelativeToSectionCohomology_hecke_mk C χ U τ ξ e hξ hτ hD q g a

end Langlands.Shimura.CentralSimpleUnitaryData
