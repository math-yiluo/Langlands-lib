import Langlands.Stabilization.Spectral.CuspidalHeightSection
import Langlands.Stabilization.Spectral.HeightSectionAutomorphyProof
import Langlands.Stabilization.Spectral.TruncatedBoundaryProof
import Langlands.Global.AdelicConstantTermTransitivity
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicConstantTermSplitComponent
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicCuspidalExponentBoundednessProof
import Langlands.Global.AdelicEisensteinParabolicRangeTransport

/-! # Cuspidality and square integrability after fixing the height -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.RealTorusSpace
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

section
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : InductionData F G) (fam : StandardParabolicFamily F G)
  (J : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M J
local notation "P" => fam.P J
local notation "A" => AdelicGroupPoints F G
local notation "jA" => AdelicGroupPoints.map F M G (fam.l J ≫ fam.p J)

/-- The shift to a fixed height stays constant along a smaller radical.
The shift of the integrand can therefore be taken through the constant term. -/
theorem isCuspidalAlong_heightSection {K : Subgroup A} (hK : IsIwasawaCompact (fam.p J) K)
    {ψ : A → ℂ} (hψ : fam.IsRadicalInvariant J ψ) (hc : fam.IsCuspidalAlong J ψ)
    (b : RealCharacterDual F P) : fam.IsCuspidalAlong J (heightSection fam J hK ψ b) := by
  intro I hI
  funext g
  obtain ⟨E, hE⟩ := (fam.standardPositiveLog J).2
  let a := E.symm (Multiplicative.ofAdd (b - hK.height g))
  have ha : characterLog F P a.val + hK.height g = b := by
    rw [← hE, show E a = _ from E.apply_symm_apply _, toAdd_ofAdd, sub_add_cancel]
  let c := parameterPower F P (-halfModulusParameter F P) a.val
  calc
    _ = c * fam.constantTerm I (fam.unnormalizedAction J a ψ) g := by
      unfold StandardParabolicFamily.constantTerm subgroupConstantTerm
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun q => ?_
      exact heightSection_eq fam J hK ψ b ((Quotient.out q).val * g) a.property (by
        rw [fam.height_radical_mul hI.le hK (Quotient.out q).property]
        exact ha)
    _ = _ := by
      rw [fam.constantTerm_unnormalizedAction_of_radicalInvariant hI.le a hψ, hc I hI]
      exact mul_zero c

/-- Relative truncation fixes a cuspidal form, so its norm-one boundary
inherits the pointwise bound for a sufficiently positive parameter. -/
private theorem cusp_boundary_bound (hK : IsIwasawaCompact (fam.p J) D.K)
    (hI : IsIwasawaCompact (fam.p fam.bot) D.K) {u : A → ℂ}
    (hu : fam.IsAutomorphicOn D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) D.rho J u)
    (hc : fam.IsCuspidalAlong J u) :
    ∃ B : ℝ, ∀ (m : normOneSubgroup F M) (k : D.K), ‖u (jA m.val * k.val)‖ ≤ B := by
  obtain ⟨R, -⟩ := relativeRootReflectionExistence F G fam.connectedReductive fam.T fam.i
    fam.maximalSplit
  have hρ := bijective_restrictToTorus_minimal F G fam.T fam.i fam.ν fam.connectedReductive
    fam.maximalSplit fam.generic
  have hmin : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) D.K :=
    hI.of_range_eq ((fam.isCompatible fam.bot).parabolic_eq.trans
      (Standard.isRepresentedBy_parabolicHom fam.i fam.ν ∅).2.symm)
  obtain ⟨c, h⟩ := truncatedBoundary fam J R D.hmax hmin hK hρ D.rho D.hsmooth D.hrho
  have hf : J.val.Finite := (ArthurRelative.finite_relativeRoots fam.connectedReductive
    fam.maximalSplit).subset (J.property.trans (simpleRelativeRoots_subset_relativeRoots _ _))
  let T : V fam.T := (|c| + 1) ⊗ₜ[ℤ] fam.ν
  have hT (β) (hβ : β ∈ J.val) : c < eval fam.T β T := by
    have hb := (simpleRelativeRoots_subset_positive fam.i fam.ν (J.property hβ)).2
    dsimp only [T]
    rw [eval_tmul]
    refine lt_of_lt_of_le ((le_abs_self c).trans_lt (lt_add_one _)) ?_
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (Int.add_one_le_of_lt hb))
  obtain ⟨-, ⟨B, hB⟩, -, he⟩ := h hf.toFinset hf.coe_toFinset T hT u hu
  rw [he hc] at hB
  exact ⟨B, fun m k => hB (m, k)⟩

/-- The boundary bound gives an integrable square on the product of the
compact and the finite-volume norm-one quotient. -/
private theorem inducingForm_of_boundary_bound (hK : IsIwasawaCompact (fam.p J) D.K)
    {u : A → ℂ}
    (hu : fam.IsAutomorphicOn D.hsmooth (D.K.comap (ofInfinite F G).toMonoidHom) D.rho J u)
    (heq : IsSplitComponentEquivariant (fam.p J) (fam.l J) u)
    {B : ℝ} (hB : ∀ (m : normOneSubgroup F M) (k : D.K), ‖u (jA m.val * k.val)‖ ≤ B) :
    u ∈ inducingForms (InducingParabolic.ofStandard D fam J hK) := by
  apply (fam.isSquareIntegrableInducedForm_iff_normOneLeviSquare J hK.isCompact D.rho D.hsmooth
    D.hcalc hu heq).mpr
  let Γ := rationalNormOneSubgroup F M
  let r (k : D.K) (m : normOneSubgroup F M) := ‖u (jA m.val * k.val)‖ ^ 2
  have hr : Continuous (fun z : D.K × normOneSubgroup F M => r z.1 z.2) :=
    (hu.2.1.1.comp (((jA).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst))).norm.pow 2
  have hinv (k : D.K) : ∀ a ∈ Γ, ∀ m, r k (a * m) = r k m := by
    intro a ha m
    obtain ⟨x, hx⟩ := ha
    have har : a.val ∈ rationalSubgroup F M := ⟨x, congrArg Subtype.val hx⟩
    dsimp only [r]
    rw [Subgroup.coe_mul, map_comp_apply_of_hom, map_comp_apply_of_hom,
      InducedInnerProductIntegrable.form_rational_mul hu.1 har]
  have hcont : Continuous (fam.normOneLeviSquare J u : D.K × NormOneRationalQuotient F M → ℝ) := by
    have h := LeftCosetSpace.continuous_out_of_invariant Γ r hr hinv
    simp only [r, map_comp_apply_of_hom] at h
    exact h
  let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure F M) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive F M
      (fam.isCompatible J).levi.isConnectedReductive
  refine Integrable.of_bound hcont.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun z => ?_)
  have h := hB (z.2.out : normOneSubgroup F M) z.1
  rw [map_comp_apply_of_hom] at h
  rw [StandardParabolicFamily.normOneLeviSquare, Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

end

/-- If all strictly lower constant terms vanish, every height section of
the given constant term is a cuspidal inducing form bounded on the norm-one boundary. -/
theorem cuspidalHeightSection : CuspidalHeightSectionStatement := by
  intro F _ _ G _ _ _ D fam J hK hI hM f φ hf hz b u
  let := fam.isClosedImmersion_p J
  let ψ := fam.constantTerm J φ
  let Kinf := D.K.comap (ofInfinite F G).toMonoidHom
  have ht := (fam.isAutomorphicOn_top_iff D.rho D.hsmooth D.hcalc Kinf φ).mpr hf
  have hψ : fam.IsAutomorphicOn D.hsmooth Kinf D.rho J ψ :=
    constantTermAutomorphy F G fam Kinf D.rho D.hsmooth D.hrho fam.top J (fam.le_top J) φ ht
  have hrad : fam.IsRadicalInvariant J ψ := fun n => hψ.1 _ (Subgroup.mem_sup_left n.2)
  have hc : fam.IsCuspidalAlong J ψ := by
    intro I hIJ
    exact (fam.constantTerm_constantTerm_of_le hIJ.le f).trans (hz I hIJ)
  have hcu := isCuspidalAlong_heightSection fam J hK hrad hc b
  have hu := heightSectionAutomorphy fam J hK hI D.hmax hM D.rho D.hsmooth D.hrho hψ b
  obtain ⟨B, hB⟩ := cusp_boundary_bound D fam J hK hI hu hcu
  exact ⟨hcu, inducingForm_of_boundary_bound D fam J hK hu
    (heightSection_equivariant fam J hK ψ b) hB, B, hB⟩

end Langlands.Stabilization.Spectral
