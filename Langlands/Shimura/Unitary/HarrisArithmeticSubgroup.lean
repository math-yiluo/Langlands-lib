import Langlands.Shimura.PEL.HarrisTaylorCMCompactMultiplier
import Langlands.Shimura.Unitary.PositiveArithmeticFinite
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! # Closed arithmetic subgroups in the real Harris group -/

noncomputable section

set_option autoImplicit false

open NumberField Module _root_.Algebra
open scoped Classical TensorProduct

namespace Langlands.Shimura.HarrisSignatureCharts

open Set Topology Global

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "Gℝ" => HarrisRealGroup n (E →+* ℝ) C.distinguished
local notation "ν" => AlgebraInvolution.multiplier
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- In the actual real group, the image of the rational stabilizer of `g K`. -/
def realArithmeticSubgroup (K : CompactOpenLevel Gf) (g : Gf) : Subgroup Gℝ :=
  ((σ).arithmeticSubgroup K.subgroup g).map C.rationalMap

omit [IsScalarTower E F A] in
/-- The multiplier of each element of the real arithmetic image has absolute value one. -/
theorem abs_multiplier_of_mem_realArithmeticSubgroup (K : CompactOpenLevel Gf) (g : Gf)
    {δ : Gℝ} (hδ : δ ∈ C.realArithmeticSubgroup D K g) : |(ν δ : ℝ)| = 1 := by
  obtain ⟨γ, hγ, rfl⟩ := hδ
  let χ : Gf →ₜ* FiniteIdeles ℚ :=
    ⟨AlgebraInvolution.Points.multiplier σ _, AlgebraInvolution.Points.continuous_multiplier σ _⟩
  have h := abs_rat_eq_one_of_compact_character χ K.subgroup K.isCompact
    (AlgebraInvolution.mem_arithmeticSubgroup_iff.mp hγ) ((σ).multiplier γ) (by
      change AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ)
        (g⁻¹ * (σ).finiteAdelicDiagonal γ * g) = _
      simp [AlgebraInvolution.finiteAdelicDiagonal])
  change |(((σ).multiplier γ : ℚ) : ℝ)| = 1
  exact_mod_cast h

variable [Module.Finite ℚ A]

set_option maxHeartbeats 600000 in
/-- The actual archimedean arithmetic image is closed and discrete. -/
theorem realArithmeticSubgroup_closed_discrete (K : CompactOpenLevel Gf) (g : Gf) :
    IsClosed (C.realArithmeticSubgroup D K g : Set Gℝ) ∧
      DiscreteTopology (C.realArithmeticSubgroup D K g) := by
  let H := K.subgroup.map (MulAut.conj g).toMonoidHom
  have hH : IsCompact (H : Set Gf) := by
    rw [show (H : Set Gf) = (fun x => g * x * g⁻¹) '' (K.subgroup : Set Gf) from
      Subgroup.coe_map _ _]
    exact K.isCompact.image ((continuous_id.const_mul g).mul_const g⁻¹)
  let b := Module.finBasis ℚ A
  let N := Fin (Module.finrank ℚ A)
  let : TopologicalSpace (FiniteAdeles ℚ ⊗[ℚ] A) :=
    moduleTopology (FiniteAdeles ℚ) (FiniteAdeles ℚ ⊗[ℚ] A)
  let ef := AlgebraInvolution.coordinateEquiv (FiniteAdeles ℚ) b
  let xf (u : Gf) : FiniteAdeles ℚ ⊗[ℚ] A := u.val.1
  have hxf : Continuous xf :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have hcoord (i : N) : Continuous (fun u => ef (xf u) i) :=
    (continuous_apply i).comp (ef.continuous.comp hxf)
  choose den hden hden' using fun i : N => exists_intCast_mul_eq_of_isCompact (hH.image (hcoord i))
  let e := (D.realMatrixEquiv C).symm.toLinearEquiv.trans
    (Algebra.TensorProduct.equivPiOfFiniteBasis ℝ b)
  let x (u : Gℝ) : M := u.val.1
  have hx : Continuous x := Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  let c (u : Gℝ) : (N → ℝ) × ℝ :=
    (fun i => (den i : ℝ) * e (x u) i, (ν u : ℝ))
  have hc : Continuous c :=
    (continuous_pi fun i => ((continuous_apply i).comp (he.comp hx)).const_mul _).prodMk
      (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val))
  have cinj : Function.Injective c := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      apply e.injective
      funext i
      exact mul_left_cancel₀ (Int.cast_ne_zero.mpr (hden i))
        (congrFun (congrArg Prod.fst huv) i)
    · exact Units.ext (congrArg Prod.snd huv)
  let j (p : (N → ℤ) × ℤ) : (N → ℝ) × ℝ := ((fun i => (p.1 i : ℝ)), (p.2 : ℝ))
  have hj : IsClosedEmbedding j :=
    (IsClosedEmbedding.piMap fun _ : N => Real.isClosedEmbedding_intCast).prodMap
      Real.isClosedEmbedding_intCast
  have hS : c '' (C.realArithmeticSubgroup D K g : Set Gℝ) ⊆ range j := by
    rintro _ ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    let a : A := γ.val.1
    have hγf (i : N) : algebraMap ℚ (FiniteAdeles ℚ) (b.repr a i) ∈ (fun u => ef (xf u) i) '' H := by
      refine ⟨(σ).finiteAdelicDiagonal γ, hγ, ?_⟩
      change Algebra.TensorProduct.equivPiOfFiniteBasis (FiniteAdeles ℚ) b
        ((1 : FiniteAdeles ℚ) ⊗ₜ[ℚ] a) i = _
      simp [Algebra.TensorProduct.equivPiOfFiniteBasis_apply, Algebra.algebraMap_eq_smul_one]
    have hγr (i : N) : e (x (C.rationalMap γ)) i = (b.repr a i : ℝ) := by
      change Algebra.TensorProduct.equivPiOfFiniteBasis ℝ b
        ((C.realMatrixEquiv D.totallyRealBasis).symm (C.evaluation a)) i = _
      rw [← C.realMatrixEquiv_one_tmul D.totallyRealBasis, AlgEquiv.symm_apply_apply]
      simp [Algebra.TensorProduct.equivPiOfFiniteBasis_apply]
    choose z hz using fun i => hden' i _ (hγf i)
    have hν := (abs_eq (zero_le_one' ℝ)).mp
      (C.abs_multiplier_of_mem_realArithmeticSubgroup D K g ⟨γ, hγ, rfl⟩)
    obtain ⟨s, hs⟩ : ∃ s : ℤ, (s : ℝ) = (ν (C.rationalMap γ) : ℝ) := by
      rcases hν with hs | hs
      · exact ⟨1, by simpa only [Int.cast_one] using hs.symm⟩
      · exact ⟨-1, by simpa only [Int.cast_neg, Int.cast_one] using hs.symm⟩
    refine ⟨(z, s), Prod.ext (funext fun i => ?_) hs⟩
    change (z i : ℝ) = (den i : ℝ) * e (x (C.rationalMap γ)) i
    rw [hγr i]
    exact_mod_cast hz i
  have hclosed : IsClosed (c '' (C.realArithmeticSubgroup D K g : Set Gℝ)) :=
    (hj.isClosed_iff_preimage_isClosed hS).mpr (isClosed_discrete _)
  refine ⟨?_, ?_⟩
  · simpa only [preimage_image_eq _ cinj] using hclosed.preimage hc
  · let : DiscreteTopology (range j) := hj.isEmbedding.toHomeomorph.discreteTopology
    let f (u : C.realArithmeticSubgroup D K g) : range j :=
      ⟨c u, hS ⟨u, u.property, rfl⟩⟩
    have hf : Continuous f := (hc.comp continuous_subtype_val).subtype_mk _
    exact DiscreteTopology.of_continuous_injective hf
      (fun u v huv => Subtype.ext (cinj (congrArg Subtype.val huv)))

end Langlands.Shimura.HarrisSignatureCharts
