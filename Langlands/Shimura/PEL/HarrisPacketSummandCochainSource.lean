import Langlands.Representation.CompactFiniteSemisimplicity
import Langlands.Representation.SemisimpleIntertwining
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness
import Langlands.Shimura.PEL.HarrisKottwitzNormOneGK
import Langlands.Shimura.PEL.HarrisPacketSummandCochainWeights
import Langlands.Shimura.Unitary.HarrisArithmeticQuotient

/-! # The finite-dimensional compact source of the Harris cochains -/

noncomputable section

open Algebra NumberField MeasureTheory Module
open scoped BigOperators Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Representation.CompactFinite

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Continuity of the algebraic matrix coefficients suffices for complete
reducibility of a finite-dimensional representation of a compact group. -/
theorem isSemisimple_of_continuous_coefficients (ρ : _root_.Representation ℂ K V)
    (hρ : ∀ (v : V) (l : Module.Dual ℂ V), Continuous fun k => l (ρ k v)) :
    ρ.IsSemisimpleRepresentation := by
  let b := Module.finBasis ℂ V
  let e := b.equivFun
  let ρ' : _root_.Representation ℂ K (Fin (finrank ℂ V) → ℂ) :=
    (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  have hr (k : K) (x : Fin (finrank ℂ V) → ℂ) (i : Fin (finrank ℂ V)) :
      ρ' k x i = ∑ j, x j * b.coord i (ρ k (b j)) := by
    change b.coord i (ρ k (e.symm x)) = _
    have hb : e.symm x = ∑ j, x j • b j := by
      conv_lhs => rw [← b.sum_repr (e.symm x)]
      congr 1
      funext j
      change e (e.symm x) j • b j = x j • b j
      rw [e.apply_symm_apply]
    rw [hb, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul]
  have hρ' : Continuous fun p : K × (Fin (finrank ℂ V) → ℂ) => ρ' p.1 p.2 := by
    apply continuous_pi
    intro i
    simp_rw [hr]
    exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_snd).mul ((hρ (b j) (b.coord i)).comp continuous_fst)
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let U : TopologicalSpace.PositiveCompacts K := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩
  let μ : Measure K := Measure.haarMeasure U
  have : IsProbabilityMeasure μ := ⟨Measure.haarMeasure_self⟩
  apply isSemisimpleRepresentation_of_surjective (isSemisimple ρ' hρ' μ) e.symm.toLinearMap
    _ e.symm.surjective
  intro k x
  change e.symm (e (ρ k (e.symm x))) = ρ k (e.symm x)
  exact e.symm_apply_apply _

end Langlands.Representation.CompactFinite

namespace Langlands.Shimura.KottwitzReal

open Langlands.Archimedean
open private continuous_exteriorAction_coefficients continuous_dual_coefficients
  continuous_tprod_coefficients from Langlands.Representation.Archimedean.RelativeCohomologyFiniteness
open private continuous_coefficientKRepresentation_coefficient
  from Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

local notation "Places" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "Q" => harrisUnitaryStabilizerPair n Places d₀
local notation "Kc" => harrisUnitaryCompact n Places d₀
local notation "𝔲" => HarrisUnitaryLieAlgebra n Places
local notation "T" => HarrisUnitaryLieAlgebra n Places ⧸ LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "ι" => harrisPacketUnitaryPairInclusion D C
local notation "Coefficient" => (D.rationalInvolution.baseChange L).AlgebraicRepresentation W
local notation "ξ" => ℂ ⊗[L] W
local notation "Vd" => Module.Dual ℂ ξ
local notation "M" => Places → Matrix (Fin n) (Fin n) ℂ

local instance harrisPacketSummandCochainSourcePlacesFintype : Fintype Places := Fintype.ofFinite Places

/-- The actual compact module mapping to the square-integrable summand in
the intertwiner description of the cochains. -/
def harrisPacketSummandCochainSource (coeff : Coefficient) (q : ℕ) :
    Representation ℂ Kc ((⋀[ℂ]^q T) ⊗[ℂ] Vd) :=
  ((Q).tangentExteriorAction q).tprod
    (Representation.dual ((D.coefficientKRepresentation C coeff).comp (ι).groupHom))

theorem harrisPacketSummandCochainSource_comp_diagonalCircle (coeff : Coefficient)
    (q : ℕ) (c : Places → Fin n → ℤ) :
    (harrisPacketSummandCochainSource D C coeff q).comp (harrisUnitaryCompactDiagonalCircle d₀ c) =
      harrisPacketSummandCochainSourceCircle D C coeff c q :=
  rfl

omit [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem continuous_harrisUnitary_tangent_coefficients (x : T) (l : Module.Dual ℂ T) :
    Continuous fun k : Kc => l ((Q).tangentAction k x) := by
  let B := LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
  obtain ⟨y, rfl⟩ := B.mkQ_surjective x
  let f : M →ₗ[ℂ] ℂ := l.comp B.mkQ
  have hf : Continuous f := f.continuous_of_finiteDimensional
  let g (k : Kc) : Mˣ := k.val.val
  have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
  have h : Continuous fun k : Kc => ((g k : M) * y.matrices) * ((g k)⁻¹ : Mˣ).val :=
    ((Units.continuous_val.comp hg).mul continuous_const).mul (Units.continuous_coe_inv.comp hg)
  have he (k : Kc) : l ((Q).tangentAction k (B.mkQ y)) =
      f (((g k : M) * y.matrices) * ((g k)⁻¹ : Mˣ).val) :=
    congrArg l ((Q).tangentAction_apply_mkQ k y)
  simp_rw [he]
  exact hf.comp h

/-- The compact source is semisimple in every cochain degree. -/
theorem isSemisimple_harrisPacketSummandCochainSource [FiniteDimensional L W]
    (coeff : Coefficient) (q : ℕ) :
    Representation.IsSemisimpleRepresentation (k := ℂ) (G := Kc) (V := (⋀[ℂ]^q T) ⊗[ℂ] Vd)
      (harrisPacketSummandCochainSource D C coeff q) := by
  let : CompactSpace Kc := compactSpace_harrisUnitaryCompact n Places d₀
  let : FiniteDimensional ℂ 𝔲 := inferInstanceAs (FiniteDimensional ℂ M)
  let κ : Representation ℂ Kc ξ := (D.coefficientKRepresentation C coeff).comp (ι).groupHom
  have hκ (x : ξ) (l : Module.Dual ℂ ξ) : Continuous fun k : Kc => l (κ k x) :=
    (continuous_coefficientKRepresentation_coefficient D C coeff x l).comp
      (continuous_actualUnitaryPairInclusion D C)
  have hT (x : ⋀[ℂ]^q T) (l : Module.Dual ℂ (⋀[ℂ]^q T)) :
      Continuous fun k : Kc => l ((Q).tangentExteriorAction q k x) :=
    continuous_exteriorAction_coefficients (Q).tangentAction
      (continuous_harrisUnitary_tangent_coefficients D C) q x l
  apply Langlands.Representation.CompactFinite.isSemisimple_of_continuous_coefficients
  exact continuous_tprod_coefficients ((Q).tangentExteriorAction q) κ.dual hT
    (continuous_dual_coefficients κ hκ)

end Langlands.Shimura.KottwitzReal
