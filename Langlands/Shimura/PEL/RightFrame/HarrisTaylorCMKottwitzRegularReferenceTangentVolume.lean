import Langlands.Shimura.PEL.HarrisKottwitzFiniteCentralizerHaarFactors
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.Unitary.KottwitzRegularOrbitalHaar

/-! # Cayley normalization of a supplied reference Haar measure at \(p\) -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzGlobal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance] localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]

section Local

variable {σ : SecondKindInvolution E K A}
  {c : UnramifiedChart σ (rationalPrimePlace p) n}

local notation "F" => BaseField p
local notation "G" => LocalPoints σ (rationalPrimePlace p)
local notation "S" x:max => twistedCentralizer (MonoidHom.id G) x

private local instance (x : G) : BorelSpace (S x) := Subtype.borelSpace _

/-- Every supplied Haar measure at an ordinary regular point determines a
reference tangent volume with the same centralizer measure. -/
abbrev ReferenceCentralizerHaarWithMeasureStatement (γ : G) (μ : Measure (S γ)) : Prop :=
  have := ‹Module.Finite ℚ A›;
  have := ‹IsScalarTower E K A›;
  μ.IsHaarMeasure →
  (∀ w, (chartEquiv c.charts (γ.1.1 : F ⊗[ℚ] A) w).charpoly.Separable) →
  ∃ R : ReferenceCentralizerHaar γ, R.measure = μ

theorem referenceCentralizerHaarWithMeasure (γ : G) (μ : Measure (S γ)) :
    ReferenceCentralizerHaarWithMeasureStatement (c := c) γ μ := by
  intro hμ hγ
  let : μ.IsHaarMeasure := hμ
  have hcomm := centralizer_commute_of_separable hγ
  have hmem (z : S γ) : z.val.1.1.val ∈ Subalgebra.centralizer F {(γ.1.1 : F ⊗[ℚ] A)} := by
    apply (Subalgebra.mem_centralizer_iff _).mpr
    intro a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact (congrArg (fun y : G => y.1.1.val) ((mem_twistedCentralizer_id_iff γ _).mp z.2)).symm
  have hS (s t : S γ) : s * t = t * s := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Units.ext (hcomm _ (hmem s) _ (hmem t)).eq
    · exact mul_comm _ _
  let V := CentralizerTangentVolume.ofScale γ 1 one_pos
  obtain ⟨scale, hscale, hboxes⟩ := exists_measure_cayleyBox_base γ hcomm V.basis_spec μ
  exact ⟨⟨{ V with scale := scale, scale_pos := hscale }, μ, hμ,
    isMulRightInvariant_of_forall_mul_comm μ hS, hboxes⟩, rfl⟩

end Local

section Rational

variable {D : CentralSimpleUnitaryData E K A n}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {a : RegularRationalStableClass D}

/-- The \(p\)-factor of a regular rational reference's finite Haar measure,
viewed on the ordinary centralizer, determines the reference tangent volume. -/
abbrev RegularReferenceTangentVolumeStatement (M : RegularStableCentralizerMeasures D a p) : Prop :=
  have := ‹IsScalarTower E K A›;
  IsRegularRational D M.reference →
  ∃ R : ReferenceCentralizerHaar (D.rationalInvolution.diagonalPoints (BaseField p) M.reference),
    R.measure =
      M.finite.atP.map (D.rationalInvolution.similitudeCentralizerPointsContinuousEquiv
        M.reference (BaseField p))

theorem regularReferenceTangentVolume (C : GeometricChart c θ)
    (M : RegularStableCentralizerMeasures D a p) : RegularReferenceTangentVolumeStatement M := by
  intro hγ
  let e := D.rationalInvolution.similitudeCentralizerPointsContinuousEquiv M.reference (BaseField p)
  let : BorelSpace (twistedCentralizer (MonoidHom.id _)
    (D.rationalInvolution.diagonalPoints (BaseField p) M.reference)) := Subtype.borelSpace _
  let : M.finite.atP.IsHaarMeasure := M.finite.haarFactors.1
  exact referenceCentralizerHaarWithMeasure (c := c) _ (M.finite.atP.map e)
    (e.isHaarMeasure_map M.finite.atP)
    (separable_chart_of_isRegularSemisimple C ((rationalRegularityInCharts D M.reference hγ).2 p C))

end Rational

end Langlands.Shimura.KottwitzLocal
