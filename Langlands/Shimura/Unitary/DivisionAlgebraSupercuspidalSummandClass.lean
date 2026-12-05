import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalLocalData
import Langlands.Shimura.Unitary.HarrisClozelGlobalJLSummand

/-! # The member of a Hilbert sum carrying a summand of the supercuspidal division class

Let `T` be a closed irreducible subrepresentation of the canonical quotient `L²` of the unit
group of a central algebra `A` in the class `IsSupercuspidalDivisionSummand`, projecting
injectively onto a member `P i₀` of a Hilbert sum family of irreducible summands with
factorization data `D`. The module proves that `P i₀`, as a subrepresentation, is in the class
(`isSupercuspidalDivisionSummand_member`), that `T` and `P i₀` have the local components of `D`
as common finite constituents at every finite place (`exists_common_isFiniteConstituent`), and
that the component of `D` at the first division place is, through a chart, a Jacquet–Langlands
partner of a square-integrable supercuspidal representation
(`exists_supercuspidalPartner_member`). See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open Langlands.Automorphic Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.Shimura.FiniteUnitary Langlands.JacquetLanglands
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]
  [FiniteDimensional E A] {r : ℕ} {p₁ : Langlands.Global.FinitePlace E}
  {hD : IsConnectedReductive (divisionGroup (E := E) (A := A))}
  [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v))]
  {U : ∀ v : Langlands.Global.FinitePlace E,
    OpenSubgroup (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v))}
  {hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v)))}
  {μp : ∀ v : Langlands.Global.FinitePlace E,
    Measure (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v))}
  [∀ v, (μp v).IsHaarMeasure]
  {μinf : Measure (InfiniteAdelicGroupPoints E (divisionGroup (E := E) (A := A)))}
  {I : Type} (P : I → Submodule ℂ (Lp ℂ 2 (canonicalMeasure E (divisionGroup (E := E) (A := A)))))
  [∀ i, CompleteSpace (P i)]
  (hirr : ∀ i, Langlands.Analysis.IsIrreducibleSubrepresentation
    (canonicalL2RightAction E (divisionGroup (E := E) (A := A)) centralSplitTorusCharacter hD)
    (P i))
  (D : ∀ i, Langlands.TraceFormula.SummandFactorization hD U hU μp μinf (P i))

omit [∀ v : Langlands.Global.FinitePlace E,
    TotallyDisconnectedSpace (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr v))] in
include hirr in
/-- `P i₀` projects injectively onto itself. -/
theorem member_starProjection_injective (i₀ : I) :
    ∀ x ∈ (subrepresentationOfIrreducible (hirr i₀)).toSubmodule,
      (P i₀).starProjection x = 0 → x = 0 := fun x hx h0 => by
  have hx' : x ∈ P i₀ := hx
  rwa [Submodule.starProjection_eq_self_iff.mpr hx'] at h0

include hirr D in
/-- **Common finite constituents.** -/
theorem exists_common_isFiniteConstituent (i₀ : I)
    (T : Subrepresentation (canonicalL2RightAction E (divisionGroup (E := E) (A := A))
      centralSplitTorusCharacter hD))
    (hT : IsClosedIrreducible T)
    (hinj : ∀ x ∈ T.toSubmodule, (P i₀).starProjection x = 0 → x = 0)
    (p : Langlands.Global.FinitePlace E) :
    ∃ (Z : ModuleCat.{0} ℂ)
      (ζ : Representation ℂ (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr p)) Z),
      IsFiniteConstituent T.toRepresentation p Z ζ ∧
        IsFiniteConstituent (subrepresentationOfIrreducible (hirr i₀)).toRepresentation p Z ζ :=
  ⟨_, _, isFiniteConstituent_of_starProjection_ne_zero hD (P i₀) (hirr i₀) (D i₀) T hT.2.1
      hinj hT.1 p,
    isFiniteConstituent_of_starProjection_ne_zero hD (P i₀) (hirr i₀) (D i₀) _ (hirr i₀).1
      (member_starProjection_injective P hirr i₀) (hirr i₀).2.1 p⟩

include hirr D in
/-- **The member is in the class.** -/
theorem isSupercuspidalDivisionSummand_member (i₀ : I)
    (T : Subrepresentation (canonicalL2RightAction E (divisionGroup (E := E) (A := A))
      centralSplitTorusCharacter hD))
    (hinj : ∀ x ∈ T.toSubmodule, (P i₀).starProjection x = 0 → x = 0)
    (hTsc : IsSupercuspidalDivisionSummand A r p₁ T) :
    IsSupercuspidalDivisionSummand A r p₁ (subrepresentationOfIrreducible (hirr i₀)) := by
  obtain ⟨Xm, Ym, ρm, τm, hscm, hcm, hdlm⟩ := hTsc
  have hinv : ∀ i g x, x ∈ P i →
      canonicalL2RightAction E (divisionGroup (E := E) (A := A)) centralSplitTorusCharacter hD
        g x ∈ P i := fun i g x hx => (hirr i).2.2.1 g x hx
  obtain ⟨e⟩ := exists_equiv_of_isFiniteConstituent hD P hinv i₀ hinj (D i₀) hcm
  obtain ⟨-, -, f, hf⟩ := isFiniteConstituent_of_starProjection_ne_zero hD (P i₀) (hirr i₀)
    (D i₀) _ (hirr i₀).1 (member_starProjection_injective P hirr i₀) (hirr i₀).2.1 p₁
  exact ⟨Xm, Ym, ρm, τm, hscm, ⟨hcm.1, hcm.2.1, f.comp e.toIntertwiningMap,
    hf.comp e.toLinearEquiv.injective⟩, hdlm⟩

include hirr in
set_option maxHeartbeats 1600000 in
/-- **The supercuspidal partner at the first division place.** For a local model `Δ₁` of
`E_{p₁} ⊗ A` with chart `t₁`, the component at `p₁` of the member `P i₀` onto which `T`
projects injectively is, transported to `Δ₁ˣ`, equivalent to a Jacquet–Langlands partner of a
square-integrable supercuspidal representation. -/
theorem exists_supercuspidalPartner_member (i₀ : I)
    (T : Subrepresentation (canonicalL2RightAction E (divisionGroup (E := E) (A := A))
      centralSplitTorusCharacter hD))
    (hinj : ∀ x ∈ T.toSubmodule, (P i₀).starProjection x = 0 → x = 0)
    (hTsc : IsSupercuspidalDivisionSummand A r p₁ T)
    (Δ₁ : Type) [DivisionRing Δ₁] [Algebra (FiniteCompletion E p₁) Δ₁]
    [FiniteDimensional (FiniteCompletion E p₁) Δ₁] [Algebra.IsCentral (FiniteCompletion E p₁) Δ₁]
    [TopologicalSpace Δ₁] [IsModuleTopology (FiniteCompletion E p₁) Δ₁] [IsTopologicalRing Δ₁]
    (t₁ : FiniteCompletion E p₁ ⊗[E] A ≃ₐ[FiniteCompletion E p₁] Δ₁) :
    ∃ (X Y : ModuleCat.{0} ℂ) (ρ : Representation ℂ (GeneralLinear (r + 1)
        (FiniteCompletion E p₁)) X) (τ : Representation ℂ Δ₁ˣ Y),
      completionJacquetLanglandsPair p₁ (r + 1) Δ₁ X Y ρ τ ∧
      (letI : ValuativeRel (FiniteCompletion E p₁) :=
          (CompletionPadic.topologicalData p₁).valuativeRel;
        haveI : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
          (CompletionPadic.topologicalData p₁).localField;
        IsSquareIntegrable ρ) ∧
      GeneralLinear.IsSupercuspidal ρ ∧
      Nonempty (Representation.Equiv (((D i₀).ρ p₁).comp
        (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom)
        τ) := by
  let : ValuativeRel (FiniteCompletion E p₁) := (CompletionPadic.topologicalData p₁).valuativeRel
  have : IsNonarchimedeanLocalField (FiniteCompletion E p₁) :=
    (CompletionPadic.topologicalData p₁).localField
  have : CharZero (FiniteCompletion E p₁) := Algebra.charZero_of_charZero E _
  obtain ⟨Xm, Ym, ρm, τm, hscm, hcm, hdlm⟩ := hTsc
  have hinv : ∀ i g x, x ∈ P i →
      canonicalL2RightAction E (divisionGroup (E := E) (A := A)) centralSplitTorusCharacter hD
        g x ∈ P i := fun i g x hx => (hirr i).2.2.1 g x hx
  have hpair := isJacquetLanglandsPair_of_isDivisionLocalTransfer p₁ hdlm Δ₁ t₁
  have hsq : IsSquareIntegrable ρm :=
    hpair.isSquareIntegrable_of_norm_scalar (Nat.succ_pos r) fun a c y hy hay =>
      norm_eq_one_of_isFiniteConstituent hD hcm _ c y hy hay
  obtain ⟨e⟩ := exists_equiv_of_isFiniteConstituent hD P hinv i₀ hinj (D i₀) hcm
  exact ⟨Xm, ModuleCat.of ℂ Ym, ρm,
    τm.comp (Langlands.TraceFormula.finiteAlgebraLocalChartContinuousEquiv E A p₁ t₁).symm.toMonoidHom,
    hpair, hsq, hscm, ⟨Langlands.CuspidalSupport.equivComp e.symm _⟩⟩

end Langlands.Shimura.HarrisClozel
