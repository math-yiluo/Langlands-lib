import Langlands.Endoscopy.Weighted.RaoRealization
import Langlands.Endoscopy.Weighted.RaoCovarianceProof
import Langlands.Endoscopy.Weighted.RaoOrbitProof
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof

/-! # Realizing the moving chart by a Levi orbit and a compact average

`raoRealization` proves `RaoRealizationStatement`, and
`RaoRealization.of_statements` derives it from `RaoCovarianceStatement` and
`RaoOrbitStatement`. The parameter is a closed
embedding by the slice of the closed embedding in the unipotent data at the
identity of the radical, and the Levi inclusion of twisted spaces cancels.
The density and the compact average then give the representatives and the
scale, and the model transports the orbit identity along the inclusion.
-/

noncomputable section
open Classical Filter Topology MeasureTheory Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.LogGerm
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe t u v w z

attribute [local instance] radicalTop radicalMeasurable
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace RaoRealization

/-- A horizontal slice through a point of a `T₁` factor is a closed embedding. -/
theorem isClosedEmbedding_slice {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [T1Space β] (b : β) : IsClosedEmbedding (fun a : α => (a, b)) := by
  refine ⟨isEmbedding_prodMkLeft b, ?_⟩
  have h : Set.range (fun a : α => (a, b)) = Set.univ ×ˢ {b} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [h]
  exact isClosed_univ.prod isClosed_singleton

/-- The realization from relative invariance of the density and compact
averaging. -/
theorem of_statements (hC : RaoCovarianceStatement.{t,w,z}) (hO : RaoOrbitStatement.{t,w,z}) :
    RaoRealizationStatement.{t,u,v,w,z} := by
  intro I _ F _ _ _ _ S R _ G _ _ _ _ _ _ _ X _ _ M _ _ _ _ _ _ _ _ Y _ _ B C A H D _ U P p hA
    Q L hQ hL dl _ hQL hLK hLU ξ hξO hlin j o hj hcen hjξ hcomm s hs hsj d hshift htriv hω
    hunit hf hcomp
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have : SecondCountableTopology F :=
    Langlands.HarmonicAnalysis.GeneralLocalField.secondCountableTopology F
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL
  -- The Levi inclusion of twisted spaces is a closed embedding.
  have hjM : IsClosedEmbedding D.P.j := by
    have h := D.P.product.comp (isClosedEmbedding_slice (1 : D.P.U))
    convert h using 1
    funext y
    simp [B.right_one]
  -- The rational points are Hausdorff, since they embed into `G`.
  have : T2Space (rationalPoints R.G) := hj.isEmbedding.t2Space
  have hG0 : IsClosedEmbedding (fun x => (U.ξ x : rationalPoints R.G)) := by
    have h := U.closed.comp (isClosedEmbedding_slice (1 : RationalPoint.unipotent R.χ))
    convert h using 1
    funext x
    simp
  let e : G ≃ₜ X := (B.rightChart o).toHomeomorphOfContinuousOpen
    (D.P.ambient.continuous_right.comp (continuous_const.prodMk continuous_id))
    (D.P.ambient.open_right o)
  have hξ : IsClosedEmbedding ξ := by
    rw [← hjM.of_comp_iff]
    have h := e.isClosedEmbedding.comp (hj.comp hG0)
    convert h using 1
    funext x
    exact hjξ x
  have hξm : Measurable ξ := hξ.continuous.measurable
  obtain ⟨hσ, hfin, hne, hOn, hcov⟩ :=
    hC C D.P.levi Q hQ U.dx U.O U.P ξ U.isOpen U.nonzero hξm hlin
  have hae : ∀ᵐ x ∂U.ν, ∃ a : M, C.conj a p = ξ x := hOn.mono fun x hx => hξO x hx
  obtain ⟨r, c, hr, hrξ, hc, hrν⟩ := hO C D.P.levi p hA D.l Q L hQ hL hQL dl U.ν hne ξ hξ hae hcov
  refine ⟨c, hc, ?_⟩
  intro U'
  have hsm : ENNReal.ofReal c • dl = c.toNNReal • dl := rfl
  have hAp : ∀ a ∈ A, C.conj a p = p := by
    intro a ha
    rw [hA] at ha
    exact ha
  let V : LeviAverage D U'.dy U'.ν U'.du :=
    { L := L
      compact := hL
      inside := hLK
      normalizes := hLU
      dl := c.toNNReal • dl
      l := Prod.fst
      k := Prod.snd
      joint := MeasurePreserving.id _
      r := r
      levi := hsm ▸ hrν
      s := s
      radical := hs }
  let Z : RaoModel U' P V :=
    { j := j
      closed := hj
      origin := o
      central := hcen
      radical := hsj
      base := D.P.j p
      fixed := by
        intro h hh
        have he := D.he (D.e.symm ⟨h, hh⟩)
        rw [ContinuousMulEquiv.apply_symm_apply] at he
        change B.conj h (D.P.j p) = D.P.j p
        rw [show h = D.P.i (D.e.symm ⟨h, hh⟩).val from he, D.P.conj_i,
          hAp _ (D.e.symm ⟨h, hh⟩).property]
      orbit := hrξ.mono fun x hx => by
        change B.conj (D.P.i (r x)) (D.P.j p) = B.right o (j (U.ξ x).val)
        rw [D.P.conj_i, hx, hjξ]
      commute := fun b => Eventually.of_forall fun x => hcomm b (r x)
      c := d
      shift := hshift
      trivial := htriv
      continuous := continuous_snd
      character := hω
      unitary := hunit
      smooth := hf
      compact := hcomp }
  exact ⟨V, Z, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, hr, hrξ⟩

end RaoRealization

/-- MW II.1.5: the moving chart is realized by a Levi orbit and a compact
average. -/
theorem raoRealization : RaoRealizationStatement.{t,u,v,w,z} :=
  RaoRealization.of_statements raoCovariance raoOrbit

end Langlands.Endoscopy.Weighted.Unramified
