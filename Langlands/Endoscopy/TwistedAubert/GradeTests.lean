import Langlands.Endoscopy.TwistedAubert.TruncatedIntegral
import Langlands.Endoscopy.TwistedAubert.PlacementIntegral
import Langlands.Endoscopy.TwistedAubert.JacquetExchange
import Langlands.Representation.Parabolic.FiniteLengthFunctorProof
import Langlands.Representation.Unitary.SquareIntegrableProof

/-! # Tests on a Levi grade of the support filtration -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Induction Filter MeasureTheory
open Aubert.ActualCutComplex
open scoped Classical _root_.Topology

universe u v
variable {n r : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {Y : GLComplex.{u,v} E.canonicalTopologicalData n} {s : Cuts n}
local notation "𝕋" => E.canonicalTopologicalData
local notation "G" => GeneralLinear n E.Carrier
local notation "C" => Aubert.ActualCutComplex.shape s
local instance gradeTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance gradeTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n

set_option maxHeartbeats 1800000

variable {F : ObjectRepFiltration (Y.leviRep s) r} {hs : reflect s = s}

/-- The support grades inherit admissibility from the Jacquet module. -/
theorem grade_admissible (F : ObjectRepFiltration (Y.leviRep s) r) (i : Fin r) :
    IsAdmissible (F.gradedRepresentation i).ρ := by
  let := (𝕋).leviTopologicalGroup C
  have hA : IsAdmissible (Y.leviRep s).ρ :=
    leviFiniteLengthAdmissibility E 𝕋 n C ((𝕋).normalizedJacquetFunctor C |>.obj Y.A)
      (Parabolic.FiniteLengthFunctorAssembly.normalizedJacquetFunctorFiniteLength E 𝕋 n C Y.A Y.finite)
  have hM : IsAdmissible (F.subrepresentation i.succ).toRepresentation :=
    isAdmissible_of_injective
      { toLinearMap := (F.subrepresentation i.succ).toSubmodule.subtype
        isIntertwining' _ := rfl } Subtype.val_injective hA
  refine isAdmissible_of_surjective_coefficients ?_ (F.gradedProjection i).hom
    (F.gradedProjection_surjective i) hM
  intro H
  obtain ⟨K,hK,hKH⟩ := (𝕋).leviCompactOpen C (H : Set _) (H.isOpen.mem_nhds H.one_mem)
  exact ⟨K,hK,hKH⟩

/-- Evaluation of an induced piece in the underlying Levi grade. -/
def gradeAt (F : ObjectRepFiltration (Y.leviRep s) r) (i : Fin r) (g : G) :
    piece F i →ₗ[ℂ] F.gradedRepresentation i where
  toFun f := f.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (Q : QuotientDomains F (Y.stableValue hs))

theorem gradeAt_move (i j : Fin r) (e : (paired Q).partner i = j) (f : piece F i) (g : G) :
    gradeAt F j g ((paired Q).moveTo i j e f) =
      Q.flag.moveTo i j e (gradeAt F i (Y.θ.symm g) f) := by
  subst j
  rfl

theorem gradeAt_fixed (i : (paired Q).Fixed) (f : piece F i.val) (g : G) :
    gradeAt F i.val g ((paired Q).fixedAction i f) =
      Q.flag.fixedAction i (gradeAt F i.val (Y.θ.symm g) f) :=
  gradeAt_move Q _ _ i.property f g

namespace Columns
variable (L : Y.Columns)
  (O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s))

/-- Projection to the row grade from sections in the upper step. -/
def supportVector (i : Fin O.length) (a : Y.A) (ha : a ∈ L.sections O i.succ) :
    (L.support O).gradedRepresentation i :=
  ((L.support O).gradedProjection i).hom ⟨(C).jacquetMk (action 𝕋 Y.A) a,
    (L.mem_support O i.succ _).mpr ⟨a,ha,rfl⟩⟩

theorem supportVector_fixed (D : QuotientDomains (L.support O) (Y.stableValue hs))
    (i : D.flag.Fixed) (a : Y.A) (ha : a ∈ L.sections O i.val.succ)
    (ht : Y.T a ∈ L.sections O i.val.succ) :
    D.flag.fixedAction i (L.supportVector O i.val a ha) = L.supportVector O i.val (Y.T a) ht := by
  let v := (C).jacquetMk (action 𝕋 Y.A) a
  have hv := (L.mem_support O i.val.succ v).mpr ⟨a,ha,rfl⟩
  have hw := (L.mem_support O i.val.succ (Y.stableValue hs v)).mpr
    ⟨Y.T a,ht,(Y.stableValue_mk hs a).symm⟩
  have h := D.moveTo_apply i.val i.val i.property ⟨v,D.upper _ hv⟩ (D.upper _ hw)
  rw [D.agrees _ ⟨v,hv⟩,D.agrees _ ⟨_,hw⟩] at h
  exact h.trans (congrArg (fun w => ((L.support O).gradedProjection i.val).hom w)
    (Subtype.ext (Y.stableValue_mk hs a)))

variable (i : Fin O.length) (x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s))
local notation "V" => ObjectRepFiltration.gradedRepresentation (L.support O) i
local notation "R" => blockTensorRepresentation E.canonicalTopologicalData L.shape L.blocks
local notation "M" => maximalCompactLevi E.canonicalTopologicalData (Aubert.ActualCutComplex.shape s)
local notation "U" => InversionCoordinates L.shape x.order

/-- A comparison of the induced piece with the sorted induction, with a
compatible evaluation on the Levi grade. The same measure correction is used
for every upper-step vector and every compact row translate. -/
structure RowIntegralChart [MeasurableSpace E.Carrier] (μ : Measure E.Carrier) where
  chart : (piece (L.support O) i).ρ.Equiv
    (NormalizedIntertwining.induced 𝕋 (permutedShape L.shape x.order)
      (permutedBlocks x.order L.blocks) 0).representation
  readout : V →ₗ[ℂ] BlockTensor 𝕋 L.shape L.blocks
  separates : ∀ v : V, (∀ k : M, readout ((V).ρ k.val v) = 0) → v = 0
  at_one : ∀ f, readout (gradeAt (L.support O) i 1 f) =
    (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v))) x.order).symm
      (inducedEval (π := permutedBlocks x.order L.blocks) (s := 0) (chart f) 1)
  factor : ℂˣ
  integral : ∀ (a : Y.A) (ha : a ∈ L.sections O i.succ) (k : M),
    SmoothWeakIntegral.HasIntegral R (Measure.pi fun _ : U => μ)
      (L.orbitIntegrand x a ((C).leviEmbedding E.Carrier k.val))
      ((factor : ℂ) • readout ((V).ρ k.val (L.supportVector O i a ha)))

variable {L O i x} [MeasurableSpace E.Carrier] {μ : Measure E.Carrier}
  (J : L.RowIntegralChart O i x μ)

namespace RowIntegralChart

/-- Tests use all compact row translations followed by smooth block functionals. -/
def test (t : M × SmoothDual R) : Module.Dual ℂ V :=
  t.2.val ∘ₗ J.readout ∘ₗ (V).ρ t.1.val

theorem test_separates (v : V) (h : ∀ t, J.test t v = 0) : v = 0 := by
  apply J.separates
  intro k
  by_contra hn
  let := (𝕋).leviTopologicalGroup L.shape
  have hc : ∀ H : OpenSubgroup (L.shape.Levi E.Carrier), ∃ K : OpenSubgroup _,
      IsCompact (K : Set (L.shape.Levi E.Carrier)) ∧ K ≤ H := by
    intro H
    obtain ⟨K,hK,hKH⟩ := (𝕋).leviCompactOpen L.shape (H : Set _) (H.isOpen.mem_nhds H.one_mem)
    exact ⟨K,hK,hKH⟩
  obtain ⟨ℓ,hℓ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal hc R
    (FiniteTensor.externalSmoothObject L.blocks).isSmooth hn
  exact hℓ (h (k,ℓ))

/-- Covariance under a compact Levi element does not contribute a modulus. -/
theorem at_compact (f : piece (L.support O) i) (k : M) :
    J.readout ((V).ρ k.val (gradeAt (L.support O) i 1 f)) =
      (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v))) x.order).symm
        (inducedEval (π := permutedBlocks x.order L.blocks) (s := 0) (J.chart f)
          ((C).leviEmbedding E.Carrier k.val)) := by
  let q := (C).leviInParabolic E.Carrier k.val
  have hδ : (𝕋).leviHalfModulus C k.val = 1 := by
    apply ((𝕋).leviHalfModulus_eq_one C _).mpr
    rw [(𝕋).leviModulus_apply]
    have hm (j : Fin (C).length) : (𝕋).determinantNorm ((C).size j) (k.val j) = 1 :=
      determinantNorm_eq_one_of_mem_integralSubgroup _ (k.prop j (Set.mem_univ _))
    simp only [hm,one_pow,div_one,Finset.prod_const_one]
  have hv : gradeAt (L.support O) i 1 ((piece (L.support O) i).ρ q.val f) =
      (V).ρ k.val (gradeAt (L.support O) i 1 f) := by
    change f.val.val (1 * q.val) = _
    rw [one_mul,← mul_one q.val]
    refine (f.val.property q 1).trans ?_
    change ((𝕋).parabolicHalfModulus C q : ℂ) •
      (V).ρ ((C).leviProjection E.Carrier q) (gradeAt (L.support O) i 1 f) = _
    rw [show (𝕋).parabolicHalfModulus C q = 1 from
          ((𝕋).parabolicHalfModulus_section C _).trans hδ,Units.val_one,one_smul,
        show (C).leviProjection E.Carrier q = k.val from (C).leviProjection_section E.Carrier _]
  rw [← hv,J.at_one]
  have he := J.chart.toIntertwiningMap.isIntertwining _ _ q.val f
  change J.chart ((piece (L.support O) i).ρ q.val f) = _ at he
  rw [he]
  apply congrArg (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v))) x.order).symm
  change (J.chart f).val.val (1 * q.val) = (J.chart f).val.val q.val
  rw [one_mul]

end RowIntegralChart
end Columns
end Langlands.Endoscopy.TwistedAubert.GLComplex
