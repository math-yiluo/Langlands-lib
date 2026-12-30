import Langlands.Endoscopy.TwistedAubert.GradeTests

/-! # Intertwining the fixed grade by passage to a weak limit -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns.RowIntegralChart
open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining Filter MeasureTheory
open CompactVariation
open scoped Classical _root_.Topology

universe u v
variable {n p : ℕ} [Fact p.Prime] {E : PadicField.{u} p}
  {Y : GLComplex.{u,v} E.canonicalTopologicalData n} {s : Cuts n}
  {L : Y.Columns} {O : SupportOrder E.canonicalTopologicalData L.shape (Aubert.ActualCutComplex.shape s)}
  {i : Fin O.length} {x : RowAssignment L.shape (Aubert.ActualCutComplex.shape s)}
local notation "𝕋" => E.canonicalTopologicalData
local notation "G" => GeneralLinear n E.Carrier
local notation "C" => Aubert.ActualCutComplex.shape s
local notation "V" => ObjectRepFiltration.gradedRepresentation (L.support O) i
local notation "R" => blockTensorRepresentation E.canonicalTopologicalData L.shape L.blocks
local notation "M" => maximalCompactLevi E.canonicalTopologicalData (Aubert.ActualCutComplex.shape s)
local notation "U" => InversionCoordinates L.shape x.order
local instance limitTopology : TopologicalSpace E.Carrier := E.canonicalTopologicalData.topology
local instance limitTopGroup : IsTopologicalGroup (GeneralLinear n E.Carrier) :=
  E.canonicalTopologicalData.generalLinearTopologicalGroup n
variable [MeasurableSpace E.Carrier] {μ : Measure E.Carrier} (J : L.RowIntegralChart O i x μ)
set_option maxHeartbeats 2000000

omit [MeasurableSpace E.Carrier] in
private theorem embedded (k : M) :
    (C).leviEmbedding E.Carrier k.val ∈ (C).parabolic E.Carrier ⊓ maximalCompact 𝕋 n := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  refine ⟨((C).leviInParabolic E.Carrier k.val).prop,?_⟩
  exact (BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff C k.val).mpr
    (fun j => k.prop j (Set.mem_univ _))

/-- The grade vector in the normalization of the coordinate integral. -/
def projected (a : Y.A) (ha : a ∈ L.sections O i.succ) : V :=
  (J.factor : ℂ) • L.supportVector O i a ha

theorem projected_test (a : Y.A) (ha : a ∈ L.sections O i.succ) (k : M) (ℓ : SmoothDual R) :
    J.test (k,ℓ) (J.projected a ha) = ∫ t, ℓ.val (L.orbitIntegrand x a
      ((C).leviEmbedding E.Carrier k.val) t) ∂(Measure.pi fun _ : U => μ) := by
  rw [(J.integral a ha k ℓ).2]
  change ℓ.val (J.readout ((V).ρ k.val ((J.factor : ℂ) • L.supportVector O i a ha))) = _
  rw [map_smul,map_smul]

/-- Every truncation projects into a single finite-dimensional space, which
can also be taken to contain any prescribed vector. -/
theorem common_level {a : Y.A} {y : ℕ → Y.A} {z : ℂ} (hy : L.FlatTruncation x z a y)
    (hs : ∀ j, y j ∈ L.sections O i.succ) (v : V) :
    ∃ S : Submodule ℂ V, Module.Finite ℂ S ∧ (∀ j, J.projected (y j) (hs j) ∈ S) ∧ v ∈ S := by
  let := (𝕋).valuativeRel
  let := (𝕋).localField
  let e := (C).leviEmbedding E.Carrier
  let K := maximalCompactLeviOpen 𝕋 C ⊓ OpenSubgroup.comap e
    ((C).leviEmbeddingContinuous E.Carrier).continuous (rightStabilizer (L.zeroChart a))
  let S := fixedVectors (V).ρ K.toSubgroup
  have hS : Module.Finite ℂ S := (grade_admissible (L.support O) i).2 K
  refine ⟨S ⊔ ℂ ∙ v,Module.Finite.of_fg ((Module.Finite.iff_fg.mp hS).sup
    (Submodule.fg_span_singleton _)),fun j => ?_,(le_sup_right : ℂ ∙ v ≤ S ⊔ ℂ ∙ v)
      (Submodule.mem_span_singleton_self v)⟩
  apply (le_sup_left : S ≤ S ⊔ ℂ ∙ v)
  intro h
  let m : M := ⟨h.val,h.property.1⟩
  let b := J.projected (y j) (hs j)
  change (V).ρ m.val b = b
  apply sub_eq_zero.mp
  apply J.test_separates
  rintro ⟨k,ℓ⟩
  rw [map_sub,sub_eq_zero]
  have he : J.test (k,ℓ) ((V).ρ m.val b) = J.test (k * m,ℓ) b := by
    change ℓ.val (J.readout ((V).ρ k.val ((V).ρ m.val b))) =
      ℓ.val (J.readout ((V).ρ (k.val * m.val) b))
    rw [map_mul]
    rfl
  rw [he]
  unfold b
  rw [J.projected_test,J.projected_test,Subgroup.coe_mul,map_mul]
  exact integral_congr_ae (ae_of_all _ fun t => congrArg ℓ.val
    (L.flat_invariant x hy (embedded k) (embedded m).1 h.property.2 j t))

variable {z : ℂ} (A : InducedMap E.canonicalTopologicalData L.shape L.blocks (z • x.direction)
  (permutedBlocks x.order L.blocks) (permutedParameter x.order (z • x.direction)))

/-- Transfer the compact model of the intertwiner to the induced piece. -/
def transfer : Y.A →ₗ[ℂ] piece (L.support O) i :=
  J.chart.toLinearEquiv.symm.toLinearMap ∘ₗ fixedMap A ∘ₗ L.zeroChart.toLinearEquiv.toLinearMap

/-- Evaluation at one of the transferred compact model. -/
def valueAtOne : Y.A →ₗ[ℂ] V := gradeAt (L.support O) i 1 ∘ₗ J.transfer A

variable [BorelSpace E.Carrier]

theorem test_limits (hA : IsIntertwiningIntegral μ x.order L.blocks (z • x.direction) A) :
    ∃ d : ℂˣ, ∀ (a : Y.A) (y : ℕ → Y.A), L.FlatTruncation x z a y →
      ∀ (hs : ∀ j, y j ∈ L.sections O i.succ) (t : M × SmoothDual R),
      Tendsto (fun j => J.test t (J.projected (y j) (hs j))) atTop
        (𝓝 (J.test t ((d : ℂ) • J.valueAtOne A a))) := by
  obtain ⟨d,hd⟩ := L.plain_integral x hA
  refine ⟨d,?_⟩
  rintro a y hy hs ⟨k,ℓ⟩
  have ht := L.tendsto_flat x hy (embedded k) (hd a _ (embedded k).2)
    (fun j => J.integral (y j) (hs j) k) ℓ
  have he : J.readout ((V).ρ k.val (J.valueAtOne A a)) =
      (PiTensorProduct.reindex ℂ (fun j => (L.blocks j : Type (max u v))) x.order).symm
        (inducedEval (fixedMap A (L.zeroChart a)) ((C).leviEmbedding E.Carrier k.val)) := by
    refine (J.at_compact (J.transfer A a) k).trans ?_
    have hc : J.chart (J.transfer A a) = fixedMap A (L.zeroChart a) :=
      J.chart.toLinearEquiv.apply_symm_apply _
    rw [hc]
  rw [← he] at ht
  change Tendsto (fun j => ℓ.val (J.readout ((V).ρ k.val
    ((J.factor : ℂ) • L.supportVector O i (y j) (hs j))))) atTop
      (𝓝 (ℓ.val (J.readout ((V).ρ k.val ((d : ℂ) • J.valueAtOne A a)))))
  simp only [map_smul] at ht ⊢
  exact ht

/-- Passing to the limit commutes with the action on the fixed Levi grade.
The two measure normalizations on the orbital and intertwining sides are
constant through the two sequences. -/
theorem valueAtOne_fixed {hs : reflect s = s}
    (Q : QuotientDomains (L.support O) (Y.stableValue hs)) (hi : Q.partner i = i)
    (hA : IsIntertwiningIntegral μ x.order L.blocks (z • x.direction) A)
    (a : Y.A) (y : ℕ → Y.A)
    (hy : ∀ j, y j ∈ L.sections O i.succ ∧ Y.T (y j) ∈ L.sections O i.succ)
    (h₁ : L.FlatTruncation x z a y) (h₂ : L.FlatTruncation x z (Y.T a) (Y.T ∘ y)) :
    Q.flag.fixedAction ⟨i,hi⟩ (J.valueAtOne A a) = J.valueAtOne A (Y.T a) := by
  let T := Q.flag.fixedAction ⟨i,hi⟩
  obtain ⟨d,hd⟩ := J.test_limits A hA
  obtain ⟨S,hS,hv,hx⟩ := J.common_level h₁ (fun j => (hy j).1) ((d : ℂ) • J.valueAtOne A a)
  have ht (j : ℕ) : T (J.projected (y j) (hy j).1) = J.projected (Y.T (y j)) (hy j).2 := by
    unfold projected
    rw [map_smul]
    exact congrArg ((J.factor : ℂ) • ·)
      (L.supportVector_fixed O Q ⟨i,hi⟩ (y j) (hy j).1 (hy j).2)
  have h := map_of_test_limits J.test J.test J.test_separates J.test_separates S hv hx T
    ((d : ℂ) • J.valueAtOne A (Y.T a)) (hd a y h₁ (fun j => (hy j).1)) (by
      intro t
      simp only [ht]
      exact hd (Y.T a) _ h₂ (fun j => (hy j).2) t)
  rw [map_smul] at h
  exact (smul_right_injective ↥V d.ne_zero) h

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns.RowIntegralChart
