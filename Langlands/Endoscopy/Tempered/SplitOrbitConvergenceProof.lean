import Langlands.Endoscopy.Tempered.SplitOrbitConvergenceStatement
import Langlands.Endoscopy.Tempered.SplitOrbitScalingProof
import Langlands.Endoscopy.Tempered.SplitExponentialProof
import Langlands.Endoscopy.Tempered.SplitOrbitOpenProof
import Langlands.Endoscopy.Tempered.LinearOrbitConvergenceProof
import Langlands.Endoscopy.Tempered.SubalgebraChartProof
import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.LocalField.Normalization.Proof

/-! # Convergence of principal nilpotent orbital integrals in types B and C -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration ActionOrbital
  HarmonicAnalysis Tempered SelfDualBlocks
open scoped _root_.Matrix
namespace LowerFlag

private def allCuts (n : ℕ) : EvenOrthogonal.Cuts n :=
  ⟨Finset.Icc 1 n, fun _ h => Finset.mem_Icc.mp h⟩

private theorem strict (b : Family) (n : ℕ) : StrictMono (cutLabel b (allCuts n)) := by
  have hl : (allCuts n).last = n := by
    refine (last_le _).antisymm ?_
    by_cases h : 1 ≤ n
    · exact Finset.le_sup (f := id) (show n ∈ (allCuts n).ends from Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
    · omega
  have hc : (allCuts n).ends.card = n := by simp [allCuts]
  have hf (k : ℕ) : ((allCuts n).ends.filter (· ≤ k)).card = min k n := by
    have h : (allCuts n).ends.filter (· ≤ k) = Finset.Icc 1 (min k n) := by
      ext x
      simp only [allCuts, Finset.mem_filter, Finset.mem_Icc, le_min_iff]
      tauto
    simp [h]
  intro x y hxy
  have hxy' : x.val < y.val := hxy
  have hrx := Fin.val_rev x
  have hry := Fin.val_rev y
  have hx := x.isLt
  have hy := y.isLt
  have hs : size b n = 2 * n ∨ size b n = 2 * n + 1 := by cases b <;> simp [size]
  simp only [cutLabel, hl, hf, hc]
  split_ifs <;> omega

private def lower (b : Family) (n : ℕ) (F : Type) [Field F] : Subgroup (points b n F) :=
  ((shape (cutLabel b (allCuts n))).oppositeParabolic F).comap (points b n F).subtype

private theorem mem_lower {b : Family} {n : ℕ} {F : Type} [Field F] (g : points b n F) :
    g ∈ lower b n F ↔ ∀ i j, i < j → g.val.val i j = 0 := by
  change g.val ∈ (shape _).oppositeParabolic F ↔ _
  rw [mem_oppositeParabolic_iff F (strict b n).monotone]
  simp only [IsLower, (strict b n).lt_iff_lt]

private theorem closed_lower (b : Family) (n : ℕ) (F : Type) [Field F]
    [TopologicalSpace F] [T2Space F] [IsTopologicalRing F] :
    IsClosed (lower b n F : Set (points b n F)) :=
  ((shape (cutLabel b (allCuts n))).isClosed_oppositeParabolic F).preimage continuous_subtype_val

section
open scoped Langlands.PadicField.CanonicalLocalField Langlands.Endoscopy.SplitBC.PadicPoints

private theorem compact_canonical {p : ℕ} [Fact p.Prime] (K : PadicField.{0} p)
    (b : Family) (n : ℕ) : CompactSpace (LeftQuotient (lower b n K.Carrier)) := by
  let c := allCuts n
  let w : points b n K.Carrier := ⟨long b K.Carrier c, long_mem_points c⟩
  let P := lower b n K.Carrier
  obtain ⟨B, hB, h⟩ := (iwasawaStatement K b n c).compactCover
  let f := fun y => leftQuotientMap P (w⁻¹ * y)
  have hf : Continuous f := (leftQuotient_isOpenQuotientMap P).continuous.comp
    (continuous_const.mul continuous_id)
  refine ⟨(hB.image hf).of_isClosed_subset isClosed_univ ?_⟩
  intro q _
  induction q using Quotient.inductionOn with
  | _ g =>
    obtain ⟨a, y, hy, e⟩ := h (w * g)
    refine ⟨y, hy, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    have eg : g * (w⁻¹ * y)⁻¹ = w⁻¹ * a.val * w := by
      rw [show g = w⁻¹ * (a.val * y) by rw [e, inv_mul_cancel_left]]
      group
    rw [eg]
    exact IsReversing.conj_mem_oppositeParabolic (cutLabel_monotone c)
      (long_isReversing (b := b) (F := K.Carrier) c) a.property
end

private theorem compact_lower {p : ℕ} [Fact p.Prime] {K : PadicField.{0} p}
    (T : K.TopologicalData) (b : Family) (n : ℕ) :
    letI := T.topology
    CompactSpace (LeftQuotient (lower b n K.Carrier)) := by
  rw [T.topology_eq_canonicalModule.trans K.canonicalTopologicalData.topology_eq_canonicalModule.symm]
  exact compact_canonical K b n

section Algebra
variable (b : Family) (n : ℕ) (F : Type) [Field F]

private def matrices : Subalgebra F (Mat b n F) :=
  Matrix.blockTriangularSubalgebra F F (OrderDual.toDual : Index b n → _)

private def flagLie : Submodule F (lieSpace b n F) :=
  (matrices b n F).toSubmodule.comap (lieSpace b n F).subtype

private def strictLie : Submodule F (flagLie b n F) where
  carrier := {x | ∀ i, x.val.val i i = 0}
  zero_mem' := fun _ => rfl
  add_mem' {x y} hx hy i := by
    change x.val.val i i + y.val.val i i = 0
    rw [hx i, hy i, add_zero]
  smul_mem' a x hx i := by
    change a • x.val.val i i = 0
    rw [hx i, smul_zero]

variable {b n F}

private theorem diag_mul {A B : Mat b n F} (ha : A ∈ matrices b n F)
    (hb : B ∈ matrices b n F) (i : Index b n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [show B j i = 0 from hb h, mul_zero]
    · rw [show A i j = 0 from ha h, zero_mul]
  · simp

private theorem matrix_mem (g : lower b n F) : g.val.val.val ∈ matrices b n F :=
  fun {_ _} h => (mem_lower _).mp g.property _ _ h

attribute [local instance] adjointAction

private def conjugate (g : lower b n F) : flagLie b n F ≃ₗ[F] flagLie b n F where
  toFun x := ⟨g.val • x.val, (matrices b n F).mul_mem
    ((matrices b n F).mul_mem (matrix_mem g) x.property) (matrix_mem g⁻¹)⟩
  invFun x := ⟨g.val⁻¹ • x.val, (matrices b n F).mul_mem
    ((matrices b n F).mul_mem (matrix_mem g⁻¹) x.property) (matrix_mem (g⁻¹)⁻¹)⟩
  left_inv x := Subtype.ext (inv_smul_smul g.val x.val)
  right_inv x := Subtype.ext (smul_inv_smul g.val x.val)
  map_add' x y := by
    apply Subtype.ext; apply Subtype.ext
    change g.val.val.val * (x.val.val + y.val.val) * (g.val.val⁻¹).val = _ + _
    rw [mul_add, add_mul]
    rfl
  map_smul' a x := by
    apply Subtype.ext; apply Subtype.ext
    change g.val.val.val * (a • x.val.val) * (g.val.val⁻¹).val = a • _
    rw [mul_smul_comm, smul_mul_assoc]
    rfl

private theorem trivial_diagonal (g : lower b n F) (x : flagLie b n F) :
    conjugate g x - x ∈ strictLie b n F := by
  intro i
  have hx : x.val.val ∈ matrices b n F := x.property
  have hi : (g.val.val⁻¹).val ∈ matrices b n F := matrix_mem g⁻¹
  change (g.val.val.val * x.val.val * (g.val.val⁻¹).val) i i - x.val.val i i = 0
  rw [diag_mul ((matrices b n F).mul_mem (matrix_mem g) hx) hi, diag_mul (matrix_mem g) hx,
    mul_right_comm, ← diag_mul (matrix_mem g) hi, Units.mul_inv, Matrix.one_apply_eq,
    one_mul, sub_self]

private theorem restrict_det {E : Type} [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (V : Submodule F E) (T : E ≃ₗ[F] E) (ht : ∀ x, T x - x ∈ V) :
    ∃ U : V ≃ₗ[F] V, (∀ v, (U v).val = T v) ∧ LinearEquiv.det T = LinearEquiv.det U := by
  have hm : V.map T.toLinearMap = V := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact (sub_add_cancel (T x) x) ▸ V.add_mem (ht x) hx
    · intro hy
      refine ⟨T.symm y, ?_, T.apply_symm_apply y⟩
      have h := ht (T.symm y)
      rw [T.apply_symm_apply] at h
      change T.symm y ∈ V
      simpa only [sub_sub_cancel] using V.sub_mem hy h
  exact ⟨T.ofSubmodules V V hm, fun _ => rfl,
    det_eq_of_sub_mem V T _ (fun _ => rfl) ht⟩

end Algebra

private local instance strictGroup {b : Family} {n : ℕ} {F : Type} [Field F] :
    AddCommGroup (strictLie b n F) :=
  Submodule.addCommGroup (M := flagLie b n F) (R := F) (strictLie b n F)

attribute [local instance] adjointAction

private theorem restrict_conjugate {b : Family} {n : ℕ} {F : Type} [Field F] (g : lower b n F) :
    ∃ U : strictLie b n F ≃ₗ[F] strictLie b n F,
      (∀ v, (U v).val.val = g.val • v.val.val) ∧
      LinearEquiv.det (R := F) (M := flagLie b n F) (conjugate g) =
      LinearEquiv.det (R := F) (M := strictLie b n F) U := by
  obtain ⟨U, hu, hd⟩ := restrict_det (F := F) (E := flagLie b n F)
    (strictLie b n F) (conjugate g) (trivial_diagonal g)
  exact ⟨U, fun v => congrArg Subtype.val (hu v), hd⟩

section Modulus
private theorem modulus_of_restriction
    {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [IsUltrametricDist F] [CharZero F] [CompleteSpace F]
    {A : Type} [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
    [IsUltrametricDist A] [CompleteSpace A]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    (i : Y →L[F] A) (ρ : G →* A) (e : OpenPartialHomeomorph Y G)
    (hi : Topology.IsEmbedding i) (hρ : Function.Injective ρ) (he : 0 ∈ e.source)
    (h₀ : e 0 = 1) (hrep : ∀ x ∈ e.source, ρ (e x) = NormedSpace.exp (i x))
    (S : Subalgebra F A) (P : Subgroup G) (W : Submodule F Y)
    [LocallyCompactSpace P] [SecondCountableTopology P] [hW : IsModuleTopology F W]
    (hc : IsClosed (S : Set A)) (hp : ∀ x, x ∈ P ↔ ρ x ∈ S) (hw : ∀ x, x ∈ W ↔ i x ∈ S)
    (g : P) (T : W ≃ₗ[F] W) (ht : ∀ x, i (T x) = ρ g * i x * ρ (g⁻¹ : P)) :
    modularCharacter g = distribHaarChar F (LinearEquiv.det T) := by
  obtain ⟨f, hf, hf₀, hf'⟩ := subalgebraChart i ρ e he h₀ hrep S P W hc
    (Filter.Eventually.of_forall hp) hw
  refine exponentialModulus (i.comp W.subtypeL) (ρ.comp P.subtype) f
    (hi.comp Topology.IsEmbedding.subtypeVal) (hρ.comp Subtype.val_injective)
    hf hf₀ ?_ g T ht
  intro x hx
  change ρ (f x).val = _
  rw [(hf' x hx).2]
  exact hrep _ (hf' x hx).1

open scoped Matrix.Norms.Elementwise
attribute [local instance] UltrametricMatrix.isUltrametricDist

section
variable {ι F : Type} [Fintype ι] [DecidableEq ι] [NontriviallyNormedField F]
  [IsUltrametricDist F]

private local instance supRing : NormedRing (Matrix ι ι F) :=
  { (Matrix.normedAddCommGroup : NormedAddCommGroup (Matrix ι ι F)),
    (inferInstance : Ring (Matrix ι ι F)) with norm_mul_le := UltrametricMatrix.norm_mul_le }

private local instance supAlgebra : NormedAlgebra F (Matrix ι ι F) :=
  { (inferInstance : Algebra F (Matrix ι ι F)) with norm_smul_le := fun c X => (norm_smul c X).le }

private local instance supComplete [CompleteSpace F] :
    @CompleteSpace (Matrix ι ι F) supRing.toUniformSpace :=
  inferInstanceAs (CompleteSpace (ι → ι → F))
end

attribute [local instance] supRing supAlgebra supComplete

set_option maxHeartbeats 800000 in
private theorem lower_modulus {b : Family} {n : ℕ} {F : Type} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [LocallyCompactSpace (lower b n F)] [SecondCountableTopology (lower b n F)]
    (g : lower b n F) :
    modularCharacter g = distribHaarChar F
      (LinearEquiv.det (R := F) (M := flagLie b n F) (conjugate g)) := by
  let _ := LocalGalois.localNormedField F
  let _ := LocalGalois.localNormedField_ultrametric F
  let _ := LocalGalois.localNormedField_complete F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : IsModuleTopology F (lieSpace b n F) := isModuleTopology_submodule _
  have hW : IsModuleTopology F (flagLie b n F) := isModuleTopology_submodule _
  obtain ⟨e, _, he, h₀, hrep, _⟩ := splitExponential b n F
  let i : lieSpace b n F →L[F] Mat b n F := (lieSpace b n F).subtypeL
  let ρ : points b n F →* Mat b n F := (Units.coeHom _).comp (points b n F).subtype
  have hp (x : points b n F) : x ∈ lower b n F ↔ ρ x ∈ matrices b n F :=
    (mem_lower x).trans ⟨fun h {_ _} => h _ _, fun h _ _ hij => h hij⟩
  have hρ : Function.Injective ρ := fun _ _ h => Subtype.ext (Units.ext h)
  exact modulus_of_restriction (F := F) (A := Mat b n F) (Y := lieSpace b n F) (hW := hW)
    (G := points b n F) i ρ e Topology.IsEmbedding.subtypeVal hρ he h₀ hrep
    (matrices b n F) (lower b n F) (flagLie b n F)
    (isClosed_submodule (matrices b n F).toSubmodule) hp
    (fun _ => Iff.rfl) g (conjugate g) (fun _ => rfl)

end Modulus

open scoped _root_.Topology

private theorem nilpotent {b : Family} {n : ℕ} {F : Type} [Field F]
    (x : strictLie b n F) : IsNilpotent x.val.val.val := by
  have hu : x.val.val.valᵀ ^ size b n = 0 := by
    apply Pinned.upper_nil
    intro i j h
    rcases h.eq_or_lt with rfl | h
    · exact x.property j
    · have hl : x.val.val.val ∈ matrices b n F := x.val.property
      exact hl h
  refine ⟨size b n, ?_⟩
  rwa [← Matrix.transpose_pow, Matrix.transpose_eq_zero] at hu

private theorem open_piece {b : Family} {n : ℕ} {F : Type} [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (c : Fin n → F) (hc : ∀ i, c i ≠ 0) (Y : lieSpace b n F)
    (hy : Y.val = ∑ i : Fin n, c i • negativeSimple b F i) :
    ∃ v : strictLie b n F, ∀ᶠ w in 𝓝 v, w.val.val ∈ orbit (points b n F) Y := by
  have hs : Principal.Shift Y.val := by rw [hy]; exact Principal.opposite_shift c hc
  have hz (i j : Index b n) (h : i ≤ j) : Y.val i j = 0 := by
    by_contra he
    have := (hs i j).mp he
    have h' : i.val ≤ j.val := h
    omega
  have hw : Y ∈ flagLie b n F := fun {i j} h => hz i j (le_of_lt h)
  let v : strictLie b n F := ⟨⟨Y, hw⟩, fun i => hz i i le_rfl⟩
  have hn : ∀ k : ℕ, Y.val ^ k = 0 ↔ size b n ≤ k := by
    rw [hy]
    exact (splitCentralizer F b n c hc).2.1
  obtain ⟨a, _, _, ha⟩ := (splitOrbitOpen F b n Y hn).1
  have hcont : Continuous (fun w : strictLie b n F => w.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine ⟨v, ?_⟩
  have ht : Filter.Tendsto (fun w : strictLie b n F => w.val.val) (𝓝 v) (𝓝 Y) :=
    hcont.continuousAt
  filter_upwards [ht.eventually ha] with w hw
  exact ⟨a w.val.val, hw (nilpotent w)⟩

private theorem continuous_adjoint (b : Family) (n : ℕ) (F : Type) [Field F]
    [TopologicalSpace F] [IsTopologicalRing F] :
    ContinuousSMul (points b n F) (lieSpace b n F) := by
  have h : Continuous (fun g : points b n F => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  constructor
  apply Continuous.subtype_mk
  exact ((h.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)).mul
    (h.comp continuous_fst.inv)

end LowerFlag

open LowerFlag
attribute [local instance] LowerFlag.strictGroup
attribute [local instance] adjointAction

set_option maxHeartbeats 800000 in
/-- Principal nilpotent orbital integrals in the split symplectic and odd
orthogonal groups define distributions for every compatible quotient measure. -/
theorem splitOrbitConvergence : SplitOrbitConvergenceStatement := by
  intro p _ K T F b n c hc G Y hy H _ _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  let _ : IsModuleTopology F (lieSpace b n F) := isModuleTopology_submodule _
  let _ : LocallyCompactSpace (lieSpace b n F) := locallyCompactSpace_of_finiteDimensional F _
  let _ : SecondCountableTopology (lieSpace b n F) := secondCountableTopology_of_finiteDimensional F _
  let _ : ContinuousSMul G (lieSpace b n F) := continuous_adjoint b n F
  let P := lower b n F
  have hP : IsClosed (P : Set G) := closed_lower b n F
  let _ : LocallyCompactSpace P := hP.locallyCompactSpace
  let _ : SecondCountableTopology P := TopologicalSpace.Subtype.secondCountableTopology (P : Set G)
  let _ : CompactSpace (LeftQuotient P) := compact_lower T b n
  let _ : IsModuleTopology F (flagLie b n F) := isModuleTopology_submodule _
  let _ : IsModuleTopology F (strictLie b n F) :=
    isModuleTopology_submodule (F := F) (V := flagLie b n F) (strictLie b n F)
  let i := fun v : strictLie b n F => v.val.val
  have hi : Topology.IsClosedEmbedding i :=
    (isClosed_submodule (flagLie b n F)).isClosedEmbedding_subtypeVal.comp
      (isClosed_submodule (F := F) (V := flagLie b n F) (strictLie b n F)).isClosedEmbedding_subtypeVal
  refine linearOrbitConvergence G Y P hP (F := F) (V := strictLie b n F)
    i hi (open_piece c hc Y hy) ?_ dg dh ν hν
  intro g
  obtain ⟨U, hu, hd⟩ := restrict_conjugate g
  exact ⟨U, hu, (lower_modulus g).trans (congrArg (distribHaarChar F) hd)⟩

end Langlands.Endoscopy.SplitBC
