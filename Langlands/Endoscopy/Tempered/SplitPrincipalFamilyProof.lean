import Langlands.Endoscopy.Tempered.SplitPrincipalFamilyStatement
import Langlands.Endoscopy.Tempered.CyclicConjugacyProof
import Langlands.Endoscopy.Tempered.SplitOrbitIsolationProof
import Langlands.Endoscopy.Classical.SplitBCConjugationProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Analysis.Local.QuotientMeasureExistence

/-! # Finite principal orbit families retaining one normalization -/

noncomputable section
open scoped Topology _root_.Matrix
namespace Langlands.Endoscopy.SplitBC
open MeasureTheory MeasureTheory.Measure MulAction QuotientIntegration ActionOrbital Tempered
  HarmonicAnalysis HarmonicAnalysis.Distribution CyclicConjugacy
attribute [local instance] adjointAction
namespace PrincipalFamily

section Algebra
variable {n : ℕ} (b : Family) (F : Type) [Field F] (i : Fin n)

private theorem conj_negative (t : Fin n → Fˣ) :
    (diagonal b t).val * negativeSimple b F i * ((diagonal b t)⁻¹).val =
      (simpleRoot b i t).val⁻¹ • negativeSimple b F i := by
  have h : (diagonal b t⁻¹).val * rootVector b F i * ((diagonal b t⁻¹)⁻¹).val =
      (simpleRoot b i t⁻¹).val • rootVector b F i := by
    rw [(diagonal_semiconj_rootVector b i t⁻¹).eq, Units.mul_inv_cancel_right]
  have ht := congrArg Matrix.transpose h
  have hd (s : Fin n → Fˣ) : (diagonal b s).valᵀ = (diagonal b s).val :=
    Matrix.diagonal_transpose _
  rw [Matrix.transpose_mul, Matrix.transpose_mul, map_inv, inv_inv, hd, ← map_inv,
    hd, map_inv, Matrix.transpose_smul, map_inv, Units.val_inv_eq_inv_val, ← mul_assoc] at ht
  rw [negativeSimple, Matrix.mul_smul, Matrix.smul_mul, ht, smul_comm]

private theorem coefficients (X : lieSpace b n F)
    (hx : ∃ g : points b n F, g ∈ torus b n F ∧
      X.val = g.val.val * (∑ i : Fin n, negativeSimple b F i) * (g.val⁻¹).val) :
    ∃ c : Fin n → F, (∀ i, c i ≠ 0) ∧ X.val = ∑ i : Fin n, c i • negativeSimple b F i := by
  obtain ⟨g,⟨t,ht⟩,h⟩ := hx
  change diagonal b t = g.val at ht
  refine ⟨fun i => (simpleRoot b i t).val⁻¹, fun i => inv_ne_zero (Units.ne_zero _), ?_⟩
  rw [h, ← ht, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => conj_negative b F i t)

end Algebra

variable {n : ℕ} {b : Family} {F : Type} [Field F] [CharZero F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Choose representatives using the finite range of the orbit map, with the
initial coefficient vector representing its own orbit. -/
private theorem representatives (X : lieSpace b n F) (c : Fin n → F) (hc : ∀ i, c i ≠ 0)
    (hx : X.val = ∑ i : Fin n, c i • negativeSimple b F i) :
    ∃ (O : Type) (_ : Fintype O) (r₀ : O) (Z : O → lieSpace b n F), Z r₀ = X ∧
      (∀ i, ∃ d : Fin n → F, (∀ k, d k ≠ 0) ∧ (Z i).val = ∑ k, d k • negativeSimple b F k) ∧
      (∀ W : lieSpace b n F, (∀ k : ℕ, W.val ^ k = 0 ↔ size b n ≤ k) ↔
        ∃! i, W ∈ orbit (points b n F) (Z i)) := by
  classical
  let G := points b n F
  let Y := principalRepresentative b c
  let f : Fˣ → Set (lieSpace b n F) := fun a => orbit G (Y a)
  obtain ⟨hall,heq⟩ := cyclicConjugacy F b n c hc
  let H := (powMonoidHom 2 : Fˣ →* Fˣ).range
  have : Finite (Fˣ ⧸ H) := GaloisCohomology.Local.finite_quotient_range_powMonoidHom
    (K := F) (n := 2) (by norm_num)
  have fin : (Set.range f).Finite := by
    apply (Set.finite_range (fun q : Fˣ ⧸ H => f q.out)).subset
    rintro _ ⟨a,rfl⟩
    let q : Fˣ ⧸ H := a
    refine ⟨q, orbit_eq_iff.mpr ((heq _ _).mpr (Or.inr (Or.inr ?_)))⟩
    have ht : q.out / a ∈ H := QuotientGroup.eq_iff_div_mem.mp q.out_eq
    obtain ⟨t,ht⟩ := ht
    exact ⟨t,ht.symm.trans (sq t)⟩
  let O := Set.range f
  let r₀ : O := ⟨f 1,1,rfl⟩
  let p (i : O) : Fˣ := if i = r₀ then 1 else i.property.choose
  let Z (i : O) := Y (p i)
  have horb (i : O) : orbit G (Z i) = i.val := by
    change f (p i) = _
    unfold p
    split
    · subst i; rfl
    · exact i.property.choose_spec
  refine ⟨O,fin.fintype,r₀,Z,?_,fun i => ⟨principalWeight b c (p i),weight_ne_zero b c hc _,rfl⟩,?_⟩
  · apply Subtype.ext
    rw [hx]
    simp [Z,Y,p,principalRepresentative,principalWeight]
  · intro W
    constructor
    · intro h
      obtain ⟨a,ha⟩ := (hall W).mp h
      let i : O := ⟨f a, a, rfl⟩
      refine ⟨i,by change W ∈ orbit G (Z i); rw [horb]; exact ha,?_⟩
      intro j hj
      apply Subtype.ext
      rw [← horb j, ← orbit_eq_iff.mpr hj]
      exact orbit_eq_iff.mpr ha
    · rintro ⟨i,hi,_⟩
      exact (hall W).mpr ⟨p i,hi⟩

private theorem quotient_exists [MeasurableSpace (points b n F)] [BorelSpace (points b n F)]
    (dg : Measure (points b n F)) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
    (Z : lieSpace b n F) (c : Fin n → F) (hc : ∀ i, c i ≠ 0)
    (hz : Z.val = ∑ i : Fin n, c i • negativeSimple b F i) :
    let H := stabilizer (points b n F) Z
    ∃ (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : MeasurableMul H)
      (_ : MeasurableSpace (LeftQuotient H)) (_ : BorelSpace (LeftQuotient H))
      (dh : Measure H) (_ : dh.IsHaarMeasure) (_ : dh.IsMulRightInvariant)
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dh ν := by
  let G := points b n F
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : IsModuleTopology F (Mat b n F) := isModuleTopology_matrix F _ _
  let _ : SecondCountableTopology (Mat b n F) := secondCountableTopology_of_finiteDimensional F _
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Mat b n F)
  let _ : SecondCountableTopology (Mat b n F)ˣ := hval.isEmbedding.secondCountableTopology
  let _ : SecondCountableTopology G := TopologicalSpace.Subtype.secondCountableTopology
    (G : Set (Mat b n F)ˣ)
  let _ : LocallyCompactSpace G := locallyCompact_points b n F
  have : dg.Regular := Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  rw [OrbitScaling.stab_eq]
  let H := pointCentralizer Z.val
  have hs : IsClosed (H : Set G) := by
    have h : Continuous (fun g : G => g.val.val) := Units.continuous_val.comp continuous_subtype_val
    exact isClosed_eq (h.mul continuous_const) (continuous_const.mul h)
  let _ : LocallyCompactSpace H := hs.locallyCompactSpace
  have hy : Principal.Shift Z.val := by rw [hz]; exact Principal.opposite_shift _ hc
  have hcomm (g h : H) : g * h = h * g := by
    apply Subtype.ext
    apply Subtype.ext
    apply Units.ext
    exact (Principal.commute hy g.property h.property).eq
  let _ : MeasurableSpace H := _root_.borel H
  let _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace (LeftQuotient H) := _root_.borel _
  let _ : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let dh : Measure H := Measure.haar
  have hr : dh.IsMulRightInvariant := by
    constructor
    intro g
    rw [show (· * g) = (g * ·) from funext fun h => hcomm h g]
    exact map_mul_left_eq_self dh g
  obtain ⟨ν,hν⟩ := compatibleMeasureExists H hs dg dh
  exact ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,dh,
    inferInstance,hr,ν,hν⟩

omit [CharZero F] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem other [IsTopologicalRing F] [MeasurableSpace (points b n F)]
    [BorelSpace (points b n F)] {dg : Measure (points b n F)} (Z : lieSpace b n F)
    (A : OrbitTerm dg (lieSpace b n F)) (c : Fin n → F) (hc : ∀ i, c i ≠ 0)
    (hz : A.x.val = ∑ i : Fin n, c i • negativeSimple b F i) (hd : Z ∉ orbit (points b n F) A.x) :
    OtherRegular Z dg A.integral := by
  obtain ⟨m,hb,hm,dh,hh,hr,hν⟩ := A.compatible
  exact ⟨c,A.x,hc,hz,hd,m,hb,hm,A.space,A.borel,dh,hh,hr,A.ν,hν,fun _ => rfl⟩

end PrincipalFamily
open PrincipalFamily

theorem splitPrincipalFamily : SplitPrincipalFamilyStatement := by
  classical
  intro p _ K T F b n G Y X hx H _ _ _ _ _ _ _ _ _ _ dg _ _ dh _ _ ν hν
  let _ := T.topology
  let _ := T.valuativeRel
  let _ := T.localField
  let _ : CharZero F := Algebra.charZero_of_charZero (Padic p) K.Carrier
  let _ : T2Space F := t2Space_of_finiteDimensional F F
  let _ : ContinuousSMul G Y := continuousAdjointAction b n F
  obtain ⟨c,hc,hX⟩ := coefficients b F X hx
  obtain ⟨O,hO,r₀,Z,h₀,hZ,hfull⟩ := representatives X c hc hX
  let A₀ : OrbitTerm dg Y := {
    x := X
    weight := 1
    space := inferInstance
    borel := inferInstance
    ν := ν
    compatible := ⟨inferInstance,inferInstance,inferInstance,dh,inferInstance,inferInstance,hν⟩
    integrable := (splitOrbitConvergence T b n c hc X hX dg dh ν hν).1 }
  have existsTerm (i : O) : ∃ A : OrbitTerm dg Y, A.x = Z i ∧ A.weight = 1 ∧
      (i = r₀ → A = A₀) := by
    by_cases he : i = r₀
    · subst i
      exact ⟨A₀,h₀.symm,rfl,fun _ => rfl⟩
    obtain ⟨d,hd,hz⟩ := hZ i
    obtain ⟨m,hb,hm,mq,hq,ds,hh,hr,μ,hμ⟩ := quotient_exists dg (Z i) d hd hz
    let A : OrbitTerm dg Y := {
      x := Z i
      weight := 1
      space := mq
      borel := hq
      ν := μ
      compatible := ⟨m,hb,hm,ds,hh,hr,hμ⟩
      integrable := (splitOrbitConvergence T b n d hd (Z i) hz dg ds μ hμ).1 }
    exact ⟨A,rfl,rfl,fun h => (he h).elim⟩
  choose A ha hw hfirst using existsTerm
  have coeff (i : O) : ∃ d : Fin n → F, (∀ k, d k ≠ 0) ∧
      (A i).x.val = ∑ k, d k • negativeSimple b F k := by rw [ha]; exact hZ i
  have idx (i : O) : ∀ k : ℕ, (A i).x.val ^ k = 0 ↔ size b n ≤ k := by
    obtain ⟨d,hd,hz⟩ := coeff i
    rw [hz]
    exact (splitCentralizer F b n d hd).2.1
  have hall (W : Y) : (∀ k : ℕ, W.val ^ k = 0 ↔ size b n ≤ k) ↔
      ∃! i, W ∈ orbit G (A i).x := by simp only [ha]; exact hfull W
  refine ⟨inferInstance,O,hO,r₀,A,(ha r₀).trans h₀,?_,hall,?_,?_⟩
  · intro f
    rw [hfirst r₀ rfl]
    rfl
  · intro i j hij
    obtain ⟨d,hd,hz⟩ := coeff j
    apply other (A i).x (A j) d hd hz
    intro he
    exact hij (((hall (A i).x).mp (idx i)).unique (mem_orbit_self _) he)
  · intro i
    obtain ⟨d,hd,hz⟩ := coeff i
    let _ := (A i).space
    let _ := (A i).borel
    obtain ⟨m,hb,hm,ds,hh,hr,hμ⟩ := (A i).compatible
    obtain ⟨_,D,hD,hinv,_,hs,hsq,ht⟩ :=
      splitOrbitIsolation T b n d hd (A i).x hz dg ds (A i).ν hμ
    have he : (A i).integral = D := by
      apply LinearMap.ext
      intro f
      exact (hD f).symm
    rw [he]
    exact ⟨hw i,idx i,hinv,hs,hsq,ht⟩

end Langlands.Endoscopy.SplitBC
