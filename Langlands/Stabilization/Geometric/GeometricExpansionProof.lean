import Langlands.Stabilization.Geometric.GeometricExpansion
import Langlands.Stabilization.Geometric.CoefficientRecursionProof
import Langlands.Stabilization.Geometric.ProperExpansionProof

/-! Summation and detection of the geometric coefficient families. -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {V : Finset (Place F)}
    {T : GeometricTests ζ V} {D : DistributionBasis ζ V T}

private theorem restrict_finsum {I : Type*} (a : I → ℂ) {S : Set I}
    (ha : ∀ i, a i ≠ 0 → i ∈ S) : (∑ᶠ i, a i) = ∑ᶠ i ∈ S, a i := by
  rw [finsum_mem_def]
  apply finsum_congr
  intro i
  by_cases hi : i ∈ S
  · rw [Set.indicator_of_mem hi]
  · rw [Set.indicator_of_notMem hi, not_ne_iff.mp (mt (ha i) hi)]

namespace DistributionBasis

variable {d e : D.Blocks}

private theorem finite_diff (hd : D.FiniteOnSupports d) (he : D.FiniteOnSupports e) :
    D.FiniteOnSupports (d - e) := by
  intro X hX
  apply ((hd X hX).union (he X hX)).subset
  rintro p ⟨hp, hx⟩
  by_cases h : d p = 0
  · exact Or.inr ⟨fun h' => hp (by simp [h, h']), hx⟩
  · exact Or.inl ⟨h, hx⟩

private theorem sum_diff (hd : D.FiniteOnSupports d) (he : D.FiniteOnSupports e)
    (f : T.space) : D.blockSum (d - e) f = D.blockSum d f - D.blockSum e f := by
  exact finsum_sub_distrib ((localization D).2.1 d hd f).1 ((localization D).2.1 e he f).1

private theorem sum_linear (hd : D.FiniteOnSupports d) : IsLinearMap ℂ (D.blockSum d) := by
  constructor
  · intro f g
    simp only [blockSum, map_add]
    exact finsum_add_distrib ((localization D).2.1 d hd f).1
      ((localization D).2.1 d hd g).1
  · intro a f
    simp only [blockSum, map_smul, smul_eq_mul, mul_finsum]

end DistributionBasis

namespace CoefficientFamilies

open DistributionBasis

variable (C : CoefficientFamilies.{u,v,w,r} D) (k : GeometricRange)

private def endBlocks : D.Blocks :=
  if G.toMultipleGroup.IsQuasiSplit then C.invariantBlocks k else C.properSum k

private def resBlocks : D.Blocks := C.invariantBlocks k - C.properSum k

private theorem input_finite (hs : C.FormSupport k) :
    D.FiniteOnSupports (C.invariantBlocks k) := by
  intro X hX
  apply (hs.1 X hX).subset
  rintro p ⟨hp, hx⟩
  exact ⟨fun h => hp (by simp [invariantBlocks, h]), hx⟩

private theorem proper_finite (hs : C.FormSupport k) :
    D.FiniteOnSupports (C.properSum k) :=
  (properExpansion C k hs.2.1 hs.2.2).2.1

private theorem end_finite (hs : C.FormSupport k) :
    D.FiniteOnSupports (C.endBlocks k) := by
  unfold endBlocks
  split
  · exact C.input_finite k hs
  · exact C.proper_finite k hs

private theorem res_finite (hs : C.FormSupport k) :
    D.FiniteOnSupports (C.resBlocks k) :=
  finite_diff (C.input_finite k hs) (C.proper_finite k hs)

private theorem end_equal :
    C.endoscopicForm k = D.blockSum (C.endBlocks k) := by
  funext f
  by_cases h : G.toMultipleGroup.IsQuasiSplit <;>
    simp [endoscopicForm, endBlocks, h, invariantForm]

private theorem res_equal (hs : C.FormSupport k) (h : G.toMultipleGroup.IsQuasiSplit) :
    C.residualForm k h = D.blockSum (C.resBlocks k) := by
  funext f
  exact (sum_diff (C.input_finite k hs) (C.proper_finite k hs) f).symm

private theorem end_repr (p : ζ.Part V) :
    (D.A p).repr (C.endBlocks k p) = C.endoscopicCoordinates k p := by
  by_cases h : G.toMultipleGroup.IsQuasiSplit
  · rw [((coefficientRecursion C).2.2.2.2.1 h k p).1]
    simp [endBlocks, h, invariantBlocks]
  · simp [endBlocks, h, endoscopicCoordinates, CoefficientFibre.endoscopicCoeff]

private theorem input_terms (f : T.space) :
    D.summand (C.invariantBlocks k) D.A f = C.invariantTerm k f := by
  funext γ
  simp [summand, invariantTerm, invariantBlocks, DistributionBasis.invariant]

private theorem end_terms (f : T.space) :
    D.summand (C.endBlocks k) D.A f = C.endoscopicTerm k f := by
  funext γ
  simp only [summand, end_repr, endoscopicTerm, DistributionBasis.invariant]

private theorem fixed_support (hs : C.FormSupport k) (f : T.space) :
    (Function.support (C.invariantTerm k f)).Finite ∧
    (Function.support (C.endoscopicTerm k f)).Finite ∧
    (Function.support (C.residualTerm k f)).Finite := by
  rw [← C.input_terms k, ← C.end_terms k]
  have ht := (localization D).2.1
  exact ⟨((ht _ (C.input_finite k hs) f).2 D.A).1,
    ((ht _ (C.end_finite k hs) f).2 D.A).1, ((ht _ (C.res_finite k hs) f).2 D.B).1⟩

private theorem matched (hs : C.FormSupport k) (hm : C.proper.Matches)
    (f : T.space) (g : ∀ e, (C.proper.aux e).tests.space)
    (hg : ∀ e, (C.proper.aux e).Match f (g e)) :
    C.endoscopicForm k f =
      (∑ᶠ e, ((C.proper.aux e).weight : ℂ) * C.lowerForm k e (g e)) +
        if h : G.toMultipleGroup.IsQuasiSplit then C.residualForm k h f else 0 := by
  rw [← (properExpansion C k hs.2.1 hs.2.2).2.2.2 hm f g hg]
  by_cases h : G.toMultipleGroup.IsQuasiSplit
  · rw [dite_eq_left h, endoscopicForm, ite_eq_left h, residualForm, add_sub_cancel]
  · rw [dite_eq_right h, endoscopicForm, ite_eq_right h, add_zero]

variable {E : Set D.Γ} {L : Set D.ΔE}

private theorem input_sum (hs : C.FormSupport k) (hc : C.Covers k E L) (f : T.space) :
    C.invariantForm k f = ∑ᶠ γ ∈ E, C.invariantTerm k f γ := by
  rw [invariantForm, (((localization D).2.1 _ (C.input_finite k hs) f).2 D.A).2,
    C.input_terms k]
  exact restrict_finsum _ fun γ h => hc.1 γ (left_ne_zero_of_mul h)

private theorem end_sum (hs : C.FormSupport k) (hc : C.Covers k E L) (f : T.space) :
    C.endoscopicForm k f = ∑ᶠ γ ∈ E, C.endoscopicTerm k f γ := by
  rw [C.end_equal k, (((localization D).2.1 _ (C.end_finite k hs) f).2 D.A).2,
    C.end_terms k]
  exact restrict_finsum _ fun γ h => hc.2.1 γ (left_ne_zero_of_mul h)

private theorem res_sum (hs : C.FormSupport k) (hc : C.Covers k E L)
    (h : G.toMultipleGroup.IsQuasiSplit) (f : T.space) :
    C.residualForm k h f = ∑ᶠ δ ∈ L, C.residualTerm k f δ := by
  rw [C.res_equal k hs, (((localization D).2.1 _ (C.res_finite k hs) f).2 D.B).2]
  exact restrict_finsum (C.residualTerm k f) fun δ hn => hc.2.2 h δ (left_ne_zero_of_mul hn)

open scoped CategoryTheory.MonObj in
private theorem outside_range (hw : k = orbital ∨ ζ.WeylConstant V)
    {p : ζ.Part V} (hp : ¬ k.allowed p) {f : T.space} (hf : f ∈ k.tests T) :
    Disjoint (T.support f) (ζ.locus V p) := by
  cases k with
  | orbital => exact (hp trivial).elim
  | elliptic =>
    replace hw := hw.resolve_left (by intro he; cases he)
    change G.AdmissibleSet V (T.support f) at hf
    by_contra h
    apply hp
    obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp h
    obtain ⟨s, hs, hsy⟩ := hy'
    obtain ⟨j, t, he, _⟩ := s.property
    have hn : s.val.Nonempty := by rw [he]; exact ⟨_, 1, 1, rfl⟩
    obtain ⟨x, hx⟩ := hn
    apply Admissible.mono hf
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨y, hy, (hw _ _ hs x hx y ⟨s, hs, hsy⟩).symm.trans (hw _ _ hs x hx z hz)⟩

private theorem forms_of_coeff (hs : C.FormSupport k) (hc : C.Covers k E L)
    (hw : k = orbital ∨ ζ.WeylConstant V) (ha : C.CoefficientsAgree k E) :
    C.FormsAgree k := by
  intro f hf
  rw [C.end_sum k hs hc, C.input_sum k hs hc]
  apply finsum_mem_congr rfl
  intro γ hγ
  unfold endoscopicTerm invariantTerm
  by_cases hp : k.allowed γ.1
  · rw [ha γ hγ hp]
  · have hz : D.invariant γ f = 0 :=
      (localization D).1 _ _ f (outside_range k hw hp hf)
    rw [hz, mul_zero, mul_zero]

private theorem stable_of_coeff (hs : C.FormSupport k) (hc : C.Covers k E L)
    (hw : k = orbital ∨ ζ.WeylConstant V) (h : G.toMultipleGroup.IsQuasiSplit)
    (hb : C.OffStableZero k L) : C.ResidualStable k h := by
  intro f hf hn
  rw [C.res_sum k hs hc]
  apply finsum_mem_eq_zero_of_forall_eq_zero
  intro δ hδ
  unfold residualTerm
  by_cases hp : k.allowed δ.1
  · by_cases hd : δ ∈ D.Δ
    · have hz : D.endoscopic δ f = 0 := LinearMap.mem_ker.mp (hd hn)
      rw [hz, mul_zero]
    · rw [hb δ hδ hp hd, zero_mul]
  · have hz : D.endoscopic δ f = 0 :=
      (localization D).1 _ _ f (outside_range k hw hp hf)
    rw [hz, mul_zero]

private theorem coeff_of_forms (hs : C.FormSupport k)
    (hw : ζ.WeylConstant V) (hv : D.LocalVariation k) (ha : C.FormsAgree k) :
    C.CoefficientsAgree k E := by
  have hd := C.end_finite k hs
  have he := C.input_finite k hs
  have hz := ((((localization D).2.2 hw).2.2 k hv _ (finite_diff hd he)).1).mp
  have hzero : ∀ p, k.allowed p → C.endBlocks k p = C.invariantBlocks k p := by
    intro p hp
    apply sub_eq_zero.mp
    apply hz _ p hp
    intro f hf
    rw [sum_diff hd he, ← C.end_equal k, ha f hf]
    exact sub_self _
  intro γ _ hp
  rw [← C.end_repr k, hzero γ.1 hp, invariantBlocks, LinearEquiv.apply_symm_apply]

private theorem coeff_of_stable (hs : C.FormSupport k)
    (hw : ζ.WeylConstant V) (hv : D.LocalVariation k) (hb : D.StableSpan)
    (h : G.toMultipleGroup.IsQuasiSplit) (ha : C.ResidualStable k h) :
    C.OffStableZero k L := by
  have hz := (((localization D).2.2 hw).2.2 k hv _ (C.res_finite k hs)).2 hb
  unfold ResidualStable at ha
  rw [C.res_equal k hs] at ha
  exact fun δ _ hp hn => hz.mp ha δ.1 hp δ.2 hn

private theorem criteria (hs : C.FormSupport k) (hc : C.Covers k E L)
    (hw : ζ.WeylConstant V) (hv : D.LocalVariation k) :
    (C.FormsAgree k ↔ C.CoefficientsAgree k E) ∧
    (D.StableSpan → ∀ h, C.ResidualStable k h ↔ C.OffStableZero k L) :=
  ⟨⟨C.coeff_of_forms k hs hw hv, C.forms_of_coeff k hs hc (.inr hw)⟩,
    fun hb h => ⟨C.coeff_of_stable k hs hw hv hb h, C.stable_of_coeff k hs hc (.inr hw) h⟩⟩

private theorem elliptic_cover (hi : C.EllipticInputs) :
    C.Covers elliptic C.ΓEell C.ΔEell := by
  obtain ⟨hsub, he⟩ := (coefficientRecursion C).2.2.2.2.2
  exact ⟨fun γ hn => hsub (hi.1 γ hn).1, (he hi).2, fun _ => (he hi).1⟩

private theorem elliptic_iff (hi : C.EllipticInputs) (hs : C.FormSupport elliptic)
    (hw : ζ.WeylConstant V) (hv : D.LocalVariation elliptic) (hb : D.StableSpan) :
    C.EllipticComparison ↔ C.FormsAgree elliptic ∧ ∀ h, C.ResidualStable elliptic h := by
  obtain ⟨hγ, hδ, _⟩ := (localization D).2.2 hw
  obtain ⟨ha, hr⟩ := C.criteria elliptic hs (C.elliptic_cover hi) hw hv
  rw [ha]
  constructor
  · intro he
    refine ⟨fun γ hmem hp => he.1 γ hmem ((hγ γ).mpr hp), fun h => (hr hb h).mpr ?_⟩
    exact fun δ hmem hp hn => he.2 h δ hmem ((hδ δ).mpr hp) (fun hd => hn hd.2)
  · rintro ⟨he, hs'⟩
    refine ⟨fun γ hmem hp => he γ hmem ((hγ γ).mp hp), ?_⟩
    exact fun h δ hmem hp hn =>
      (hr hb h).mp (hs' h) δ hmem ((hδ δ).mp hp) (fun hd => hn ⟨hmem, hd⟩)

end CoefficientFamilies

open DistributionBasis CoefficientFamilies

theorem geometricExpansion : GeometricExpansionStatement.{u,v,w,r} := by
  intro F _ _ G Z ζ V T D C
  refine ⟨?_, fun hi => ⟨C.elliptic_cover hi, C.elliptic_iff hi⟩⟩
  intro k hs
  refine ⟨sum_linear (C.input_finite k hs), ?_, ?_, C.fixed_support k hs,
    C.matched k hs, ?_⟩
  · rw [C.end_equal k]
    exact sum_linear (C.end_finite k hs)
  · intro h
    rw [C.res_equal k hs h]
    exact sum_linear (C.res_finite k hs)
  · intro E L hc
    exact ⟨C.input_sum k hs hc, C.end_sum k hs hc, C.res_sum k hs hc,
      fun hw => ⟨C.forms_of_coeff k hs hc hw, C.stable_of_coeff k hs hc hw⟩,
      C.criteria k hs hc⟩

end Langlands.Stabilization.Geometric
