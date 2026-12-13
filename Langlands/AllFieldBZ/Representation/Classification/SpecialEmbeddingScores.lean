import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalTwistSupplement
import Langlands.AllField.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! Central characters and the mean of the descending word of a special representation. -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AllFieldBZ.Classification.SpecialEmbedding

open Langlands.GeneralLinear
open Langlands.Classification (HasScalarCharacter hasScalarCharacter_twist)
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)
open LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Classification.SegmentFullJacquet

universe uF uV
variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

private theorem exists_char (ρ : CuspidalDatum.{uV,uF} T) :
    letI := T.topology
    ∃ ω : F.Carrierˣ →* ℂˣ, ∀ A : SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := ρ.rank),
      ρ.IsRepresentedBy A → HasScalarCharacter A.obj.representation GeneralLinear.scalar ω := by
  let := T.topology
  obtain ⟨A,hA⟩ := Quotient.exists_rep ρ.cls
  obtain ⟨ω,hω⟩ := exists_hasScalarCharacter T A
  refine ⟨ω, fun B hB => ?_⟩
  obtain ⟨e⟩ := (SupercuspidalRep.isoClass_eq_iff B A).mp (hB.trans hA.symm)
  let f := SmoothRep.equivOfIso ((supercuspidalProperty (F := F.Carrier) (n := ρ.rank)).ι.mapIso e)
  exact hω.of_injective f.toIntertwiningMap f.injective

def charOf (ρ : CuspidalDatum.{uV,uF} T) : F.Carrierˣ →* ℂˣ := (exists_char ρ).choose

def score (ρ : CuspidalDatum.{uV,uF} T) : ℝ :=
  Real.log ‖(charOf ρ (uniformizerUnit T) : ℂ)‖ / ρ.rank

def down (Δ : Segment.{uV,uF} T) (i : Fin Δ.length) := Δ.member i.rev

def mean (Δ : Segment.{uV,uF} T) : ℝ :=
  score Δ.base + ((Δ.length : ℝ) - 1) / 2 * Real.log (uniformizerAbs T)

theorem score_member (Δ : Segment.{uV,uF} T) (i : Fin Δ.length) :
    score (Δ.member i) = score Δ.base + (i : ℝ) * Real.log (uniformizerAbs T) := by
  let := T.topology
  obtain ⟨A,ha⟩ := Quotient.exists_rep Δ.base.cls
  have hA : Δ.base.IsRepresentedBy A := ha
  let B := T.segmentFactor Δ A i
  let χ := T.determinantPowerCharacter Δ.rank (i : ℝ)
  have h := (exists_char (Δ.member i)).choose_spec B (T.segmentFactor_isRepresentedBy Δ hA i)
  have h' : HasScalarCharacter B.obj.representation GeneralLinear.scalar
      (charOf Δ.base * χ.comp GeneralLinear.scalar) :=
    hasScalarCharacter_twist χ ((exists_char Δ.base).choose_spec A hA)
  have : Nontrivial B.obj := by
    have := B.property.1
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    have : Subsingleton (Submodule ℂ B.obj) := (Submodule.subsingleton_iff ℂ).mpr hV
    exact (bot_ne_top : (⊥ : Subrepresentation B.obj.representation) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨v,hv⟩ := exists_ne (0 : B.obj)
  have he : (charOf (Δ.member i) (uniformizerUnit T) : ℂ) =
      ((charOf Δ.base * χ.comp GeneralLinear.scalar) (uniformizerUnit T) : ℂ) :=
    smul_left_injective ℂ hv ((h _ v).symm.trans (h' _ v))
  unfold score
  rw [he, MonoidHom.mul_apply, Units.val_mul, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr (Units.ne_zero _)) (norm_ne_zero_iff.mpr (Units.ne_zero _)),
    MonoidHom.comp_apply, show χ = _ from rfl, T.norm_determinantPowerCharacter_scalar,
    show LocalFieldData.normalizedAbs T ↑(uniformizerUnit T) = uniformizerAbs T from rfl,
    Real.log_rpow (uniformizerAbs_pos T)]
  change (_ + (Δ.rank : ℝ) * _ * _) / (Δ.rank : ℝ) = _ / (Δ.rank : ℝ) + _
  have hr : (Δ.rank : ℝ) ≠ 0 := by exact_mod_cast Δ.rank_pos.ne'
  field_simp

theorem score_down (Δ : Segment.{uV,uF} T) : StrictMono (fun i => score (down Δ i)) := by
  intro i j hij
  simp only [down, score_member]
  exact add_lt_add_right (mul_lt_mul_of_neg_right (by exact_mod_cast Fin.rev_lt_rev.mpr hij)
    (Real.log_neg (uniformizerAbs_pos T) (uniformizerAbs_lt_one T))) _

theorem sum_down (Δ : Segment.{uV,uF} T) :
    ∑ i, score (down Δ i) = (Δ.length : ℝ) * mean Δ := by
  simp only [down, score_member, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, mean]
  change _ + (∑ i : Fin Δ.length, ((Fin.revPerm i : ℕ) : ℝ)) * _ = _
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin Δ.length => ((i : ℕ) : ℝ)),
    Langlands.Classification.sum_fin_val_real]
  ring

section
open scoped NNReal
variable (T)
variable {n : ℕ} (B : GeneralLinear.BlockShape n)

/-- A scalar character of the inducing Levi representation on the constant block
scalars is the scalar character of its normalized parabolic induction. -/
private theorem hasScalarCharacter_normalizedParabolicInduced {V : Type uV} [AddCommGroup V]
    [Module ℂ V] {σ : Representation ℂ (B.Levi F.Carrier) V} {ω : F.Carrierˣ →* ℂˣ}
    (h : Classification.HasScalarCharacter σ (B.scalarLevi F.Carrier) ω) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    Classification.HasScalarCharacter (T.normalizedParabolicInduced B σ)
      GeneralLinear.scalar ω := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro a f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx : x * GeneralLinear.scalar a =
      ((B.scalarParabolic F.Carrier a : B.parabolic F.Carrier) : GeneralLinear n F.Carrier) *
        x := by
    rw [B.coe_scalarParabolic]
    exact (Matrix.GeneralLinearGroup.scalar_commute a x).symm
  change Induction.eval (B.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))) f
      (x * GeneralLinear.scalar a) =
    (ω a : ℂ) • Induction.eval (B.parabolic F.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection F.Carrier))) f x
  rw [hx, T.normalizedParabolicInduced_covariant B σ f, B.leviProjection_scalarParabolic,
    show T.leviModulus B (B.scalarLevi F.Carrier a) = 1 from T.leviModulus_scalar B a,
    Units.val_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, one_smul]
  exact h a _

/-- If each block factor `σ i` has scalar character `c i`, then
`i(σ_1, …, σ_r)` has scalar character `∏ i, c i`. -/
private theorem hasScalarCharacter_normalizedProductInduced {V : Fin B.length → Type uV}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)}
    {c : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (h : ∀ i, Classification.HasScalarCharacter (σ i) GeneralLinear.scalar (c i)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    Classification.HasScalarCharacter (T.normalizedProductInduced B σ)
      GeneralLinear.scalar (∏ i, c i) :=
  hasScalarCharacter_normalizedParabolicInduced T B
    (GeneralLinear.BlockShape.hasScalarCharacter_blockTensor h)

end

private theorem mean_char (Δ : Segment.{uV,uF} T) :
    Real.log ‖((∏ i : Fin Δ.length, charOf (Δ.member i)) (uniformizerUnit T) : ℂ)‖ /
      Δ.degree = mean Δ := by
  let c := fun i : Fin Δ.length => charOf (Δ.member i)
  rw [MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod,
    Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (Units.ne_zero _))]
  have hr : (Δ.rank : ℝ) ≠ 0 := by exact_mod_cast Δ.rank_pos.ne'
  have hm : (Δ.length : ℝ) ≠ 0 := by exact_mod_cast Δ.length_pos.ne'
  have hs := sum_down Δ
  unfold down at hs
  change (∑ i : Fin Δ.length, score (Δ.member (Fin.revPerm i))) = _ at hs
  rw [Equiv.sum_comp Fin.revPerm (fun i : Fin Δ.length => score (Δ.member i))] at hs
  change (∑ i, Real.log ‖(c i (uniformizerUnit T) : ℂ)‖ / (Δ.rank : ℝ)) = _ at hs
  rw [← Finset.sum_div] at hs
  rw [Segment.degree, Nat.cast_mul, div_eq_iff (mul_ne_zero hm hr)]
  rw [(div_eq_iff hr).mp hs]
  ring

theorem head_char (Δ : Segment.{uV,uF} T)
    (P : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hP : T.IsSegmentHead Δ P) :
    letI := T.topology
    ∃ ω : F.Carrierˣ →* ℂˣ, HasScalarCharacter P.representation GeneralLinear.scalar ω ∧
      Real.log ‖(ω (uniformizerUnit T) : ℂ)‖ / Δ.degree = mean Δ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup Δ.degree
  let A := hP.choose
  have ha := hP.choose_spec.1
  let c := fun i : Fin Δ.length => charOf (Δ.member i)
  let B := T.cuspidalShape (fun i : Fin Δ.length => Δ.member i) (n := Δ.degree) (by simp [Segment.member, Nat.mul_comm])
  have h : HasScalarCharacter (T.segmentInduced Δ A).representation GeneralLinear.scalar
      (∏ i, c i) :=
    hasScalarCharacter_normalizedProductInduced T B
      (V := fun i => (T.segmentFactor Δ A i).obj)
      (σ := fun i => (T.segmentFactor Δ A i).obj.representation) (c := c)
      (fun i => (exists_char (Δ.member i)).choose_spec _ (T.segmentFactor_isRepresentedBy Δ ha i))
  obtain ⟨q,hq,_⟩ := hP.choose_spec.2.2
  exact ⟨_,h.of_surjective q hq,mean_char Δ⟩

end Langlands.AllFieldBZ.Classification.SpecialEmbedding
