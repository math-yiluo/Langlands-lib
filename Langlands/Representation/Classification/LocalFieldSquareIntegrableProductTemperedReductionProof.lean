import Langlands.Representation.Classification.LocalFieldSquareIntegrableProductTemperedReductionStatement
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.LeviDiscreteSeriesTemperedProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentOrderSupport
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly
import Langlands.AllFieldBZ.Representation.Classification.SupercuspidalTwistSupplement
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.LocalField.LocalUniformizer
import Langlands.Representation.IrreducibleLine

/-! # Jacquet's theorem from the segment and tempered induction theorems -/

noncomputable section

open CategoryTheory MeasureTheory
namespace Langlands.Classification
namespace JacquetProduct
open GeneralLinear AllFieldBZ.LocalFieldPackage.TopologicalData

section Supports
variable {K : AllFieldBZ.LocalFieldPackage} {T : K.TopologicalData}

private theorem support_subset_of_base_shift {Δ Δ' : T.Segment.{0, 0}} {k : ℕ}
    (hbase : Δ'.base = Δ.base.twist (k : ℝ))
    (hend : k + Δ'.length ≤ Δ.length) : Δ'.support ⊆ Δ.support := by
  rintro ρ ⟨i, hi, rfl⟩
  refine ⟨k + i, by omega, ?_⟩
  simp only [Segment.member, hbase, CuspidalDatum.twist_twist, Nat.cast_add]
  rw [add_comm]

/-- Segments in one integer twist string with equal midpoints have nested
supports. No injectivity or nonperiodicity of the twist action is needed. -/
private theorem support_nested_of_equal_midpoint {ρ : T.CuspidalDatum.{0, 0}}
    {Δ Δ' : T.Segment.{0, 0}} {a b : ℕ}
    (hbase : Δ.base = ρ.twist (a : ℝ))
    (hbase' : Δ'.base = ρ.twist (b : ℝ))
    (hmid : 2 * a + Δ.length = 2 * b + Δ'.length) :
    Δ.support ⊆ Δ'.support ∨ Δ'.support ⊆ Δ.support := by
  rcases le_total a b with hab | hba
  · right
    apply support_subset_of_base_shift (k := b - a)
    · rw [hbase, hbase', CuspidalDatum.twist_twist]
      congr 1
      exact_mod_cast (show b = b - a + a by omega)
    · omega
  · left
    apply support_subset_of_base_shift (k := a - b)
    · rw [hbase, hbase', CuspidalDatum.twist_twist]
      congr 1
      exact_mod_cast (show a = a - b + b by omega)
    · omega

/-- Equal midpoint positions in a common twist string contradict linkage. -/
private theorem not_isLinked_of_equal_midpoint {ρ : T.CuspidalDatum.{0, 0}}
    {Δ Δ' : T.Segment.{0, 0}} {a b : ℕ}
    (hbase : Δ.base = ρ.twist (a : ℝ))
    (hbase' : Δ'.base = ρ.twist (b : ℝ))
    (hmid : 2 * a + Δ.length = 2 * b + Δ'.length) : ¬ Δ.IsLinked Δ' := by
  intro h
  rcases support_nested_of_equal_midpoint hbase hbase' hmid with hsub | hsub
  · exact h.1 hsub
  · exact h.2.1 hsub

end Supports

/-- The logarithms of two unit-norm segment scalar actions determine the same
midpoint even when the segment lengths differ. -/
private theorem midpoint_eq_of_norm_identities {c t : ℝ} (hc : 0 < c)
    (ht : 0 < t) (ht1 : t < 1) {r m n a b : ℕ}
    (hr : 0 < r) (hm : 0 < m) (hn : 0 < n)
    (h₁ : c ^ m * t ^ ((r : ℝ) * m * ((a : ℝ) + ((m : ℝ) - 1) / 2)) = 1)
    (h₂ : c ^ n * t ^ ((r : ℝ) * n * ((b : ℝ) + ((n : ℝ) - 1) / 2)) = 1) :
    2 * a + m = 2 * b + n := by
  have hlog₁ := congrArg Real.log h₁
  have hlog₂ := congrArg Real.log h₂
  rw [Real.log_mul (pow_pos hc _).ne' (Real.rpow_pos_of_pos ht _).ne',
    Real.log_pow, Real.log_rpow ht, Real.log_one] at hlog₁ hlog₂
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hm' : (m : ℝ) * (Real.log c + r * ((a : ℝ) + ((m : ℝ) - 1) / 2) *
      Real.log t) = 0 := by nlinarith [hlog₁]
  have hn' : (n : ℝ) * (Real.log c + r * ((b : ℝ) + ((n : ℝ) - 1) / 2) *
      Real.log t) = 0 := by nlinarith [hlog₂]
  have hmean₁ := (mul_eq_zero.mp hm').resolve_left hm0
  have hmean₂ := (mul_eq_zero.mp hn').resolve_left hn0
  have hdiff : ((r : ℝ) * (((a : ℝ) + ((m : ℝ) - 1) / 2) -
      ((b : ℝ) + ((n : ℝ) - 1) / 2))) * Real.log t = 0 := by
    nlinarith [hmean₁, hmean₂]
  have hlogne : Real.log t ≠ 0 := (Real.log_neg ht ht1).ne
  have hdiff' := (mul_eq_zero.mp hdiff).resolve_right hlogne
  have hmean := (mul_eq_zero.mp hdiff').resolve_left hr0
  have heq : (2 : ℝ) * a + m = 2 * b + n := by linarith
  exact_mod_cast heq

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private abbrev dataOf (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] : (AllFieldBZ.LocalFieldPackage.ofField K).TopologicalData :=
  LocalFieldData.ofInstances K

/-- Any prescribed scalar character of a nonzero square-integrable
representation has norm one on actual scalar matrices. -/
private theorem scalarCharacter_norm_eq_one {n : ℕ} {V : Type}
    [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (hi : π.IsIrreducible) (hs : JacquetLanglands.IsSquareIntegrable π)
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π scalar ω)
    (z : Fˣ) : ‖(ω z : ℂ)‖ = 1 := by
  let := JacquetLanglands.centralQuotientMeasurableSpace F n
  have := JacquetLanglands.centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := JacquetLanglands.exists_isHaarMeasure_centralQuotient F n
  obtain ⟨c, _⟩ := (hs μ).2
  let := hi
  have hn : Nontrivial V :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear n F)) π.asModule
  let := hn
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have heq : (ω z : ℂ) = (c.character (scalarToCenter z) : ℂ) := by
    apply smul_left_injective ℂ hv
    exact (hω z v).symm.trans (c.acts (scalarToCenter z) v)
  rw [heq, c.norm_eq_one]

section Unlinked
variable {K : AllFieldBZ.LocalFieldPackage} (T : K.TopologicalData)
open scoped NNReal
section Scalars
variable {n : ℕ} (B : BlockShape n)
/-- A scalar character of the inducing Levi representation on the constant block
scalars is the scalar character of its normalized parabolic induction. -/
private theorem hasScalarCharacter_normalizedParabolicInduced {V : Type} [AddCommGroup V]
    [Module ℂ V] {σ : Representation ℂ (B.Levi K.Carrier) V} {ω : K.Carrierˣ →* ℂˣ}
    (h : HasScalarCharacter σ (B.scalarLevi K.Carrier) ω) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    HasScalarCharacter (T.normalizedParabolicInduced B σ)
      GeneralLinear.scalar ω := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro a f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hx : x * GeneralLinear.scalar a =
      ((B.scalarParabolic K.Carrier a : B.parabolic K.Carrier) : GeneralLinear n K.Carrier) *
        x := by
    rw [B.coe_scalarParabolic]
    exact (Matrix.GeneralLinearGroup.scalar_commute a x).symm
  change Induction.eval (B.parabolic K.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection K.Carrier))) f
      (x * GeneralLinear.scalar a) =
    (ω a : ℂ) • Induction.eval (B.parabolic K.Carrier)
      (twist (T.parabolicHalfModulus B) (σ.comp (B.leviProjection K.Carrier))) f x
  rw [hx, T.normalizedParabolicInduced_covariant B σ f, B.leviProjection_scalarParabolic,
    show T.leviModulus B (B.scalarLevi K.Carrier a) = 1 from T.leviModulus_scalar B a,
    Units.val_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, one_smul]
  exact h a _

/-- If each block factor `σ i` has scalar character `c i`, then
`i(σ_1, …, σ_r)` has scalar character `∏ i, c i`. -/
private theorem productScalars {V : Fin B.length → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) K.Carrier) (V i)}
    {c : Fin B.length → (K.Carrierˣ →* ℂˣ)}
    (h : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (c i)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    HasScalarCharacter (T.normalizedProductInduced B σ)
      GeneralLinear.scalar (∏ i, c i) :=
  hasScalarCharacter_normalizedParabolicInduced T B
    (GeneralLinear.BlockShape.hasScalarCharacter_blockTensor h)

private theorem productScalarsObj :
    letI := T.topology
    ∀ (A : ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) K.Carrier))
    (c : Fin B.length → (K.Carrierˣ →* ℂˣ)),
    (∀ i, HasScalarCharacter (A i).representation scalar (c i)) →
    HasScalarCharacter ((T.normalizedProductInductionFunctor B).obj A).representation
      scalar (∏ i, c i) := by
  let := T.topology
  intro A c h
  exact productScalars T B (σ := fun i => (A i).representation) (c := c) h

end Scalars


private def UnitScalars {k : Type} [Field k] {n : ℕ} {V : Type} [AddCommGroup V]
    [Module ℂ V] (π : Representation ℂ (GeneralLinear n k) V) : Prop :=
  ∀ ω : kˣ →* ℂˣ, HasScalarCharacter π scalar ω → ∀ z : kˣ, ‖(ω z : ℂ)‖ = 1

set_option maxHeartbeats 800000 in
/-- The norm of the scalar action on a special representation is the product
of the norms of the actions on the successive cuspidal twists. -/
private theorem head_scalar_norm :
    letI := T.topology
    ∀ (Δ : T.Segment.{0,0})
    (A : SupercuspidalRep.{0,0} (F := K.Carrier) (n := Δ.rank))
    (_hA : Δ.base.IsRepresentedBy A) (ω : K.Carrierˣ →* ℂˣ)
    (_hω : HasScalarCharacter A.obj.representation scalar ω)
    (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree K.Carrier))
    (_hh : T.IsSegmentHead Δ π) (_hs : UnitScalars π.representation)
    (z : K.Carrierˣ), ‖(ω z : ℂ)‖ ^ Δ.length * T.normalizedAbs z ^
      ((Δ.rank : ℝ) * ((Δ.length : ℝ) * ((Δ.length : ℝ) - 1) / 2)) = 1 := by
  let := T.topology
  intro Δ A hA ω hω π hh hs z
  let c : Fin Δ.length → (K.Carrierˣ →* ℂˣ) := fun i =>
    ω * (T.determinantPowerCharacter Δ.rank ((i : ℕ) : ℝ)).comp scalar
  have hc : HasScalarCharacter (T.segmentInduced Δ A).representation scalar (∏ i, c i) := by
    let B := T.cuspidalShape (fun i : Fin Δ.length => Δ.member i)
      (n := Δ.degree) (by simp [Segment.member, Nat.mul_comm])
    exact productScalarsObj T B (fun i => (T.segmentFactor Δ A i).obj) c
      (fun i => hasScalarCharacter_twist (T.determinantPowerCharacter Δ.rank ((i : ℕ) : ℝ)) hω)
  obtain ⟨A', hA', _, q, hq, -⟩ := hh
  let e := SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA hA')
  have hscalar := hc.of_surjective (q.comp e.toIntertwiningMap) (hq.comp e.surjective)
  have hnorm := hs _ hscalar z
  have h : ∀ i, ‖(c i z : ℂ)‖ = ‖(ω z : ℂ)‖ *
      T.normalizedAbs z ^ ((Δ.rank : ℝ) * ((i : ℕ) : ℝ)) := by
    intro i
    rw [show (c i z : ℂ) = (ω z : ℂ) *
      (T.determinantPowerCharacter Δ.rank ((i : ℕ) : ℝ) (scalar z) : ℂ) from rfl,
      norm_mul, T.norm_determinantPowerCharacter_scalar]
  rw [MonoidHom.finsetProd_apply, Units.coe_prod, norm_prod] at hnorm
  simp only [h, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.rpow_sum_of_pos (T.normalizedAbs_pos (Units.ne_zero z)),
    ← Finset.mul_sum, sum_fin_val_real] at hnorm
  exact hnorm

private theorem segmentHead_norm_identity :
    letI := T.topology
    ∀ (ρ : T.CuspidalDatum.{0, 0})
      (A : SupercuspidalRep.{0,0} (F := K.Carrier) (n := ρ.rank))
      (_hA : A.isoClass = ρ.cls) (ω : K.Carrierˣ →* ℂˣ)
      (_hω : HasScalarCharacter A.obj.representation scalar ω)
      (Δ : T.Segment.{0, 0}) (a : ℕ) (_hbase : Δ.base = ρ.twist (a : ℝ))
      (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree K.Carrier)),
      T.IsSegmentHead Δ π → UnitScalars π.representation →
      ∀ z : K.Carrierˣ,
        ‖(ω z : ℂ)‖ ^ Δ.length *
          T.normalizedAbs z ^
            ((ρ.rank : ℝ) * Δ.length * ((a : ℝ) + ((Δ.length : ℝ) - 1) / 2)) = 1 := by
  let := T.topology
  intro ρ A hA ω hω Δ a hbase π hh hs z
  obtain ⟨base, m, hm⟩ := Δ
  dsimp only at hbase
  subst base
  let Aa := SupercuspidalRep.twist (T.determinantPowerCharacter ρ.rank a)
    (T.isOpen_ker_determinantPowerCharacter ρ.rank a)
    (T.ker_determinant_le_ker_determinantPowerCharacter ρ.rank a) A
  let ωa := ω * (T.determinantPowerCharacter ρ.rank a).comp scalar
  have hAa : (ρ.twist (a : ℝ)).IsRepresentedBy Aa := by
    change Aa.isoClass = T.supercuspidalClassRealPowerTwist ρ.rank a ρ.cls
    rw [← hA]
    rfl
  have hωa : HasScalarCharacter Aa.obj.representation scalar ωa := by
    intro w v
    change A.obj at v
    change (T.determinantPowerCharacter ρ.rank a (scalar w) : ℂ) •
      A.obj.representation (scalar w) v =
      ((ω w : ℂ) * (T.determinantPowerCharacter ρ.rank a (scalar w) : ℂ)) • v
    rw [hω w v]
    simp only [smul_smul, mul_comm]
  let Δa : T.Segment.{0, 0} := ⟨ρ.twist (a : ℝ), m, hm⟩
  have hnorm := head_scalar_norm T Δa Aa hAa ωa hωa π hh hs z
  change ‖(ωa z : ℂ)‖ ^ m * T.normalizedAbs z ^
    ((ρ.rank : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) / 2)) = 1 at hnorm
  have hωnorm : ‖(ωa z : ℂ)‖ =
      ‖(ω z : ℂ)‖ * T.normalizedAbs z ^ ((ρ.rank : ℝ) * a) := by
    change ‖((ω z : ℂ) *
      (T.determinantPowerCharacter ρ.rank a (scalar z) : ℂ))‖ = _
    rw [norm_mul, T.norm_determinantPowerCharacter_scalar]
  rw [hωnorm, mul_pow, mul_assoc,
    ← Real.rpow_mul_natCast (T.normalizedAbs_nonneg _),
    ← Real.rpow_add (T.normalizedAbs_pos (Units.ne_zero z))] at hnorm
  convert hnorm using 2
  congr 1
  ring

/-- Unitarity on scalars forces equal midpoints in any common segment. -/
private theorem unlinked :
    letI := T.topology
    ∀ (Δ Δ' : T.Segment.{0,0}) (π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree K.Carrier))
      (π' : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ'.degree K.Carrier)),
      T.IsSegmentHead Δ π → T.IsSegmentHead Δ' π' → UnitScalars π.representation →
        UnitScalars π'.representation → ¬ Δ.IsLinked Δ' := by
  let := T.topology
  intro Δ Δ' π π' hh hh' hs hs' hlinked
  obtain ⟨Γ, hΓ⟩ := hlinked.2.2
  have hbase : Δ.base ∈ Γ.support := by
    rw [hΓ]
    exact Or.inl Δ.base_mem_support
  have hbase' : Δ'.base ∈ Γ.support := by
    rw [hΓ]
    exact Or.inr Δ'.base_mem_support
  obtain ⟨a, _, ha⟩ := hbase
  obtain ⟨b, _, hb⟩ := hbase'
  have ha' : Δ.base = Γ.base.twist (a : ℝ) := ha.symm
  have hb' : Δ'.base = Γ.base.twist (b : ℝ) := hb.symm
  obtain ⟨A, hA⟩ := Quotient.exists_rep Γ.base.cls
  have := T.generalLinearTopologicalGroup Γ.rank
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ :=
    admissibleSchur_centralCharacter A.obj.representation A.property.2.1 A.property.1
  let ω : K.Carrierˣ →* ℂˣ := χ.comp scalarToCenter
  have hω : HasScalarCharacter A.obj.representation scalar ω := by
    intro z v
    exact hχ (scalarToCenter z) v
  let z := LocalFactor.LocalAbelian.uniformizerUnit T
  have hnorm := segmentHead_norm_identity T Γ.base A hA ω hω Δ a ha' π hh hs z
  have hnorm' := segmentHead_norm_identity T Γ.base A hA ω hω Δ' b hb' π' hh' hs' z
  have hc : 0 < ‖(ω z : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have ht : 0 < T.normalizedAbs z := T.normalizedAbs_pos (Units.ne_zero z)
  have ht1 : T.normalizedAbs z < 1 := by
    change T.normalizedAbs T.uniformizer < 1
    rw [T.normalizedAbs_uniformizer, zpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)
  have hmid := midpoint_eq_of_norm_identities hc ht ht1 Γ.rank_pos
    Δ.length_pos Δ'.length_pos hnorm hnorm'
  exact not_isLinked_of_equal_midpoint ha' hb' hmid hlinked

end Unlinked

section Assembly
variable {K : AllFieldBZ.LocalFieldPackage} (T : K.TopologicalData)

/-- The pullback along a rank equality in the classification theorem is
ordinary equality transport of the original smooth representation. -/
private theorem head_cast {a : ℕ} (Δ : T.Segment.{0,0}) (h : a = Δ.degree) :
    letI := T.topology
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear a K.Carrier))
      (π' : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree K.Carrier)),
      T.IsSegmentHead Δ π' → Nonempty (π.representation.Equiv (π'.representation.comp
        (GeneralLinear.reindex (finCongr h)).toMonoidHom)) → T.IsSegmentHead Δ (h ▸ π) := by
  let := T.topology
  subst a
  rintro π π' ⟨A, hA, hh⟩ he
  have hcomp : π'.representation.comp
      (GeneralLinear.reindex (finCongr (rfl : Δ.degree = Δ.degree))).toMonoidHom =
        π'.representation :=
    MonoidHom.ext fun g => congrArg π'.representation (Units.ext (Matrix.ext fun _ _ => rfl))
  rw [hcomp] at he
  exact ⟨A, hA, hh.of_targetEquiv he.some.symm⟩

private theorem scalars_cast {a b : ℕ} (h : a = b) :
    letI := T.topology
    ∀ (π : SmoothRep.{0,0,0} ℂ (GeneralLinear a K.Carrier)),
    UnitScalars π.representation → UnitScalars (h ▸ π).representation := by
  subst b
  exact fun _ hπ => hπ

/-- Keep the supplied blocks in their original order, changing only rank indices. -/
private def segmentDatum {n : ℕ} (B : BlockShape n)
    (σ : letI := T.topology; ∀ i,
      SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) K.Carrier))
    (Δ : Fin B.length → T.Segment.{0,0})
    (h : ∀ i, (Δ i).degree = B.size i) :
    T.SegmentProductDatum.{0,0} n where
  length := B.length
  segments := Δ
  degree_sum := (Finset.sum_congr rfl fun i _ => h i).trans B.sum_eq
  blocks i := (h i).symm ▸ σ i

/-- Equality of block sizes identifies the actual normalized induction functors. -/
private theorem segmentDatum_induced_iso {n : ℕ} (B : BlockShape n)
    (σ : letI := T.topology; ∀ i,
      SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) K.Carrier))
    (Δ : Fin B.length → T.Segment.{0,0})
    (h : ∀ i, (Δ i).degree = B.size i) :
    letI := T.topology
    Nonempty ((segmentDatum T B σ Δ h).induced ≅
      (T.normalizedProductInductionFunctor B).obj σ) := by
  let := T.topology
  rcases B with ⟨r, sizes, positive, sum_eq⟩
  dsimp at Δ h σ ⊢
  have hh : (fun i => (Δ i).degree) = sizes := funext h
  cases hh
  exact ⟨Iso.refl _⟩

set_option maxHeartbeats 1000000 in
/-- Assemble the segment argument and record the dimension of the empty product. -/
private theorem product_irreducible
    (hheads : AllFieldBZ.Classification.UnlinkedSegmentHeadProductIrreducibleStatement)
    {n : ℕ} (B : BlockShape n) :
    letI := T.topology
    ∀ (σ : ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) K.Carrier)),
      (∀ i, ∃ (Δ : T.Segment.{0,0}) (h : Δ.degree = B.size i),
        T.IsSegmentHead Δ (h.symm ▸ σ i)) →
      (∀ i, UnitScalars (σ i).representation) →
      let X := (T.normalizedProductInductionFunctor B).obj σ
      X.IsIrreducible ∧ (n = 0 → Module.finrank ℂ X = 1) := by
  classical
  let := T.topology
  intro σ ha hs
  choose Δ hdegree hhead using ha
  let d := segmentDatum T B σ Δ hdegree
  obtain ⟨e⟩ := segmentDatum_induced_iso T B σ Δ hdegree
  let f := SmoothRep.equivOfIso e
  have hu : ∀ i, UnitScalars (d.blocks i).representation :=
    fun i => scalars_cast T (hdegree i).symm _ (hs i)
  have hd : ∀ i, T.IsSegmentHead (d.segments i) (d.blocks i) := hhead
  have hi : d.induced.IsIrreducible ∧ (n = 0 → Module.finrank ℂ d.induced = 1) := by
    rcases Nat.eq_zero_or_pos n with hz | hn
    · subst n
      have h := AllFieldBZ.Classification.SegmentProductOrderedAssembly.finrank_zeroDatum d
      exact ⟨Representation.isIrreducible_of_complex_finrank_eq_one _ h, fun _ => h⟩
    · exact ⟨hheads K T n hn d hd (fun i j => unlinked T _ _ _ _ (hd i) (hd j) (hu i) (hu j)),
        fun h => (hn.ne' h).elim⟩
  exact ⟨(Weil.IsomorphismInvariance.irreducible_iff f).mp hi.1,
    fun h => f.toLinearEquiv.finrank_eq.symm.trans (hi.2 h)⟩

end Assembly

/-- In rank zero the group and the central quotient are singletons. -/
private theorem tempered_zero (π : SmoothRep.{0,0,0} ℂ (GeneralLinear 0 F))
    (hπ : Module.finrank ℂ π = 1) :
    let G := GeneralLinear 0 F
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
      IsTemperedModCenter π.representation μ := by
  let G := GeneralLinear 0 F
  let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  have : Subsingleton G := ⟨fun _ _ => Units.ext (Matrix.ext fun i => Fin.elim0 i)⟩
  have : Subsingleton (G ⧸ Subgroup.center G) := by
    refine ⟨fun x y => ?_⟩
    induction x using QuotientGroup.induction_on with | H x => ?_
    induction y using QuotientGroup.induction_on with | H y => ?_
    rw [Subsingleton.elim x y]
  have : Module.Finite ℂ π := Module.finite_of_finrank_eq_succ hπ
  dsimp only
  intro μ _
  let c : UnitaryCentralCharacter π.representation :=
    { character := 1
      isOpen_ker := by rw [MonoidHom.ker_one]; exact isOpen_univ
      norm_eq_one := fun _ => by simp
      acts := by
        intro z v
        rw [Subsingleton.elim (z : G) 1]
        simp }
  refine ⟨⟨π.isSmooth, fun _ => inferInstance⟩, c, fun ℓ v ε _ => ?_⟩
  have h : c.coefficientNorm ℓ v = fun _ => c.coefficientNorm ℓ v 1 :=
    funext fun _ => congrArg _ (Subsingleton.elim _ _)
  rw [h]
  exact memLp_const _

end JacquetProduct
open JacquetProduct

set_option maxHeartbeats 1000000 in
/-- Deduce Jacquet's theorem from the classification of discrete series,
nonlinkage for the segment heads and tempered induction. -/
theorem localFieldSquareIntegrableProductTemperedReduction :
    LocalFieldSquareIntegrableProductTemperedReductionStatement := by
  intro hclass hheads htemp F instF instV instT instN n B V _ _ σ
  dsimp only
  intro hσ
  let T := dataOf F
  let τ : ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) F) :=
    fun i => SmoothRep.of (σ i) (hσ i).2.isAdmissible.1
  have ha : ∀ i, ∃ (Δ : T.Segment.{0,0}) (h : Δ.degree = B.size i),
      T.IsSegmentHead Δ (h.symm ▸ τ i) := by
    intro i
    obtain ⟨Δ, h, π, hh, he⟩ := (hclass F).1 _ (B.positive i) _ (σ i)
      (hσ i).1 (hσ i).2.isEssentiallySquareIntegrable
    exact ⟨Δ, h.symm, head_cast T Δ h (τ i) π hh he⟩
  have hi := product_irreducible T hheads B τ ha
    (fun i => scalarCharacter_norm_eq_one (σ i) (hσ i).1 (hσ i).2)
  refine ⟨hi.1, ?_⟩
  rcases Nat.eq_zero_or_pos n with hz | hn
  · subst n
    exact @tempered_zero F instF instV instT instN ((T.normalizedProductInductionFunctor B).obj τ) (hi.2 rfl)
  · apply htemp F n hn B V σ
    intro i
    refine ⟨(hσ i).1, ?_⟩
    let := JacquetLanglands.centralQuotientMeasurableSpace F (B.size i)
    have := JacquetLanglands.centralQuotientBorelSpace F (B.size i)
    exact fun μ _ => isTemperedModCenter_of_squareIntegrable μ ((hσ i).2 μ)

end Langlands.Classification
