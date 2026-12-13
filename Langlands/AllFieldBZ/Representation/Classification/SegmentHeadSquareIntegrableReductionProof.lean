import Langlands.AllFieldBZ.Representation.CuspidalSupport.UniformJacquetVanishingProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadSquareIntegrableReductionStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsProof
import Langlands.AllFieldBZ.Representation.Classification.DivisibleBlockSegmentJacquetProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetTensorScalars
import Langlands.AllFieldBZ.Representation.Classification.SingletonSegmentSocle
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof

/-! # Segment heads from the endpoint criterion and ordered embeddings -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000

namespace Langlands.AllFieldBZ

open Langlands.GeneralLinear Langlands.Classification LocalFieldPackage.TopologicalData
open scoped NNReal

namespace LocalFieldPackage.TopologicalData

variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)
variable {n : ℕ} (B : GeneralLinear.BlockShape n)

/-- A scalar character of the inducing Levi representation on the constant block
scalars is the scalar character of its normalized parabolic induction. -/
private theorem hasScalarCharacter_normalizedParabolicInduced {V : Type} [AddCommGroup V]
    [Module ℂ V] {σ : Representation ℂ (B.Levi F.Carrier) V} {ω : F.Carrierˣ →* ℂˣ}
    (h : HasScalarCharacter σ (B.scalarLevi F.Carrier) ω) :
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
private theorem hasScalarCharacter_normalizedProductInduced {V : Fin B.length → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (V i)}
    {c : Fin B.length → (F.Carrierˣ →* ℂˣ)}
    (h : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (c i)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    HasScalarCharacter (T.normalizedProductInduced B σ)
      GeneralLinear.scalar (∏ i, c i) :=
  T.hasScalarCharacter_normalizedParabolicInduced B
    (GeneralLinear.BlockShape.hasScalarCharacter_blockTensor h)



/-- On the scalar matrix `a`, `|det|^s` on `GL_k` is `|a|^(k s)`. -/
private theorem coe_determinantPowerCharacter_scalar (k : ℕ) (s : ℝ) (a : F.Carrierˣ) :
    (T.determinantPowerCharacter k s (GeneralLinear.scalar a) : ℂ) =
      (((T.normalizedAbsUnits a : ℝ≥0) : ℝ) ^ ((k : ℝ) * s) : ℝ) := by
  rw [coe_realPowerCharacter, T.determinantNorm_scalar, Units.val_pow_eq_pow_val,
    NNReal.coe_pow, ← Real.rpow_natCast, ← Real.rpow_mul (T.normalizedAbsUnits a : ℝ≥0).coe_nonneg]

/-- Multiplying the characters `ω ⊗ ν^(e i)` on scalars, for exponents summing to
`m (m - 1) / 2`, gives `ω^m ⊗ ν^((m - 1) / 2)` on `GL_{mr}`. -/
private theorem prod_twistedScalarCharacter (ω : F.Carrierˣ →* ℂˣ) (r m : ℕ) (e : Fin m → ℝ)
    (he : ∑ i, e i = (m : ℝ) * ((m : ℝ) - 1) / 2) :
    ∏ i : Fin m, (ω * (T.determinantPowerCharacter r (e i)).comp GeneralLinear.scalar) =
      ω ^ m * (T.determinantPowerCharacter (m * r) (((m : ℝ) - 1) / 2)).comp
        GeneralLinear.scalar := by
  ext a
  have hpos : (0 : ℝ) < ((T.normalizedAbsUnits a : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (T.normalizedAbsUnits a).ne_zero)
  rw [MonoidHom.finsetProd_apply, Units.coe_prod, MonoidHom.mul_apply, Units.val_mul,
    MonoidHom.pow_apply, Units.val_pow_eq_pow_val, MonoidHom.comp_apply,
    coe_determinantPowerCharacter_scalar]
  simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.comp_apply,
    coe_determinantPowerCharacter_scalar]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Complex.ofReal_prod, ← Real.rpow_sum_of_pos hpos, ← Finset.mul_sum, he]
  congr 3
  push_cast
  ring

private def headCharacter (r m : ℕ) (ω : F.Carrierˣ →* ℂˣ) : F.Carrierˣ →* ℂˣ :=
  ω ^ m * (T.determinantPowerCharacter (m * r) (((m : ℝ) - 1) / 2)).comp GeneralLinear.scalar

private theorem head_scalar (Δ : Segment.{0,0} T) :
    letI := T.topology
    ∀ (A : SupercuspidalRep.{0,0} (F := F.Carrier) (n := Δ.rank)), Δ.base.IsRepresentedBy A →
    ∀ ω : F.Carrierˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ω →
    ∀ π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier), T.IsSegmentHead Δ π →
      HasScalarCharacter π.representation GeneralLinear.scalar (T.headCharacter Δ.rank Δ.length ω) := by
  let := T.topology
  intro A hA ω hω π hπ
  obtain ⟨A', hA', h⟩ := hπ
  obtain ⟨q, hq, _⟩ := (h.of_equiv
    (SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA))).2
  refine HasScalarCharacter.of_surjective ?_ q hq
  unfold headCharacter
  rw [← T.prod_twistedScalarCharacter ω Δ.rank Δ.length _
    (Langlands.Classification.sum_fin_val_real Δ.length)]
  exact T.hasScalarCharacter_normalizedProductInduced (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)
    (σ := fun i => (T.segmentFactor Δ A i).obj.representation)
    (fun i => Langlands.Classification.hasScalarCharacter_twist
      (T.determinantPowerCharacter Δ.rank ((i : ℕ) : ℝ)) hω)

private theorem headCharacter_root (r m : ℕ) (ω : F.Carrierˣ →* ℂˣ)
    (k : ℕ) (hk : 0 < k) (ζ : rootsOfUnity k F.Carrier) :
    T.headCharacter r m ω ζ = ω ζ ^ m := by
  have h : (T.normalizedAbsUnits ζ.val : ℝ≥0) ^ k = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, (mem_rootsOfUnity k _).mp ζ.property, map_one]
    rfl
  have he := (pow_left_inj₀ (show (0 : ℝ≥0) ≤ _ from bot_le) zero_le_one hk.ne').mp
    (h.trans (one_pow k).symm)
  apply Units.ext
  simp [headCharacter, he]

open Classification.SegmentFullJacquet (uniformizerAbs uniformizerAbs_pos uniformizerAbs_lt_one)

private def shiftedCharacter (r m k : ℕ) (ω : F.Carrierˣ →* ℂˣ) :=
  T.headCharacter r m (ω * (T.determinantPowerCharacter r (k : ℝ)).comp GeneralLinear.scalar)

private theorem shiftedCharacter_log (r m k : ℕ) (hr : 0 < r) (hm : 0 < m)
    (ω : F.Carrierˣ →* ℂˣ) :
    Real.log ‖(T.shiftedCharacter r m k ω (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ / ((m * r : ℕ) : ℝ) =
      Real.log ‖(ω (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ / r +
        ((k : ℝ) + ((m : ℝ) - 1) / 2) * Real.log (uniformizerAbs T) := by
  have hu := uniformizerAbs_pos T
  have hω : ‖(ω (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
  simp only [shiftedCharacter, headCharacter, MonoidHom.mul_apply, Units.val_mul,
    MonoidHom.comp_apply, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
    coe_determinantPowerCharacter_scalar, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Nat.cast_mul]
  change Real.log ((‖(ω (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ * |uniformizerAbs T ^ ((r : ℝ) * k)|) ^ m *
    |uniformizerAbs T ^ ((m : ℝ) * r * (((m : ℝ) - 1) / 2))|) / _ = _
  rw [abs_of_pos (Real.rpow_pos_of_pos hu _), abs_of_pos (Real.rpow_pos_of_pos hu _),
    Real.log_mul (pow_ne_zero _ (mul_ne_zero hω (Real.rpow_pos_of_pos hu _).ne'))
      (Real.rpow_pos_of_pos hu _).ne', Real.log_pow,
    Real.log_mul hω (Real.rpow_pos_of_pos hu _).ne', Real.log_rpow hu, Real.log_rpow hu]
  field_simp
  ring

private theorem subsegment_scalar (Δ Γ : Segment.{0,0} T) (k : ℕ)
    (hb : Γ.base = Δ.member k) {s : ℕ} (hs : Γ.degree = s) :
    letI := T.topology
    ∀ (A : SupercuspidalRep.{0,0} (F := F.Carrier) (n := Δ.rank)), Δ.base.IsRepresentedBy A →
    ∀ ω : F.Carrierˣ →* ℂˣ, HasScalarCharacter A.obj.representation GeneralLinear.scalar ω →
    ∀ π : SmoothRep.{0,0,0} ℂ (GeneralLinear s F.Carrier), T.IsSegmentHead Γ (hs.symm ▸ π) →
      HasScalarCharacter π.representation GeneralLinear.scalar
        (T.shiftedCharacter Δ.rank Γ.length k ω) := by
  let := T.topology
  subst s
  rcases Γ with ⟨b, m, hm⟩
  change b = _ at hb
  subst b
  intro A hA ω hω π hπ
  let A' := SupercuspidalRep.twist (T.determinantPowerCharacter Δ.rank (k : ℝ))
    (T.isOpen_ker_determinantPowerCharacter Δ.rank (k : ℝ))
    (T.ker_determinant_le_ker_determinantPowerCharacter Δ.rank (k : ℝ)) A
  have hA' : (Δ.member k).IsRepresentedBy A' :=
    congrArg (T.supercuspidalClassRealPowerTwist Δ.rank (k : ℝ)) hA
  exact T.head_scalar ⟨Δ.member k, m, hm⟩ A' hA' _
    (Langlands.Classification.hasScalarCharacter_twist
      (T.determinantPowerCharacter Δ.rank (k : ℝ)) hω) π hπ

private theorem tensor_scalar (σ : letI := T.topology
    ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) F.Carrier))
    (ω : Fin B.length → F.Carrierˣ →* ℂˣ)
    (hω : letI := T.topology
      ∀ i, HasScalarCharacter (σ i).representation GeneralLinear.scalar (ω i))
    (i : Fin B.length) (a : F.Carrierˣ) :
    letI := T.topology
    ∀ v, (FiniteTensor.externalSmoothObject σ).representation
      (B.blockScalarLevi F.Carrier (Pi.mulSingle i a)) v = (ω i a : ℂ) • v := by
  let := T.topology
  intro v
  have h := Langlands.SegmentFullJacquet.blockTensor_blockScalarLevi (B := B) hω
    (Pi.mulSingle i a) v
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.mulSingle_eq_of_ne hj])
    (by simp), Pi.mulSingle_eq_same] at h
  exact h

end LocalFieldPackage.TopologicalData

open Langlands.Classification.SegmentSocleJacquetReduction (nontrivial_of_isIrreducible)
open Classification.SegmentFullJacquet (uniformizerAbs uniformizerAbs_pos uniformizerAbs_lt_one)

private theorem endpoint_centers {m r : ℕ} (hr : 0 < r) (B : BlockShape (m * r))
    (hd : ∀ i, r ∣ B.size i) (i j : Fin B.length) (hi : i.val = 0)
    (hj : j.val + 1 = B.length) (hij : i < j) :
    let c := fun t => B.size t / r
    let k := fun t => m - (∑ u : Fin B.length with u < t, c u) - c t
    (k j : ℝ) + ((c j : ℝ) - 1) / 2 < (k i : ℝ) + ((c i : ℝ) - 1) / 2 := by
  intro c k
  have hs : ∑ t, c t = m := by
    apply Nat.eq_of_mul_eq_mul_right hr
    rw [Finset.sum_mul]
    refine Eq.trans ?_ B.sum_eq
    exact Finset.sum_congr rfl fun t _ => Nat.div_mul_cancel (hd t)
  have he : (Finset.univ.filter fun u => u < j) = Finset.univ.erase j := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    omega
  have hj0 : k j = 0 := by
    have hsum := Finset.sum_erase_add (Finset.univ : Finset (Fin B.length)) c (Finset.mem_univ j)
    rw [hs] at hsum
    dsimp [k]
    rw [he]
    omega
  have hi0 : k i = m - c i := by
    have h : (Finset.univ.filter fun u => u < i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro u _
      exact fun h => Nat.not_lt_zero _ (hi ▸ (show u.val < i.val from h))
    simp [k, h]
  have hle : c i + c j ≤ m := by
    rw [← hs, ← Finset.sum_erase_add _ c (Finset.mem_univ j)]
    exact Nat.add_le_add_right (Finset.single_le_sum (f := c) (fun _ _ => Nat.zero_le _)
      (Finset.mem_erase.mpr ⟨hij.ne, Finset.mem_univ _⟩)) _
  have hc : 0 < c j := Nat.div_pos (Nat.le_of_dvd (B.positive j) (hd j)) hr
  have hci : c j ≤ k i := by omega
  have hc' : (0 : ℝ) < c j := by exact_mod_cast hc
  have hci' : (c j : ℝ) ≤ k i := by exact_mod_cast hci
  rw [hj0, Nat.cast_zero]
  linarith [Nat.cast_nonneg (α := ℝ) (c i)]

variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData)

private theorem head_divisible (Δ : Segment.{0,0} T)
    (π : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) (C : BlockShape Δ.degree)
    (hn : letI := T.topology; Nontrivial ((T.normalizedJacquetFunctor C).obj π)) :
    ∀ j, Δ.rank ∣ C.size j := by
  let := T.topology
  intro j
  by_contra hdiv
  obtain ⟨A, _, _, f, hf, _⟩ := hπ
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let factors := T.segmentFactor Δ A
  let σ := FiniteTensor.externalSmoothObject (fun i => (factors i).obj)
  have hσ := (CuspidalSupport.glCuspidalTensor.{0,0} F T Δ.degree Δ.degree_pos B factors).2.2
  have hsub : SmoothRep.IsSubquotient π (T.segmentInduced Δ A) :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom f, hf⟩
  have hs : Subsingleton ((T.normalizedJacquetFunctor C).obj π) :=
    CuspidalSupport.uniformJacquetVanishing F T Δ.degree Δ.rank B C (fun _ => rfl)
      j hdiv σ hσ π hsub
  exact not_nontrivial_iff_subsingleton.mpr hs hn

private theorem head_irred (Δ : Segment.{0,0} T)
    (π : letI := T.topology; SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hπ : T.IsSegmentHead Δ π) : letI := T.topology; π.IsIrreducible := by
  obtain ⟨_, _, h⟩ := hπ
  exact h.1

private theorem head_square (hcrit : Classification.InductionEndpointCriterionStatement.{0,0} F T)
    (Δ : Segment.{0,0} T) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ π : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier), T.IsSegmentHead Δ π →
      JacquetLanglands.IsEssentiallySquareIntegrable π.representation := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro π hπ
  refine (hcrit _ Δ.degree_pos π (head_irred T Δ π hπ)).mpr ?_
  intro B σ ω _ hω hsub i j hi hj hij
  obtain ⟨hp, f, hf⟩ := hsub
  have hf0 : f ≠ 0 := by
    have := nontrivial_of_isIrreducible π.representation hp
    obtain ⟨v, hv⟩ := exists_ne (0 : π)
    intro h
    exact hv (hf (by rw [h]; rfl))
  let X := FiniteTensor.externalSmoothObject σ
  obtain ⟨g, hg⟩ := CuspidalSupport.exists_ne_zero_normalizedJacquet_hom T B
    (σ := X.representation) f hf0
  let J := (T.normalizedJacquetFunctor B).obj π
  change J.representation.IntertwiningMap X.representation at g
  obtain ⟨v, hv⟩ : ∃ v : J, g v ≠ 0 := by
    by_contra! h
    apply hg
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    exact h v
  have hn : Nontrivial J := ⟨v, 0, fun he => hv (by rw [he, map_zero])⟩
  have hd := head_divisible T Δ π hπ B hn
  obtain ⟨Γ, hdeg, τ, hΓ, ⟨e⟩⟩ :=
    (Classification.divisibleBlockSegmentJacquet F T Δ π B hd).2 hπ
  obtain ⟨A, hA, _⟩ := hπ
  obtain ⟨χ, hχ⟩ := Classification.SegmentFullJacquet.exists_hasScalarCharacter T A
  let c := fun t => B.size t / Δ.rank
  let k := fun t => Δ.length - (∑ u : Fin B.length with u < t, c u) - c t
  let ψ := fun t => T.shiftedCharacter Δ.rank (Γ t).length (k t) χ
  have hψ (t) : HasScalarCharacter (τ t).representation GeneralLinear.scalar (ψ t) :=
    T.subsegment_scalar Δ (Γ t) (k t) (hΓ t).2.1 (hdeg t) A hA χ hχ (τ t) (hΓ t).2.2
  have heq (t) (a : F.Carrierˣ) : (ω t a : ℂ) = (ψ t a : ℂ) := by
    let z := B.blockScalarLevi F.Carrier (Pi.mulSingle t a)
    have he : J.representation z v = (ψ t a : ℂ) • v := by
      apply e.injective
      rw [map_smul]
      refine (e.isIntertwining _ _ z v).trans ?_
      exact T.tensor_scalar B τ ψ hψ t a (e v)
    apply smul_left_injective ℂ hv
    refine (T.tensor_scalar B σ ω hω t a (g v)).symm.trans ?_
    refine (g.isIntertwining _ _ z v).symm.trans ?_
    rw [he, map_smul]
  have hlog (t : Fin B.length) :
      Real.log ‖(ω t (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ / B.size t =
        Real.log ‖(χ (Langlands.LocalFactor.LocalAbelian.uniformizerUnit T) : ℂ)‖ / Δ.rank +
          ((k t : ℝ) + ((c t : ℝ) - 1) / 2) * Real.log (uniformizerAbs T) := by
    have hc : 0 < c t := by simpa only [(hΓ t).1] using (Γ t).length_pos
    have hm : c t * Δ.rank = B.size t := Nat.div_mul_cancel (hd t)
    rw [heq, ← hm]
    dsimp only [ψ]
    rw [show (Γ t).length = c t from (hΓ t).1]
    exact T.shiftedCharacter_log Δ.rank (c t) (k t) Δ.rank_pos hc χ
  rw [hlog, hlog]
  exact add_lt_add_right (mul_lt_mul_of_neg_right
    (endpoint_centers Δ.rank_pos B hd i j hi hj hij)
    (Real.log_neg (uniformizerAbs_pos T) (uniformizerAbs_lt_one T))) _

private theorem single_equiv {n s : ℕ} (h : s = n)
    {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear n F.Carrier) V)
    (ρ : Representation ℂ (GeneralLinear s F.Carrier) W) (hρ : ρ.IsIrreducible)
    (hsub : IsIrreducibleSubrepresentation
      (ρ.comp (GeneralLinear.reindex (finCongr h)).symm.toMonoidHom) π) :
    Nonempty (π.Equiv (ρ.comp (GeneralLinear.reindex (finCongr h.symm)).toMonoidHom)) := by
  subst s
  rw [GeneralLinear.reindex_finCongr_rfl, MulEquiv.refl_symm] at hsub
  rw [GeneralLinear.reindex_finCongr_rfl]
  obtain ⟨hp, f, hf⟩ : IsIrreducibleSubrepresentation ρ π := hsub
  have := nontrivial_of_isIrreducible π hp
  have hf0 : f ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    intro hz
    exact hx (hf (by rw [hz]; rfl))
  exact ⟨f.ofBijective ⟨hf, (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf0⟩⟩

private theorem square_head (hcrit : Classification.InductionEndpointCriterionStatement.{0,0} F T)
    (hord : Classification.OrderedSpecialEmbeddingStatement.{0,0} F T) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (n : ℕ), 0 < n → ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
      (π : Representation ℂ (GeneralLinear n F.Carrier) W),
      π.IsIrreducible → JacquetLanglands.IsEssentiallySquareIntegrable π →
      ∃ (Δ : Segment.{0,0} T) (h : n = Δ.degree)
        (π' : SmoothRep.{0,0,0} ℂ (GeneralLinear Δ.degree F.Carrier)),
        T.IsSegmentHead Δ π' ∧ Nonempty (π.Equiv (π'.representation.comp
          (GeneralLinear.reindex (finCongr h)).toMonoidHom)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro n hn W _ _ π hp hs
  let P := SmoothRep.of π hs.isAdmissible.1
  obtain ⟨d, ω, hh, hω, ho, he⟩ := hord n hn P hp
  have hpos : 0 < d.length := by
    by_contra! h
    have : IsEmpty (Fin d.length) := ⟨fun i => (Nat.not_lt_of_ge h) (Nat.zero_le i.val |>.trans_lt i.isLt)⟩
    have hz : n = 0 := d.degree_sum.symm.trans (Finset.sum_of_isEmpty _)
    omega
  let i : Fin d.length := ⟨0, hpos⟩
  have hone : d.length = 1 := by
    by_contra h
    let j : Fin d.length := ⟨d.length - 1, by omega⟩
    have hij : i < j := by simp only [i, j, Fin.mk_lt_mk]; omega
    have hlt := (hcrit n hn P hp).mp hs d.shape d.blocks ω
      (fun t => head_irred T _ _ (hh t)) hω he i j rfl (show d.length - 1 + 1 = d.length by omega) hij
    exact (not_lt_of_ge (ho hij.le)) hlt
  have hsize := d.shape.singleBlock_size hone i
  refine ⟨d.segments i, hsize.symm, d.blocks i, hh i, ?_⟩
  let e := T.singleBlockNormalizedProductEquiv d.shape hone
    (fun j => (d.blocks j).representation) (fun j => (d.blocks j).isSmooth) i
  exact single_equiv (F := F) hsize π (d.blocks i).representation (head_irred T _ _ (hh i))
    (he.of_equiv e)

/-- The two embedding properties give the segment-head classification. -/
theorem segmentHeadSquareIntegrableReduction : SegmentHeadSquareIntegrableReductionStatement := by
  intro criterion ordered K _ _ _ _ T
  have hc := criterion (LocalFieldPackage.ofField K) T
  refine ⟨square_head T hc (ordered _ T), head_square T hc, ?_, ?_,
    Classification.segmentHeadExistence T⟩
  · intro Δ A hA ω hω π hπ
    exact ⟨_, T.head_scalar Δ A hA ω hω π hπ, T.headCharacter_root Δ.rank Δ.length ω⟩
  · intro Δ π π' h h'
    let := T.topology
    obtain ⟨A, hA, hp⟩ := h
    obtain ⟨B, hB, hq⟩ := h'
    obtain ⟨e⟩ := hp.nonempty_headEquiv
    obtain ⟨f⟩ := (hq.of_equiv
      (SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hB hA))).nonempty_headEquiv
    exact ⟨e.symm.trans f⟩

end Langlands.AllFieldBZ
