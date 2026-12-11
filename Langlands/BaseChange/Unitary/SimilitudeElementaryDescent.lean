import Langlands.BaseChange.Unitary.SimilitudeLeviBoundedness
import Langlands.LocalField.RingEquivTransport
import Langlands.LocalField.LocalFieldArithmetic

/-! # Labesse's descent for elementary parameters of similitude groups -/

noncomputable section

open Filter Topology
open Langlands.Shimura (CompactOpenLevel)

namespace Langlands.BaseChange.Unitary

/-- The powers of an element of order one converge to zero. -/
theorem tendsto_pow_of_ord_eq_one {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {π : F} (hπ : (LocalFieldData.ofInstances F).ord π = 1) :
    Tendsto (fun k : ℕ => π ^ k) atTop (𝓝 0) := by
  have h0 : π ≠ 0 := by
    rintro rfl
    rw [LocalFieldData.ord_zero] at hπ
    exact zero_ne_one hπ
  have hF : FML.ord F π = 1 := by
    rw [FML.ord_of_ne_zero F h0]
    exact congrArg (fun z : ℤ => (z : WithTop ℤ)) hπ
  apply (LocalField.valuation_lt_one_iff_tendsto_pow π).mp
  rw [← (ValuativeRel.valuation F).vlt_one_iff, ← FML.ord_lt_ord_iff F 1, FML.ord_one, hF]
  exact WithTop.coe_lt_coe.mpr zero_lt_one

/-- A continuous ring homomorphism preserves topological nilpotence. -/
theorem tendsto_map_pow {R R' : Type*} [Semiring R] [Semiring R'] [TopologicalSpace R]
    [TopologicalSpace R'] {f : R →+* R'} (hf : Continuous f) {x : R}
    (hx : Tendsto (fun k : ℕ => x ^ k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ => f x ^ k) atTop (𝓝 0) := by
  have h := hf.tendsto 0
  rw [map_zero] at h
  exact (h.comp hx).congr fun k => by simp

/-- An automorphism of finite order preserving a subgroup also preserves it under the
inverse. -/
theorem mulAut_inv_mem {G : Type*} [Group G] {σ : MulAut G} {l : ℕ} (hl : 0 < l)
    (hσl : σ ^ l = 1) {M : Subgroup G} (hσM : ∀ z ∈ M, σ z ∈ M) : ∀ z ∈ M, σ⁻¹ z ∈ M := by
  intro z hz
  have h : σ⁻¹ = σ ^ (l - 1) := by
    rw [eq_comm, ← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel hl, hσl]
  rw [h]
  exact mulAut_pow_mem σ hσM _ hz

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}

/-- A diagonal similitude whose diagonal entries are scalar powers of `π` is the scalar
diagonal matrix of those exponents. -/
theorem linearMatrix_eq_scalarDiagonal {π : Sˣ} {e : C.unitary.W → Fin n → ℤ} {g : C.G}
    (hg : g ∈ C.T) (hd : ∀ w i, C.linearMatrix g i i w = C.scalar ((π ^ e w i : Sˣ) : S) w) :
    C.linearMatrix g = C.uniformizerDiagonal π e := by
  apply Units.ext
  rw [scalarDiagonal_val]
  ext i j w
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, val_componentUnit_zpow]
    exact hd w i
  · rw [Matrix.diagonal_apply_ne _ hij]
    exact congrFun ((C.mem_T_iff g).mp hg hij) w

theorem PositiveElementaryParameter.linearMatrix_eq {π : Sˣ}
    (p : C.PositiveElementaryParameter π) :
    C.linearMatrix p.t.val = C.uniformizerDiagonal π p.weight :=
  linearMatrix_eq_scalarDiagonal p.t.property p.diagonal

theorem tendsto_scalar_pow {π : S} (hπ : Tendsto (fun k : ℕ => π ^ k) atTop (𝓝 0))
    (w : C.unitary.W) : Tendsto (fun k : ℕ => C.scalar π w ^ k) atTop (𝓝 0) :=
  tendsto_map_pow (f := (Pi.evalRingHom C.unitary.B w).comp C.scalar)
    ((continuous_apply w).comp C.scalar_closedEmbedding.continuous) hπ

end SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}

namespace SimilitudeElementaryParameter

variable (p : SimilitudeElementaryParameter D)

/-- The exponents of the base cocharacter read in the factors of the scalar extension. -/
def extendedWeight : D.upper.unitary.W → Fin n → ℤ :=
  fun w i => p.base.weight (D.componentSource w) i

theorem extendedWeight_eq_iff (w : D.upper.unitary.W) (i j : Fin n) :
    p.extendedWeight w i = p.extendedWeight w j ↔
      (p.upper.shape.blocks w).coordinateBlock i =
        (p.upper.shape.blocks w).coordinateBlock j := by
  rw [p.blocks_eq]
  exact p.base.weight_eq_iff _ i j

theorem tendsto_base (w : D.base.unitary.W) :
    Tendsto (fun k : ℕ => D.base.scalar (p.uniformizer : F) w ^ k) atTop (𝓝 0) :=
  SimilitudeModel.tendsto_scalar_pow (tendsto_pow_of_ord_eq_one p.ord_uniformizer) w

theorem tendsto_upper (w : D.upper.unitary.W) :
    Tendsto (fun k : ℕ => D.upper.scalar
      ((Units.map (algebraMap F D.extension.L) p.uniformizer : D.extension.Lˣ) :
        D.extension.L) w ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => D.coefficientExtend (D.base.scalar (p.uniformizer : F)) ^ k)
      atTop (𝓝 0) :=
    tendsto_map_pow (f := D.coefficientExtend.comp D.base.scalar)
      (D.coefficientExtend_closed.continuous.comp D.base.scalar_closedEmbedding.continuous)
      (tendsto_pow_of_ord_eq_one p.ord_uniformizer)
  rw [D.coefficientExtend_scalar] at h
  exact tendsto_map_pow (f := Pi.evalRingHom D.upper.unitary.B w) (continuous_apply w) h

/-- The base change of the base cocharacter is the scalar diagonal element of the extended
exponents. -/
theorem linearMatrix_baseChange :
    D.upper.linearMatrix (D.baseChange p.base.t.val) =
      D.upper.uniformizerDiagonal (Units.map (algebraMap F D.extension.L) p.uniformizer)
        p.extendedWeight := by
  apply SimilitudeModel.linearMatrix_eq_scalarDiagonal
  · refine (D.upper.mem_T_iff _).mpr fun i j hij => ?_
    change D.coefficientExtend (D.base.linearMatrix p.base.t.val i j) = 0
    rw [(D.base.mem_T_iff _).mp p.base.t.property hij, map_zero]
  · intro w i
    change D.coefficientExtend (D.base.linearMatrix p.base.t.val i i) w = _
    rw [D.coefficientExtend_apply, p.base.diagonal,
      ← D.coefficientExtend_apply (D.base.scalar
        ((p.uniformizer ^ p.base.weight (D.componentSource w) i : Fˣ) : F)) w,
      D.coefficientExtend_scalar, extendedWeight, ← map_zpow]
    rfl

theorem boundedConjugates_base : BoundedConjugatesInLevi p.leviF p.base.t.val :=
  SimilitudeModel.boundedConjugatesInLevi_of_scalarDiagonal p.base.shape p.tendsto_base
    (fun w i j => (p.base.weight_eq_iff w i j).mp) p.base.linearMatrix_eq

theorem commute_base : ∀ z ∈ p.leviF, z * p.base.t.val = p.base.t.val * z :=
  SimilitudeModel.commute_of_scalarDiagonal p.base.shape
    (fun w i j => (p.base.weight_eq_iff w i j).mpr) p.base.linearMatrix_eq

theorem commute_upper : ∀ z ∈ p.leviL, z * p.upper.t.val = p.upper.t.val * z :=
  SimilitudeModel.commute_of_scalarDiagonal p.upper.shape
    (fun w i j => (p.upper.weight_eq_iff w i j).mpr) p.upper.linearMatrix_eq

theorem boundedConjugates_baseChange :
    BoundedConjugatesInLevi p.leviL (D.baseChange p.base.t.val) :=
  SimilitudeModel.boundedConjugatesInLevi_of_scalarDiagonal p.upper.shape p.tendsto_upper
    (fun w i j => (p.extendedWeight_eq_iff w i j).mp) p.linearMatrix_baseChange

theorem commute_baseChange :
    ∀ z ∈ p.leviL, z * D.baseChange p.base.t.val = D.baseChange p.base.t.val * z :=
  SimilitudeModel.commute_of_scalarDiagonal p.upper.shape
    (fun w i j => (p.extendedWeight_eq_iff w i j).mpr) p.linearMatrix_baseChange

/-- Labesse's Lemma 1 for the ordinary elementary set. -/
theorem leviDescent_base (KF : CompactOpenLevel D.base.G) :
    LeviDescent (MonoidHom.id D.base.G) KF.subgroup p.leviF p.base.t.val := by
  refine leviDescent_id_of_bounded ?_ p.commute_base p.boundedConjugates_base
  rw [Subgroup.coe_inf]
  exact KF.isCompact.inter_right (D.base.isClosed_standardLevi _)

end SimilitudeElementaryParameter

namespace ElementaryLeviLevel

variable {p : SimilitudeElementaryParameter D}
  {KF : CompactOpenLevel D.base.G} {KL : CompactOpenLevel D.upper.G}
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]

theorem action_mem_leviL (L : ElementaryLeviLevel (A := A) p KF KL) : ∀ z ∈ p.leviL, D.action z ∈ p.leviL := by
  intro z hz
  obtain ⟨x, hx, -⟩ := L.action ⟨z, hz⟩
  rw [← hx]
  exact x.property

theorem action_mem_inf (L : ElementaryLeviLevel (A := A) p KF KL) :
    ∀ z ∈ KL.subgroup ⊓ p.leviL, D.action z ∈ KL.subgroup ⊓ p.leviL := by
  intro z hz
  obtain ⟨hzK, hzM⟩ := Subgroup.mem_inf.mp hz
  obtain ⟨x, hx, hθ⟩ := L.action ⟨z, hzM⟩
  have hmK : (⟨z, hzM⟩ : p.leviL) ∈ KL.subgroup.comap p.leviL.subtype := hzK
  rw [← L.upper_level] at hmK
  have hxK : x ∈ KL.subgroup.comap p.leviL.subtype := by
    rw [← L.upper_level]
    change L.fixedL x ∈ L.level.KE
    rw [hθ]
    exact L.level.theta_mem_KE L.twist _ hmK
  rw [← hx]
  exact Subgroup.mem_inf.mpr ⟨hxK, x.property⟩

/-- Labesse's Lemma 2 for the twisted elementary set. -/
theorem leviDescent_upper (L : ElementaryLeviLevel (A := A) p KF KL) :
    LeviDescent D.action.toMonoidHom KL.subgroup p.leviL p.upper.t.val := by
  have hσM := L.action_mem_leviL
  have hσM' := mulAut_inv_mem D.cyclic.pos D.action_period hσM
  refine leviDescent_of_orderedNorm D.action D.action_period L.action_mem_inf hσM hσM'
    p.commute_upper ?_
  change LeviDescent (MonoidHom.id D.upper.G) KL.subgroup p.leviL (D.norm p.upper.t.val)
  rw [p.norm_eq]
  refine leviDescent_id_of_bounded ?_ p.commute_baseChange p.boundedConjugates_baseChange
  rw [Subgroup.coe_inf]
  exact KL.isCompact.inter_right (D.upper.isClosed_standardLevi _)

end ElementaryLeviLevel

end Langlands.BaseChange.Unitary
