import Langlands.AllFieldBZ.Representation.Classification.EndpointEigen
import Langlands.AllFieldBZ.Representation.Classification.EndpointCells

/-! # Block characters and the strict spectral bound

The endpoint inequality for two blocks and the unit norm of the total central
character place the first character strictly inside the unit circle. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint
open Langlands.GeneralLinear
open scoped TensorProduct NNReal
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSubrepresentation)
open Langlands.CuspidalSupport.QuasicuspidalEmbedding (nontrivial_of_isIrreducible)
open ProductLeviChamber (twoBlock)

universe uF uV uW
variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData) {n : ℕ}
  {V : Type (max uF uV)} [AddCommGroup V] [Module ℂ V]

/-- The order on the two endpoint exponents, expressed via norms. -/
def Condition (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) : Prop :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  ∀ (B : BlockShape n)
    (σ : ∀ i, SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (ω : Fin B.length → F.Carrierˣ →* ℂˣ),
    (∀ i, (σ i).IsIrreducible) →
    (∀ i, HasScalarCharacter (σ i).representation GeneralLinear.scalar (ω i)) →
    IsIrreducibleSubrepresentation
      (T.normalizedProductInduced B (fun i => (σ i).representation)) ρ →
    ∀ i j : Fin B.length, i.val = 0 → j.val + 1 = B.length → i < j →
      Real.log ‖(ω i (uniformizerUnit T) : ℂ)‖ / B.size i <
        Real.log ‖(ω j (uniformizerUnit T) : ℂ)‖ / B.size j

variable (B : BlockShape n)
  {W : Fin B.length → Type (max uF uV)} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (W i)}
  {ω : Fin B.length → F.Carrierˣ →* ℂˣ}
  {ρ : Representation ℂ (GeneralLinear n F.Carrier) V}

theorem tensor_scalar (hω : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (ω i))
    (a : Fin B.length → F.Carrierˣ) (v : ⨂[ℂ] i, W i) :
    B.blockTensor σ (B.blockScalarLevi F.Carrier a) v = ((∏ i, ω i (a i) : ℂˣ) : ℂ) • v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have hf : (fun i => σ i (B.blockScalarLevi F.Carrier a i) (f i)) =
        fun i => (ω i (a i) : ℂ) • f i := funext fun i => hω i (a i) (f i)
    rw [map_smul, B.blockTensor_tprod, hf, MultilinearMap.map_smul_univ, smul_comm r, Units.coe_prod]
  | add x y hx hy => rw [map_add, hx, hy, smul_add]

theorem scalar_on_image (hω : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (ω i))
    (q : (T.normalizedJacquet B ρ).IntertwiningMap (B.blockTensor σ))
    (a : Fin B.length → F.Carrierˣ) (x : V) :
    q (B.jacquetMk ρ (ρ (B.blockScalar F.Carrier a) x)) =
      ((T.leviHalfModulus B (B.blockScalarLevi F.Carrier a) : ℂ) *
        ((∏ i, ω i (a i) : ℂˣ) : ℂ)) • q (B.jacquetMk ρ x) := by
  have h := Representation.IntertwiningMap.isIntertwining _ _ q (B.blockScalarLevi F.Carrier a)
    (B.jacquetMk ρ x)
  rw [tensor_scalar B hω, T.normalizedJacquet_mk_eq_inv_halfModulus, Units.smul_def, map_smul] at h
  rw [← smul_smul, ← h, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
  rfl

theorem norm_total (hω : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (ω i))
    (q : (T.normalizedJacquet B ρ).IntertwiningMap (B.blockTensor σ))
    (x : V) (hx : q (B.jacquetMk ρ x) ≠ 0) :
    letI := T.topology
    UnitaryCentralCharacter ρ → ‖((∏ i, ω i (uniformizerUnit T) : ℂˣ) : ℂ)‖ = 1 := by
  let := T.topology
  intro c
  let u := uniformizerUnit T
  have hs : B.blockScalar F.Carrier (fun _ => u) = GeneralLinear.scalar u := by
    apply Units.ext
    rw [ProductLeviChamber.blockScalar_val, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply]
  have hd : T.leviHalfModulus B (B.blockScalarLevi F.Carrier fun _ => u) = 1 :=
    (T.leviHalfModulus_eq_one B _).mpr (T.leviModulus_scalar B u)
  have h := scalar_on_image T B hω q (fun _ => u) x
  let z := GeneralLinear.scalarToCenter (n := n) u
  rw [hs, hd, Units.val_one, one_mul] at h
  change q (B.jacquetMk ρ (ρ z x)) = _ at h
  rw [c.acts, map_smul, map_smul] at h
  exact (congrArg norm ((smul_left_injective ℂ hx) h.symm)).trans (c.norm_eq_one z)

theorem norm_half (m : B.Levi F.Carrier) :
    ‖(T.leviHalfModulus B m : ℂ)‖ = Real.sqrt ((T.leviModulus B m : ℝ≥0) : ℝ) := by
  rw [T.leviHalfModulus_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [Real.coe_sqrt]

theorem exists_nonzero_mk (q : (T.normalizedJacquet B ρ).IntertwiningMap (B.blockTensor σ))
    (hq : q ≠ 0) : ∃ x : V, q (B.jacquetMk ρ x) ≠ 0 := by
  by_contra! h
  apply hq
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := B.jacquetMk_surjective ρ y
  exact h x

theorem embedding_of_map
    (hi : ρ.IsIrreducible) (q : (T.normalizedJacquet B ρ).IntertwiningMap (B.blockTensor σ))
    (hq : q ≠ 0) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    IsSmooth ρ → IsIrreducibleSubrepresentation (T.normalizedProductInduced B σ) ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro hs
  let j := CuspidalSupport.QuasicuspidalEmbedding.inducedMap T B hs _ q
  refine ⟨hi, j, ?_⟩
  let := hi
  refine (Representation.IsIrreducible.injective_or_eq_zero j).resolve_right ?_
  intro hj
  obtain ⟨x, hx⟩ := exists_nonzero_mk T B q hq
  have h := CuspidalSupport.QuasicuspidalEmbedding.inducedMap_eval_one T B hs _ q x
  change Induction.eval _ _ (j x) 1 = _ at h
  rw [hj] at h
  exact hx (h.symm.trans rfl)

/-- Schur's central character restricted to the scalar matrices. -/
theorem exists_scalar :
    letI := T.topology
    ∀ (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
    π.IsIrreducible → π.IsAdmissible →
    ∃ ω : F.Carrierˣ →* ℂˣ, HasScalarCharacter π.representation GeneralLinear.scalar ω := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro π hi ha
  obtain ⟨χ, ⟨_, hχ⟩, _⟩ := admissibleSchur_centralCharacter π.representation ha hi
  exact ⟨χ.comp GeneralLinear.scalarToCenter, fun a => hχ (GeneralLinear.scalarToCenter a)⟩

private theorem left_lt_one {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {a b : ℕ}
    (ht : r * s = 1) (hlt : Real.log r / a < Real.log s / b) : r < 1 := by
  by_contra! h
  have h1 : s ≤ 1 := by nlinarith
  exact (not_lt_of_ge ((div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hs.le h1)
    (Nat.cast_nonneg b)).trans (div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg a)))) hlt

private theorem norm_two_lt_one (k : ℕ) (hk : 0 < k) (hkn : k < n)
    (hB : B = twoBlock n k hk hkn) (ω : Fin B.length → F.Carrierˣ →* ℂˣ)
    (ht : ‖((∏ i, ω i (uniformizerUnit T) : ℂˣ) : ℂ)‖ = 1)
    (ho : ∀ i j : Fin B.length, i.val = 0 → j.val + 1 = B.length → i < j →
      Real.log ‖(ω i (uniformizerUnit T) : ℂ)‖ / B.size i <
        Real.log ‖(ω j (uniformizerUnit T) : ℂ)‖ / B.size j) :
    ‖((∏ i, ω i (twoScalars T i) : ℂˣ) : ℂ)‖ < 1 := by
  subst B
  let u := uniformizerUnit T
  change ‖((∏ i : Fin 2, ω i u : ℂˣ) : ℂ)‖ = 1 at ht
  rw [Fin.prod_univ_two, Units.val_mul, norm_mul] at ht
  change ‖((∏ i : Fin 2, ω i (twoScalars T i) : ℂˣ) : ℂ)‖ < 1
  rw [Fin.prod_univ_two, show twoScalars T (1 : Fin 2) = 1 from rfl, map_one, mul_one]
  exact left_lt_one (norm_pos_iff.mpr (Units.ne_zero _)) (norm_pos_iff.mpr (Units.ne_zero _))
    ht (ho (0 : Fin 2) (1 : Fin 2) rfl rfl (by change (0 : ℕ) < 1; omega))

/-- The order on endpoints forces the spectral hypothesis for every fundamental step. -/
theorem strict_of_condition (hn : 0 < n) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (π : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear n F.Carrier)),
    π.IsIrreducible → π.IsAdmissible → UnitaryCentralCharacter π.representation →
    Condition T π.representation → Strict T π.representation π.isSmooth := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro π hi ha c h K hK hfac s μ x hx hμ
  have hp := Real.sqrt_pos.mpr (weight_pos T (n := n) s)
  by_cases h0 : μ = 0
  · rw [h0, norm_zero]; exact hp
  let k := s.val + 1
  have hk : 0 < k := Nat.succ_pos _
  have hkn : k < n := by unfold k; omega
  let D := twoBlock n k hk hkn
  have hd := twoBlock_isStrictlyContracting T n k hk hkn D rfl
  have hg := twoBlock_blockScalar T n k hk hkn D rfl
  obtain ⟨y, hy, he⟩ := compression_eigenvalue T D π.representation ha K hK (hfac D)
    (twoScalars T) hd μ x hx h0 (by rw [hg]; exact hμ)
  obtain ⟨σ, q, hq, hiσ, haσ, hσ⟩ := factor_eigenvalue T D hn _ hd π hi ha _ y hy he
  choose ω hω using fun i => exists_scalar T (σ i) (hiσ i) (haσ i)
  have ho := h D σ ω hiσ hω (embedding_of_map T D hi q hq π.isSmooth)
  obtain ⟨v, hv⟩ := exists_nonzero_mk T D q hq
  have ht := norm_total T D hω q v hv c
  have hl := norm_two_lt_one T D k hk hkn rfl ω ht ho
  let m := D.blockScalarLevi F.Carrier (twoScalars T)
  let d := T.leviHalfModulus D m
  let z := (∏ i, ω i (twoScalars T i) : ℂˣ)
  have heq : (z : ℂ) = ((d⁻¹ : ℂˣ) : ℂ) * μ := (smul_left_injective ℂ hv)
    ((tensor_scalar D hω (twoScalars T) _).symm.trans (hσ _))
  have hm : μ = (d : ℂ) * (z : ℂ) := by
    rw [heq, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hdn : ‖(d : ℂ)‖ = Real.sqrt (weight T (n := n) s) := by
    rw [norm_half T D m, twoBlock_leviModulus T n k hk hkn D rfl]
    exact congrArg Real.sqrt (delta_fund T n k hkn.le).symm
  rw [hm, norm_mul, hdn]
  exact mul_lt_of_lt_one_right hp hl

end Langlands.AllFieldBZ.Endpoint
