import Langlands.AllFieldBZ.Representation.Classification.EndpointChamber
import Langlands.Representation.Classification.ProductLeviSquareIntegrableSufficiencyProof

/-! # Decay from strict spectral bounds on fundamental compressions

The single-group version of `ProductLeviStrictChamberBound`, for the discrete
valuation of an arbitrary nonarchimedean local field. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint

open Langlands.GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open scoped Topology NNReal
open Langlands.Jacquet (compressedAction)
open ProductLeviChamber (antitone_nsmul fund_antitone)
variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- The spectral condition on fixed vectors for simultaneous Iwahori subgroups. -/
def Strict (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
    (hs : letI := T.topology; IsSmooth ρ) : Prop :=
  letI := T.topology
  letI := T.generalLinearTopologicalGroup n
  ∀ (K : OpenSubgroup (GeneralLinear n F.Carrier)) (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
    (∀ B : BlockShape n, B.HasBlockIwahoriFactorization_allFieldBZ T K) →
    ∀ (s : Fin (n - 1)) (μ : ℂ) (x : fixedVectors ρ K.toSubgroup), x ≠ 0 →
      compressedAction ρ hs K hK (representative T (step (n := n) s)) x = μ • x →
        ‖μ‖ < Real.sqrt (weight T (n := n) s)

/-- For every identity neighbourhood `U` there is `ε > 0` such that every matrix
coefficient of a smooth functional and a vector fixed by `U` is bounded on the
normalized Cartan representatives by a constant times `δ(lam) ^ (1/2 + ε)`. -/
theorem strict_chamber_bound :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V), ∀ hadm : IsAdmissible ρ,
      Strict T ρ hadm.1 →
      ∀ {U : Set (GeneralLinear n F.Carrier)}, U ∈ 𝓝 (1 : GeneralLinear n F.Carrier) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (ℓ : SmoothDual ρ) (v : V),
        (∀ g ∈ U, ρ g v = v) → (∀ g ∈ U, ρ.dual g (ℓ : Module.Dual ℂ V) = ℓ) →
        ∃ c : ℝ, ∀ m : Fin (n - 1) → ℕ,
          ‖matrixCoefficient ρ (ℓ : Module.Dual ℂ V) v (representative T (lattice (n := n) m))‖ ≤
            c * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm hstrict U hU
  classical
  obtain ⟨K, hKc, hKU, hfac⟩ :=
    exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization T hU
  let W := fixedVectors ρ K.toSubgroup
  have : FiniteDimensional ℂ W := hadm.2 K
  let A : (Fin n → ℤ) → Module.End ℂ W :=
    fun lam => compressedAction ρ hadm.1 K hKc (representative T lam)
  -- A uniform gap for the finitely many eigenvalues of the fundamental compressions.
  have hevent : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ s : Fin (n - 1),
      ∀ μ ∈ {μ : ℂ | (A (step (n := n) s)).HasEigenvalue μ},
        ‖μ‖ < weight T (n := n) s ^ ((1 : ℝ) / 2 + ε) := by
    rw [Filter.eventually_all]
    intro s
    refine (Module.End.finite_hasEigenvalue (A (step (n := n) s))).eventually_all.mpr
      fun μ hμ => ?_
    obtain ⟨x, hx⟩ := Module.End.HasEigenvalue.exists_hasEigenvector hμ
    have hlt := hstrict K hKc hfac s μ x hx.2
      hx.apply_eq_smul
    have hcont : ContinuousAt (fun ε : ℝ => weight T (n := n) s ^ ((1 : ℝ) / 2 + ε)) 0 :=
      (Real.continuousAt_const_rpow (weight_pos T (n := n) s).ne').comp
        (continuousAt_const.add continuousAt_id)
    have h0 : ‖μ‖ < (fun ε : ℝ => weight T (n := n) s ^ ((1 : ℝ) / 2 + ε)) 0 := by
      simp only [add_zero]
      rwa [← Real.sqrt_eq_rpow]
    exact hcont.eventually (lt_mem_nhds h0)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hevent
  set ε₀ : ℝ := δ / 2 with hε₀
  have hε₀pos : 0 < ε₀ := by positivity
  have hε₀ball := hball (show dist ε₀ (0 : ℝ) < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε₀pos]
    linarith)
  let r0 : Fin (n - 1) → ℝ := fun s => weight T (n := n) s ^ ((1 : ℝ) / 2 + ε₀)
  let r : Fin (n - 1) → ℝ := fun s => weight T (n := n) s ^ ((1 : ℝ) / 2 + ε₀ / 2)
  have hr0r : ∀ s, r0 s < r s := fun s =>
    Real.rpow_lt_rpow_of_exponent_gt (weight_pos T (n := n) s) (weight_lt_one T (n := n) s)
      (by linarith)
  have hpow : ∀ s, ∃ c : ℝ, ∀ m : ℕ,
      EndomorphismBound.endNorm (A (step (n := n) s) ^ m) ≤ c * r s ^ m := fun s =>
    EndomorphismBound.exists_endNorm_pow_le (A (step (n := n) s))
      (Real.rpow_nonneg (weight_pos T (n := n) s).le _) (hr0r s)
      (fun μ x hx hμ => (hε₀ball s μ (Module.End.hasEigenvalue_of_hasEigenvector
        (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr hμ, hx⟩))).le)
  choose cs hcs using hpow
  refine ⟨ε₀ / 2, by positivity, fun ℓ v hvU hℓU => ?_⟩
  have hvW : v ∈ W := fun k => hvU k.val (hKU k.property)
  let v0 : W := ⟨v, hvW⟩
  let φ : Module.Dual ℂ W := (ℓ : Module.Dual ℂ V).comp W.subtype
  have hℓK : (ℓ : Module.Dual ℂ V) ∈ fixedVectors ρ.dual K.toSubgroup :=
    fun k => hℓU k.val (hKU k.property)
  have hcoef : ∀ lam, matrixCoefficient ρ (ℓ : Module.Dual ℂ V) v (representative T lam) =
      φ (A lam v0) := by
    intro lam
    change (ℓ : Module.Dual ℂ V) (ρ (representative T lam) v) =
      (ℓ : Module.Dual ℂ V) (Compact.averageMap ρ hadm.1 K hKc (ρ (representative T lam) v))
    rw [Compact.dual_averageMap_eq_of_mem_fixedVectors ρ hadm.1 K hKc _ hℓK]
  obtain ⟨Cφ, hCφ0, hCφ⟩ := EndomorphismBound.exists_apply_le_endNorm φ v0
  have key : ∀ (m : Fin (n - 1) → ℕ) (S : Finset (Fin (n - 1))),
      EndomorphismBound.endNorm (A (∑ s ∈ S, m s • step (n := n) s)) ≤
        EndomorphismBound.endNorm (A 0) * ∏ s ∈ S, (cs s * r s ^ m s) := by
    intro m S
    induction S using Finset.induction with
    | empty => simp
    | @insert s S hs ih =>
      rw [Finset.sum_insert hs, Finset.prod_insert hs]
      have hmul : A (m s • step (n := n) s + ∑ t ∈ S, m t • step (n := n) t) =
          A (step (n := n) s) ^ m s * A (∑ t ∈ S, m t • step (n := n) t) := by
        change compressedAction ρ hadm.1 K hKc (representative T _) = _
        rw [compressedAction_rep_add T ρ hadm.1 K hKc hfac (m s • step (n := n) s)
          (∑ t ∈ S, m t • step (n := n) t)
          (antitone_nsmul (fund_antitone n (s.val + 1)) (m s)) (antitone_sum_step (n := n) m S),
          compressedAction_rep_nsmul T ρ hadm.1 K hKc hfac (step (n := n) s)
            (fund_antitone n (s.val + 1))]
      rw [hmul]
      have h1 := hcs s (m s)
      have h0 := EndomorphismBound.endNorm_nonneg (A (step (n := n) s) ^ m s)
      have h2 := EndomorphismBound.endNorm_nonneg (A (∑ t ∈ S, m t • step (n := n) t))
      calc EndomorphismBound.endNorm (A (step (n := n) s) ^ m s * A (∑ t ∈ S, m t • step (n := n) t))
          ≤ EndomorphismBound.endNorm (A (step (n := n) s) ^ m s) *
              EndomorphismBound.endNorm (A (∑ t ∈ S, m t • step (n := n) t)) :=
            EndomorphismBound.endNorm_mul_le _ _
        _ ≤ (cs s * r s ^ m s) *
              (EndomorphismBound.endNorm (A 0) * ∏ t ∈ S, (cs t * r t ^ m t)) :=
            mul_le_mul h1 ih h2 (h0.trans h1)
        _ = EndomorphismBound.endNorm (A 0) * ((cs s * r s ^ m s) * ∏ t ∈ S, (cs t * r t ^ m t)) := by
            ring
  refine ⟨Cφ * EndomorphismBound.endNorm (A 0) * ∏ s, cs s, fun m => ?_⟩
  have hbound := key m Finset.univ
  rw [hcoef]
  have hprod : ∏ s, (cs s * r s ^ m s) =
      (∏ s, cs s) * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε₀ / 2) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    have hw : ∀ s ∈ (Finset.univ : Finset (Fin (n - 1))),
        0 ≤ weight T (n := n) s ^ m s := fun s _ =>
      pow_nonneg (weight_pos T (n := n) s).le _
    calc ∏ s, r s ^ m s
        = ∏ s, (weight T (n := n) s ^ m s) ^ ((1 : ℝ) / 2 + ε₀ / 2) := by
          apply Finset.prod_congr rfl
          intro s _
          exact Real.rpow_pow_comm (weight_pos T (n := n) s).le _ _
      _ = (∏ s, weight T (n := n) s ^ m s) ^ ((1 : ℝ) / 2 + ε₀ / 2) :=
          Real.finsetProd_rpow _ _ hw _
      _ = delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε₀ / 2) := by
          rw [delta_lattice]
  calc ‖φ (A (lattice m) v0)‖ ≤ Cφ * EndomorphismBound.endNorm (A (lattice m)) := hCφ _
    _ ≤ Cφ * (EndomorphismBound.endNorm (A 0) * ∏ s, (cs s * r s ^ m s)) :=
        mul_le_mul_of_nonneg_left hbound hCφ0
    _ = (Cφ * EndomorphismBound.endNorm (A 0) * ∏ s, cs s) *
          delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε₀ / 2) := by
        rw [hprod]
        ring

/-- The strict chamber bound holds uniformly on the Cartan double cosets of the
integral subgroup, with one exponent gap `ε > 0` for the finitely many integral
translates of the vector and of the functional. -/
theorem strict_cell_coefficient_bound :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V), ∀ hadm : IsAdmissible ρ,
      Strict T ρ hadm.1 →
      ∀ (ℓ : SmoothDual ρ) (v : V), ∃ ε : ℝ, 0 < ε ∧
        ∃ cb : ℝ, ∀ m : Fin (n - 1) → ℕ,
          ∀ k₁ ∈ integral T n,
          ∀ k₂ ∈ integral T n,
            ‖matrixCoefficient ρ (ℓ : Module.Dual ℂ V) v (k₁ * representative T (lattice (n := n) m) * k₂)‖ ≤
              cb * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hadm hstrict ℓ v
  classical
  let K := integral T n
  have hK := isCompact_integral T n
  have hfinv : (Compact.orbit (ρ.comp K.toSubgroup.subtype) v).Finite :=
    Set.finite_coe_iff.mp (Compact.finite_orbit_of_smooth ρ hadm.1 K hK v)
  have hfinℓ : (Compact.orbit ((smoothContragredient ρ).comp K.toSubgroup.subtype) ℓ).Finite :=
    Set.finite_coe_iff.mp (Compact.finite_orbit_of_smooth (smoothContragredient ρ)
      (isSmooth_smoothContragredient ρ) K hK ℓ)
  let Sv := hfinv.toFinset
  let Sℓ := hfinℓ.toFinset
  let U : Set (GeneralLinear n F.Carrier) := {g | ∀ w ∈ Sv, ρ g w = w} ∩
    {g | ∀ ℓ' ∈ Sℓ, ρ.dual g (ℓ' : Module.Dual ℂ V) = ℓ'}
  have hU : U ∈ 𝓝 (1 : GeneralLinear n F.Carrier) := by
    refine Filter.inter_mem ?_ ?_
    · have e : {g : GeneralLinear n F.Carrier | ∀ w ∈ Sv, ρ g w = w} =
          ⋂ w ∈ Sv, {g | ρ g w = w} := by
        ext g
        simp
      rw [e, Filter.biInter_finset_mem]
      intro w _
      obtain ⟨Kw, hKw⟩ := hadm.1 w
      exact Filter.mem_of_superset Kw.mem_nhds_one fun g hg => hKw ⟨g, hg⟩
    · have e : {g : GeneralLinear n F.Carrier | ∀ ℓ' ∈ Sℓ, ρ.dual g (ℓ' : Module.Dual ℂ V) = ℓ'} =
          ⋂ ℓ' ∈ Sℓ, {g | ρ.dual g (ℓ' : Module.Dual ℂ V) = ℓ'} := by
        ext g
        simp
      rw [e, Filter.biInter_finset_mem]
      intro ℓ' _
      obtain ⟨Kℓ, hKℓ⟩ := ℓ'.property
      exact Filter.mem_of_superset Kℓ.mem_nhds_one fun g hg => hKℓ ⟨g, hg⟩
  obtain ⟨ε, hε, hchamber⟩ := strict_chamber_bound T ρ hadm hstrict hU
  have hfix : ∀ (ℓ' : SmoothDual ρ) (w : V), ∃ c : ℝ, ℓ' ∈ Sℓ → w ∈ Sv →
      ∀ m : Fin (n - 1) → ℕ,
        ‖matrixCoefficient ρ (ℓ' : Module.Dual ℂ V) w (representative T (lattice (n := n) m))‖ ≤
          c * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) := by
    intro ℓ' w
    by_cases h : ℓ' ∈ Sℓ ∧ w ∈ Sv
    · obtain ⟨c, hc⟩ := hchamber ℓ' w (fun g hg => hg.1 w h.2) (fun g hg => hg.2 ℓ' h.1)
      exact ⟨c, fun _ _ => hc⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose cfun hcfun using hfix
  refine ⟨ε, hε, ∑ ℓ' ∈ Sℓ, ∑ w ∈ Sv, |cfun ℓ' w|, fun m k₁ hk₁ k₂ hk₂ => ?_⟩
  let ℓ' : SmoothDual ρ := smoothContragredient ρ k₁⁻¹ ℓ
  let w : V := ρ k₂ v
  have hℓ' : ℓ' ∈ Sℓ := (Set.Finite.mem_toFinset _).mpr ⟨⟨k₁⁻¹, K.inv_mem hk₁⟩, rfl⟩
  have hw : w ∈ Sv := (Set.Finite.mem_toFinset _).mpr ⟨⟨k₂, hk₂⟩, rfl⟩
  have heq : matrixCoefficient ρ (ℓ : Module.Dual ℂ V) v (k₁ * representative T (lattice (n := n) m) * k₂) =
      matrixCoefficient ρ (ℓ' : Module.Dual ℂ V) w (representative T (lattice (n := n) m)) := by
    change (ℓ : Module.Dual ℂ V) (ρ (k₁ * representative T (lattice (n := n) m) * k₂) v) =
      (ρ.dual k₁⁻¹ (ℓ : Module.Dual ℂ V)) (ρ (representative T (lattice (n := n) m)) (ρ k₂ v))
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, Representation.dual_apply,
      Module.Dual.transpose_apply, inv_inv]
    rfl
  rw [heq]
  have hprod_nonneg : 0 ≤ delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) :=
    Real.rpow_nonneg (delta_pos T _).le _
  have habs : |cfun ℓ' w| ≤ ∑ ℓ'' ∈ Sℓ, ∑ w' ∈ Sv, |cfun ℓ'' w'| :=
    calc |cfun ℓ' w| ≤ ∑ w' ∈ Sv, |cfun ℓ' w'| :=
          Finset.single_le_sum (f := fun w' => |cfun ℓ' w'|) (fun _ _ => abs_nonneg _) hw
      _ ≤ ∑ ℓ'' ∈ Sℓ, ∑ w' ∈ Sv, |cfun ℓ'' w'| :=
          Finset.single_le_sum (f := fun ℓ'' => ∑ w' ∈ Sv, |cfun ℓ'' w'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hℓ'
  calc ‖matrixCoefficient ρ (ℓ' : Module.Dual ℂ V) w (representative T (lattice (n := n) m))‖
      ≤ cfun ℓ' w * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) := hcfun ℓ' w hℓ' hw m
    _ ≤ |cfun ℓ' w| * delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hprod_nonneg
    _ ≤ (∑ ℓ'' ∈ Sℓ, ∑ w' ∈ Sv, |cfun ℓ'' w'|) *
          delta T (lattice (n := n) m) ^ ((1 : ℝ) / 2 + ε) :=
        mul_le_mul_of_nonneg_right habs hprod_nonneg


end Langlands.AllFieldBZ.Endpoint
