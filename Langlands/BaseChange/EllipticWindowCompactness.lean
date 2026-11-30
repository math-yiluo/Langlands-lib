import Langlands.BaseChange.DeterminantWindowOrbit
import Langlands.BaseChange.EllipticTwistedIntertwiner
import Langlands.BaseChange.ScalarOrderWindowQuotient
import Langlands.BaseChange.TwistedCharacter
import Langlands.BaseChange.TwistedCharacter.MatrixHaarChart

/-!
# Uniform compactness of windowed twisted conjugators

For a cyclic algebra `E/F` of degree `l` with generator `σ`, compact sets `Y, C ⊆ GL_n(E)` with
`Y` σ-elliptic, the elements `x` with `0 ≤ ord_F N_{E/F}(det x) < n l` and `x⁻¹ y x^σ ∈ C` for
some `y ∈ Y` lie in one compact set (`exists_compact_windowed_twistedConjugators`). See the
paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open Set _root_.Topology
open scoped WithZero

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A compact subset of a finite-dimensional `F`-vector space that avoids `0` and contains
`ϖ ^ k • x` for every nonzero `x` and some `k : ℤ`, where `ϖ` is the uniformizer. -/
private theorem exists_compact_shell (X : Type w) [AddCommGroup X] [Module F X]
    [Module.Finite F X] [TopologicalSpace X] [ContinuousAdd X] [IsModuleTopology F X] :
    ∃ K : Set X, IsCompact K ∧ 0 ∉ K ∧ ∀ x : X, x ≠ 0 →
      ∃ k : ℤ, (((uniformizerUnit F : Fˣ) : F) ^ k) • x ∈ K := by
  classical
  let T := LocalFieldData.ofInstances F
  let V := ValuativeRel.valuation F
  let d := T.discreteValuation
  let I := Fin (Module.finrank F X)
  let e : X ≃ₗ[F] (I → F) := (Module.finBasis F X).equivFun
  let B : Set F := {a | V a ≤ 1}
  let U : Set F := {a | V a = 1}
  let C : Set (I → F) := Set.pi Set.univ (fun _ => B) ∩
    ⋃ i : I, (fun y : I → F => y i) ⁻¹' U
  have hU : IsClosed U := by
    simpa only [U, V, Valuation.restrict_eq_one_iff] using
      (ValuativeRel.valuation F).isClosed_sphere (r := 1)
  have hC : IsCompact C :=
    (isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall F 1).inter_right
      (isClosed_iUnion_of_finite fun i => hU.preimage (continuous_apply i))
  refine ⟨e.symm '' C, hC.image (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap),
    ?_, ?_⟩
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy.2
    have hy' : y = 0 := e.symm.injective (hy0.trans (map_zero e.symm).symm)
    change V (y i) = 1 at hi
    simp [hy'] at hi
  · intro x hx
    have hex : e x ≠ 0 := fun h => hx (e.injective (h.trans (map_zero e).symm))
    obtain ⟨j, hj⟩ : ∃ j : I, e x j ≠ 0 := by
      by_contra! h
      exact hex (funext h)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j : I => d (e x j))
      ⟨j, Finset.mem_univ j⟩
    have hi' (j : I) : d (e x j) ≤ d (e x i) := hi j (Finset.mem_univ j)
    have hdi : d (e x i) ≠ 0 := by
      intro hz
      exact ((d.ne_zero_iff).mpr hj) (le_antisymm ((hi' j).trans_eq hz) zero_le)
    let k := WithZero.log (d (e x i))
    let a : F := ((uniformizerUnit F : Fˣ) : F) ^ k
    have ha : d a = (d (e x i))⁻¹ := by
      change d (((uniformizerUnit F : Fˣ) : F) ^ k) = _
      rw [map_zpow₀]
      change T.discreteValuation T.uniformizer ^ k = _
      rw [T.discreteValuation_uniformizer, ← WithZero.exp_zsmul, zsmul_eq_mul, mul_neg_one,
        WithZero.exp_neg]
      change (WithZero.exp (WithZero.log (d (e x i))))⁻¹ = _
      rw [WithZero.exp_log hdi]
    have happ (j : I) : d (e (a • x) j) = d a * d (e x j) := by
      rw [map_smul]
      exact d.map_mul a (e x j)
    have heq : d (e (a • x) i) = 1 := by rw [happ, ha, inv_mul_cancel₀ hdi]
    let q := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
    have hval (b : F) : d b = q (V b) := rfl
    refine ⟨k, e (a • x), ⟨?_, ?_⟩, e.symm_apply_apply _⟩
    · intro j _
      change V (e (a • x) j) ≤ 1
      have hle : d (e (a • x) j) ≤ d (e (a • x) i) := by
        rw [happ, happ]
        gcongr
        exact hi' j
      rw [heq, hval, ← map_one q, map_le_map_iff] at hle
      exact hle
    · refine Set.mem_iUnion.mpr ⟨i, ?_⟩
      change V (e (a • x) i) = 1
      rw [hval, ← map_one q] at heq
      exact q.injective heq

variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E]
  [IsTopologicalRing E] [IsModuleTopology F E] {σ : E ≃ₐ[F] E} {l n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] in
/-- Multiplying by a power of the scalar matrix `a` is scalar multiplication by `a ^ k`. -/
private theorem baseChange_scalar_mul_val (a : Fˣ) (k : ℤ) (x : GeneralLinear n E) :
    ((baseChange F E n (GeneralLinear.scalar a)) ^ k * x).val = ((a : F) ^ k) • x.val := by
  rw [← map_zpow, ← map_zpow, baseChange_scalar, Units.val_mul]
  change Matrix.scalar (Fin n) (algebraMap F E ((a ^ k : Fˣ) : F)) * x.val = _
  rw [Units.val_zpow_eq_zpow_val]
  ext i j
  change (Matrix.diagonal (fun _ : Fin n => algebraMap F E ((a : F) ^ k)) * x.val) i j = _
  rw [Matrix.diagonal_mul]
  exact (Algebra.smul_def ((a : F) ^ k) (x.val i j)).symm

/-- For compact `Y` of σ-elliptic elements and compact `C`, a single compact set contains every
`x` in the determinant window of length `n l` with `x⁻¹ y x^σ ∈ C` for some `y ∈ Y`. -/
theorem exists_compact_windowed_twistedConjugators (hσ : IsCyclicAlgebra σ l) (hn : 0 < n)
    {Y C : Set (GeneralLinear n E)} (hY : IsCompact Y) (hC : IsCompact C)
    (hEll : ∀ y ∈ Y, IsSigmaElliptic σ l y) :
    ∃ K : Set (GeneralLinear n E), IsCompact K ∧
      ∀ x, determinantWindow F (n * l) x ≠ 0 → ∀ y ∈ Y,
        x⁻¹ * y * entrywiseAut σ n x ∈ C → x ∈ K := by
  classical
  let G := GeneralLinear n E
  let M := Matrix (Fin n) (Fin n) E
  have : Module.Finite F E := hσ.1
  have : T2Space E := finiteAlgebra_t2Space F E
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : IsModuleTopology F M :=
    inferInstanceAs (IsModuleTopology F (Fin n → Fin n → E))
  obtain ⟨D, hD, hD0, hscale⟩ := exists_compact_shell (F := F) M
  let S : Set (M × (G × G)) := {p | p.2.1.val * p.1.map (σ : E →+* E) = p.1 * p.2.2.val}
  have hmap : Continuous (fun m : M => m.map (σ : E →+* E)) := by
    apply continuous_matrix
    intro i j
    exact (IsModuleTopology.continuous_of_linearMap σ.toLinearMap).comp (continuous_apply_apply i j)
  have hS : IsClosed S := isClosed_eq
    ((Units.continuous_val.comp continuous_snd.fst).mul (hmap.comp continuous_fst))
    (continuous_fst.mul (Units.continuous_val.comp continuous_snd.snd))
  let P := Prod.fst '' ((D ×ˢ (Y ×ˢ C)) ∩ S)
  have hP : IsCompact P := ((hD.prod (hY.prod hC)).inter_right hS).image continuous_fst
  have hPunit : P ⊆ Set.range (Units.val : G → M) := by
    rintro _ ⟨⟨m, y, c⟩, ⟨⟨hm, hy, _⟩, hinter⟩, rfl⟩
    exact isUnit_of_sigmaElliptic_intertwines hσ (hEll y hy)
      (ne_of_mem_of_not_mem hm hD0) hinter
  let P' := (Units.val : G → M) ⁻¹' P
  have hP' : IsCompact P' :=
    (isOpenEmbedding_unitsVal_of_finiteAlgebra F M).isEmbedding.isInducing.isCompact_preimage'
      hP hPunit
  let z : G := baseChange F E n (GeneralLinear.scalar (uniformizerUnit F))
  have hzcentral : z ∈ Subgroup.center G := by
    change baseChange F E n (GeneralLinear.scalar (uniformizerUnit F)) ∈ _
    rw [baseChange_scalar]
    exact (GeneralLinear.scalarToCenter _).property
  let A := Subgroup.zpowers z
  have : A.Normal := Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hzcentral)
  let p : G →* G ⧸ A := QuotientGroup.mk' A
  let o : G →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (determinantNormOrder F g)
      map_one' := determinantNormOrder_one
      map_mul' := determinantNormOrder_mul }
  have hz : (o z).toAdd = (n * l : ℕ) := by
    change determinantNormOrder F z = _
    rw [determinantNormOrder_baseChange_scalar_uniformizer, hσ.2.1]
  have hzpos : 0 < (o z).toAdd := by
    rw [hz]
    exact_mod_cast Nat.mul_pos hn hσ.pos
  let e := scalarOrderWindowHomeomorph o z isLocallyConstant_determinantNormOrder hzpos
  let r : G → G := fun g => (e.symm (p g)).val
  have hr : Continuous r := continuous_subtype_val.comp
    (e.symm.continuous.comp QuotientGroup.continuous_mk)
  refine ⟨r '' P', hP'.image hr, ?_⟩
  intro x hx y hy hc
  let c := x⁻¹ * y * entrywiseAut σ n x
  have hx0 : x.val ≠ 0 := x.isUnit.ne_zero
  obtain ⟨k, hk⟩ := hscale x.val hx0
  let g := z ^ k * x
  have hgD : g.val ∈ D := by
    change (z ^ k * x).val ∈ D
    rw [baseChange_scalar_mul_val]
    exact hk
  have hfix : entrywiseAut σ n (z ^ k) = z ^ k := by
    rw [map_zpow]
    exact congrArg (· ^ k) (entrywiseAut_baseChange σ _)
  have hcomm : y * z ^ k = z ^ k * y :=
    Subgroup.mem_center_iff.mp ((Subgroup.center G).zpow_mem hzcentral k) y
  have hconj : y * entrywiseAut σ n g = g * c := by
    change y * entrywiseAut σ n (z ^ k * x) = (z ^ k * x) * (x⁻¹ * y * entrywiseAut σ n x)
    rw [map_mul, hfix, ← mul_assoc, hcomm]
    simp [mul_assoc]
  have hgP : g ∈ P' :=
    ⟨(g.val, y, c), ⟨⟨hgD, hy, hc⟩, congrArg Units.val hconj⟩, rfl⟩
  have hgx : p g = p x := by
    have hpz : p (z ^ k) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.zpow_mem_zpowers z k)
    change p (z ^ k * x) = p x
    rw [map_mul, hpz, one_mul]
  have hxW : x ∈ scalarOrderWindow o z := by
    change determinantNormOrder F x ∈ Set.Ico 0 (o z).toAdd
    rw [hz]
    by_contra h
    exact hx (by rw [determinantWindow_eq_ite, ite_eq_right h])
  refine ⟨g, hgP, ?_⟩
  change (e.symm (p g)).val = x
  rw [hgx]
  exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hxW⟩)

end Langlands.BaseChange
