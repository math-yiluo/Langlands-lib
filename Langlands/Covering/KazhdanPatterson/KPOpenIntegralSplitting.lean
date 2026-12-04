import Langlands.Covering.KazhdanPatterson.PrincipalIwahoriLift
import Langlands.Covering.KazhdanPatterson.SteinbergDefectTransport
import Langlands.Covering.KazhdanPatterson.LocalPowerIndex
import Langlands.LocalFactor.FML.Valuation

/-! # An open splitting of the Kazhdan–Patterson cover inside the integral group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL)
open NormalizedTwoCocycle.Extension (inl inl_injective projection projection_surjective)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val det_diagonalUnits)

attribute [local instance] trivialCoefficientAction

universe u

section Defects

variable {r : ℕ} {F A : Type u} [Field F] [CommGroup A]
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ρ : (typeASteinbergProjection r F).ker →* A)
  (n : ℕ) (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (B : Fˣ →* Fˣ →* A)
  (hρ : ∀ α x y, ρ (typeASteinbergDefect α x y) = B x y)

include hρ in
/-- In the pushout of the Steinberg extension along a coefficient map given by a bilinear
symbol `B` on the Steinberg defects, the coroot defect `d(x, y)` of every root vanishes when
`B(x, y) = 1`. -/
theorem steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol {i j : Fin (r + 1)}
    (hij : i ≠ j) {x y : Fˣ} (hxy : B x y = 1) :
    rootCorootPowerDefect n
      (projection_surjective (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ)) hn
      (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_le_center
      ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_pow n hA)
      hij x y = 1 := by
  let σ := steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ
  let f := steinbergPushoutHom hc ρ
  have hf : (projection σ).comp f = typeASteinbergProjection r F := rfl
  let α : TypeARoot (r + 1) := ⟨(i, j), hij⟩
  apply Subtype.ext
  calc _ = f (typeASteinbergDefect α x y).val :=
        (typeASteinberg_map_defect_eq_rootCoroot n (projection_surjective σ) hn
          σ.ker_projection_le_center (σ.ker_projection_pow n hA) f hf α x y).symm
    _ = inl σ (ρ (typeASteinbergDefect α x y)) :=
        steinbergPushoutHom_kernel hc ρ _
    _ = inl σ 1 := by rw [hρ, hxy]
    _ = 1 := map_one _

include hρ in
/-- In the pushout of the Steinberg extension along a coefficient map given by a bilinear
symbol of exponent `n`, the coroot defect `d(x, y)` of every root vanishes when `x` is an
`n`-th power. -/
theorem steinbergPushout_rootCorootPowerDefect_eq_one {i j : Fin (r + 1)} (hij : i ≠ j)
    {x : Fˣ} (hx : x ∈ (powMonoidHom (α := Fˣ) n).range) (y : Fˣ) :
    rootCorootPowerDefect n
      (projection_surjective (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ)) hn
      (steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_le_center
      ((steinbergPushoutCocycle (r := r) (F := F) (A := A) hc ρ).ker_projection_pow n hA)
      hij x y = 1 := by
  obtain ⟨z, rfl⟩ := hx
  exact steinbergPushout_rootCorootPowerDefect_eq_one_of_symbol hc ρ n hn hA B hρ hij
    (by rw [powMonoidHom_apply, map_pow, MonoidHom.pow_apply, hA])

end Defects

section Level

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For `n` invertible in `F`, every integral unit congruent to `1` modulo a sufficiently
high positive power of the maximal ideal is an `n`-th power. -/
theorem exists_principalLevel_le_powers (n : ℕ) (hn : (n : F) ≠ 0) :
    ∃ a : ℕ, 0 < a ∧ ∀ u ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units,
      (u : F) - 1 ∈ principalLevelIdeal F a → u ∈ (powMonoidHom (α := Fˣ) n).range := by
  obtain ⟨a, ha, hsub⟩ := Conductor.exists_pos_principalLevelOpenSubgroup_subset F 0
    (determinantPowerOpenSubgroup n hn 1).mem_nhds_one
  refine ⟨a, ha, fun u hu hu1 => ?_⟩
  have hinv : ((u⁻¹ : Fˣ) : F) - 1 ∈ principalLevelIdeal F a := by
    have h := mul_mem_principalLevelIdeal (b := -((u⁻¹ : Fˣ) : F))
      ((ValuativeRel.valuation F).integer.neg_mem hu.2) hu1
    have he : -((u⁻¹ : Fˣ) : F) * ((u : F) - 1) = ((u⁻¹ : Fˣ) : F) - 1 := by
      rw [neg_mul, mul_sub, Units.inv_mul, mul_one, neg_sub]
    rwa [he] at h
  let g : Matrix.GeneralLinearGroup (Fin (0 + 1)) F := diagonalUnits fun _ => u
  have hg : g ∈ Conductor.principalLevelSubgroup F 0 a := by
    rw [Conductor.principalLevelSubgroup, Conductor.mem_principalCongruenceSubgroup_iff]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
      obtain ⟨y, hy, hyx⟩ := mem_principalLevelIdeal.mp hu1
      refine ⟨y, hy, ?_⟩
      simp only [g, diagonalUnits_val, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      exact hyx
    · obtain rfl : i = j := @Subsingleton.elim (Fin 1) _ i j
      obtain ⟨y, hy, hyx⟩ := mem_principalLevelIdeal.mp hinv
      refine ⟨y, hy, ?_⟩
      simp only [g, ← map_inv, diagonalUnits_val, Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        Pi.inv_apply]
      exact hyx
  have hdet : g ∈ (determinantPowerOpenSubgroup n hn 1).toSubgroup := hsub hg
  rw [determinantPowerOpenSubgroup_toSubgroup, mem_determinantPowerSubgroup] at hdet
  obtain ⟨b, hb⟩ := hdet
  refine ⟨b, ?_⟩
  rw [powMonoidHom_apply, hb]
  change Matrix.GeneralLinearGroup.det (diagonalUnits fun _ : Fin (0 + 1) => u) = u
  rw [det_diagonalUnits, Fin.prod_univ_one]

end Level

section Assembly

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {r n : ℕ} (hn : (n : F) ≠ 0) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α a b, ψ (typeASteinbergDefect α a b) = H⁻¹ a b)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)

include hψ in
/-- Kazhdan–Patterson, Proposition 0.1.2: the cover defined by `steinbergKPCocycle` splits on
an open subgroup of the integral general linear group. -/
theorem exists_integral_localSplitData :
    ∃ D : LocalSplitData (projection (steinbergKPCocycle hc ψ n hn hA H c)),
      D.base.toSubgroup ≤
        GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
  let σP := steinbergPushoutCocycle (r := r) (F := F) hc ψ
  have hq : Function.Surjective (projection σP) := projection_surjective σP
  have hc' := σP.ker_projection_le_center
  have hk' := σP.ker_projection_pow n hA
  obtain ⟨a, ha, hpow⟩ := exists_principalLevel_le_powers n hn
  let V : Subgroup Fˣ := (ValuativeRel.valuation F).integer.toSubmonoid.units ⊓
    (powMonoidHom (α := Fˣ) n).range
  have hVO : V ≤ (ValuativeRel.valuation F).integer.toSubmonoid.units := inf_le_left
  have hV : ∀ u ∈ (ValuativeRel.valuation F).integer.toSubmonoid.units,
      (u : F) - 1 ∈ principalLevelIdeal F a → u ∈ V :=
    fun u hu h => ⟨hu, hpow u hu h⟩
  have hT : HasTrivialCorootDefectsOn n hq hn hc' hk' (principalIwahoriLevel ha V hVO hV).V :=
    fun _ _ hij _ hx y _ =>
      steinbergPushout_rootCorootPowerDefect_eq_one hc ψ n hn hA H⁻¹ hψ hij hx.2 y
  have hD : ∀ (k : Fin r), ∀ u ∈ (principalIwahoriLevel ha V hVO hV).V,
      (u : F) - 1 ∈ (principalIwahoriLevel ha V hVO hV).𝔞 → ∀ b : Fˣ,
      rootCorootPowerDefect n hq hn hc' hk' (Fin.castSucc_lt_succ (i := k)).ne u b = 1 :=
    fun _ _ hu _ b =>
      steinbergPushout_rootCorootPowerDefect_eq_one hc ψ n hn hA H⁻¹ hψ _ hu.2 b
  let S := liftedIwahoriImage n hq hn hc' hk' (principalIwahoriLevel ha V hVO hV) hT hD
  let s := liftedIwahoriSection n hq hn hc' hk' (principalIwahoriLevel ha V hVO hV) hT hD
  have hs : ∀ u : S, (s u).right = u.val :=
    liftedIwahoriSection_projects n hq hn hc' hk' (principalIwahoriLevel ha V hVO hV) hT hD
  have hO : IsOpen ((FML.ringOfIntegers F : Subring F) : Set F) :=
    Valuation.isOpen_integer (v := ValuativeRel.valuation F)
  let K : OpenSubgroup (GeneralLinear r F) :=
    GeneralLinearGroup.integralOpenSubgroup (Fin r) (FML.ringOfIntegers F) hO ⊓
      ((Conductor.principalLevelOpenSubgroup F r a).comap (toGL.comp determinantEmbedding)
        (Matrix.SpecialLinearGroup.continuous_toGL.comp continuous_determinantEmbedding) ⊓
      determinantPowerOpenSubgroup n hn r)
  have hK : K.toSubgroup ≤ S.comap determinantEmbedding := fun g hg =>
    mem_liftedIwahoriImage_of_principal n hq hn hc' hk' ha hVO hV hT hD _ hg.2.1
  have hb (g h : K) :
      H (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1 := by
    obtain ⟨x, hx⟩ : GeneralLinear.determinant g.val ∈ (powMonoidHom (α := Fˣ) n).range :=
      g.property.2.2
    rw [← hx, powMonoidHom_apply, map_pow, MonoidHom.pow_apply, hA]
  let t := determinantTwistedPullbackSplitting σP determinantEmbedding H (c + 1) hK s hs hb
  let E := steinbergKPCocycle_equiv hc ψ n hn hA H c
  let t' : K →* (steinbergKPCocycle hc ψ n hn hA H c).Extension :=
    E.symm.toMonoidHom.comp t.val
  have ht' (u : K) : projection _ (t' u) = u.val :=
    (congrArg NormalizedTwoCocycle.Extension.right (E.apply_symm_apply (t.val u))).trans
      (t.property u)
  let σ := steinbergKPCocycle hc ψ n hn hA H c
  exact ⟨LocalSplitData.ofPowerMapOpenAtOne (localFieldPowerMapOpenAtOne_generalLinear n hn r)
    σ.ker_projection_le_center (σ.ker_projection_pow n hA) K t' ht', fun g hg => hg.1⟩

end Assembly

end Langlands.KazhdanPatterson
