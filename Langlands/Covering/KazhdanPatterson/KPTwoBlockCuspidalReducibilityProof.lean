import Langlands.Covering.KazhdanPatterson.CoverTwoBlockReducibility
import Langlands.Covering.KazhdanPatterson.KPTwoCuspidalProductInputStatements
import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorCuspidality
import Langlands.Covering.KazhdanPatterson.KPStandardLeviCuspidality
import Langlands.Covering.KazhdanPatterson.KPRealPowerTwistComparisons
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.Whittaker.Iwasawa

/-! # Reducibility of a product of two quasicuspidal genuine representations

Proof of `KPTwoBlockCuspidalReducibilityStatement`, Renard's VII.1.3 for the covered Levi of a
two-block shape of a Kazhdan–Patterson cover, as used by Kaplan, Lapid and Zou in the proof of
their Proposition 6.10(1). The ordered shape `(r₁, r₂)` is the standard shape omitting the simple
root `r₁ - 1`. A metaplectic tensor product of quasicuspidal factors is quasicuspidal. After a
twist by a real power of the determinant, its real block exponents satisfy the normalization
of `kpTwoBlock_reducible_core`, which then gives the conclusion.
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Shape

/-- The standard shape with all simple roots but one has two blocks. -/
theorem kpRootShape_erase_length {r : ℕ} (a : Fin (r - 1)) :
    (kpRootShape r (Finset.univ.erase a)).length = 2 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := a.isLt; omega⟩
  exact maximalShape_length (s := s) a

/-- The sizes of the two blocks of the standard shape with all simple roots but `a`. -/
theorem kpRootShape_erase_size {r : ℕ} (a : Fin (r - 1))
    (i : Fin (kpRootShape r (Finset.univ.erase a)).length) :
    (kpRootShape r (Finset.univ.erase a)).size i =
      if i.val = 0 then a.val + 1 else r - 1 - a.val := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := a.isLt; omega⟩
  exact (size_maximalShape (s := s) a i).trans (by simp)

/-- The ordered two-block shape `(r₁, r₂)` is the standard shape whose simple roots are all
but the `r₁`-th. -/
theorem kpRootShape_erase_eq_twoBlocks {r₁ r₂ : ℕ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (a : Fin (r₁ + r₂ - 1)) (ha : a.val + 1 = r₁) :
    kpRootShape (r₁ + r₂) (Finset.univ.erase a) = Shahidi.twoBlocks r₁ r₂ h₁ h₂ := by
  refine GeneralLinear.BlockShape.ext_of_size (kpRootShape_erase_length a) fun i => ?_
  rw [kpRootShape_erase_size]
  have hi : i.val < 2 := kpRootShape_erase_length a ▸ i.isLt
  by_cases h0 : i.val = 0
  · rw [ite_eq_left h0]
    have : Fin.cast (kpRootShape_erase_length a) i = 0 := Fin.ext h0
    rw [this]
    exact ha
  · rw [ite_eq_right h0]
    have : Fin.cast (kpRootShape_erase_length a) i = 1 := Fin.ext (by simp; omega)
    rw [this]
    change r₁ + r₂ - 1 - a.val = r₂
    omega

end Shape

section Uniformizer

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A uniformizing element whose `n`-th power, `n ≠ 0`, is not `1` and has normalized absolute
value strictly between `0` and `1`. -/
theorem exists_uniformizingElement_pow_abs (n : ℕ) (hn0 : n ≠ 0) :
    ∃ ϖ : Fˣ, GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ ∧
      ϖ ^ n ≠ 1 ∧ 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) ∧
      LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1 := by
  let ϖ := LocalField.uniformizer F
  have hϖ0 : ϖ ≠ 0 := LocalField.uniformizer_ne_zero F
  let v := ValuativeRel.valuation F
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
  have heϖ : e (v ϖ) = WithZero.exp (-1) := by
    have h := LocalField.ord_uniformizer F
    rw [FML.ord_of_ne_zero F hϖ0, ← WithTop.coe_one, WithTop.coe_inj] at h
    change -WithZero.log (e (v ϖ)) = 1 at h
    have hv : e (v ϖ) ≠ 0 := by simpa [e, v] using hϖ0
    rw [← WithZero.exp_log hv, show WithZero.log (e (v ϖ)) = -1 by omega]
  have hπ : GeneralLinear.Iwasawa.IsUniformizingElement v (Units.mk0 ϖ hϖ0) := by
    refine ⟨?_, fun x hx => ?_⟩
    · change v ϖ < 1
      rw [← e.strictMono.lt_iff_lt, heϖ, map_one, WithZero.exp_lt_one_iff]
      norm_num
    · have hv : e (v x) ≠ 0 := by simpa [e, v] using hx
      refine ⟨-WithZero.log (e (v x)), e.injective ?_⟩
      change e (v x) = e (v ϖ ^ (-WithZero.log (e (v x))))
      rw [map_zpow₀, heϖ, ← WithZero.exp_zsmul, smul_neg, smul_eq_mul, mul_one,
        neg_neg, WithZero.exp_log hv]
  have hq : (1 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have habs : LocalField.residueNormalizedAbsoluteValue F
      (((Units.mk0 ϖ hϖ0) ^ n : Fˣ) : F) = ((LocalField.residueCardinality F : ℝ)⁻¹) ^ n := by
    rw [Units.val_pow_eq_pow_val, map_pow, Units.val_mk0,
      LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
  have hpos : (0 : ℝ) < ((LocalField.residueCardinality F : ℝ)⁻¹) ^ n := by
    have : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by linarith
    positivity
  have hlt : ((LocalField.residueCardinality F : ℝ)⁻¹) ^ n < 1 :=
    pow_lt_one₀ (inv_nonneg.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq) hn0
  refine ⟨Units.mk0 ϖ hϖ0, hπ, fun h => ?_, habs ▸ hpos, habs ▸ hlt⟩
  rw [h, Units.val_one, map_one] at habs
  linarith

end Uniformizer

section Genuine

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

set_option maxHeartbeats 4000000 in
/-- **Renard VII.1.3 for a covered maximal Levi of block shape `B`.** If the normalized
induction of an irreducible quasicuspidal genuine representation `V` of the covered Levi of a
two-block shape `B` is reducible, the two blocks have equal size, and some `g` of the cover
normalizing the covered Levi without lying in it carries `V` to a real block determinant twist
of itself. -/
theorem kpTwoBlock_reducible_of_shape {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (hϖn : ϖ ^ n ≠ 1)
    (hN0 : 0 < LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F))
    (hN1 : LocalField.residueNormalizedAbsoluteValue F ((ϖ ^ n : Fˣ) : F) < 1)
    (a : Fin (r - 1)) {B : BlockShape r} (hB : kpRootShape r (Finset.univ.erase a) = B)
    (V : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hV : letI : TopologicalSpace σ.Extension := D.topology; V.obj.IsIrreducible)
    (hq : letI : TopologicalSpace σ.Extension := D.topology
      IsKPLeviQuasicuspidal σ D hn B V.obj.representation)
    (hred : ¬ letI : TopologicalSpace σ.Extension := D.topology
      ((kpNormalizedInduction σ D hn ε B).obj V).obj.IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    2 * (a.val + 1) = r ∧
      ∃ (g : σ.Extension) (hg : ∀ x ∈ leviPreimage B σ, g * x * g⁻¹ ∈ leviPreimage B σ),
        g ∉ leviPreimage B σ ∧
        ∃ (β : Fin B.length → ℝ) (T : V.obj ≃ₗ[ℂ] V.obj),
          ∀ (x : leviPreimage B σ) (v : V.obj),
            T (V.obj.representation x v) =
              ((coveredLeviBlockRealPowerCharacter B σ β x : ℂˣ) : ℂ) •
                V.obj.representation ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ (T v) := by
  subst hB
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by have := a.isLt; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : Fin s, b = a := ⟨a, rfl⟩
  let _ : TopologicalSpace σ.Extension := D.topology
  -- A real block twist with unitary central character.
  obtain ⟨χ, hopen, hact⟩ := exists_kpLeviCentralCharacter σ D hn
    (Finset.univ.erase b : Finset (Fin (s + 1 - 1))) V.obj hV
  obtain ⟨α, ⟨c⟩⟩ := exists_coveredLeviBlockRealPower_unitaryCentralCharacter σ D hn
    (Finset.univ.erase b : Finset (Fin (s + 1 - 1))) V.obj.representation χ hopen hact
  -- Normalization by a common real power of the determinant.
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ((s : ℝ) + 1) * t =
      ((b.val + 1 : ℕ) : ℝ) * α (maximalShapeFirst b) +
        ((s - b.val : ℕ) : ℝ) * α (maximalShapeSecond b) := by
    have hs : (s : ℝ) + 1 ≠ 0 := by positivity
    exact ⟨_, mul_div_cancel₀ _ hs⟩
  let W := (coveredLeviBlockRealPowerTwist (maximalShape b) σ D ε (fun _ => t)).obj V
  obtain ⟨α', hα'def⟩ : ∃ α' : Fin (maximalShape b).length → ℝ, α' = α - fun _ => t :=
    ⟨_, rfl⟩
  have hrep : twist (coveredLeviBlockRealPowerCharacter (maximalShape b) σ α')
      W.obj.representation =
        twist (coveredLeviBlockRealPowerCharacter (maximalShape b) σ α) V.obj.representation := by
    apply MonoidHom.ext
    intro x
    apply LinearMap.ext
    intro v
    change ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ α' x : ℂˣ) : ℂ) •
        (((coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t) x : ℂˣ) : ℂ) •
          V.obj.representation x v) =
      ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ α x : ℂˣ) : ℂ) •
        V.obj.representation x v
    have hmul : ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ α' x : ℂˣ) : ℂ) *
        ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t) x : ℂˣ) : ℂ) =
          ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ α x : ℂˣ) : ℂ) := by
      rw [← Units.val_mul, ← MonoidHom.mul_apply, ← coveredLeviBlockRealPowerCharacter_add,
        hα'def, sub_add_cancel]
    exact (smul_smul _ _ _).trans (congrArg (· • V.obj.representation x v) hmul)
  let c' : UnitaryCentralCharacter
      (twist (coveredLeviBlockRealPowerCharacter (maximalShape b) σ α') W.obj.representation) :=
    (congrArg (fun π => UnitaryCentralCharacter π) hrep).mpr c
  have hα' : ((b.val + 1 : ℕ) : ℝ) * α' (maximalShapeFirst b) +
      ((s - b.val : ℕ) : ℝ) * α' (maximalShapeSecond b) = 0 := by
    have hcast : ((b.val + 1 : ℕ) : ℝ) + ((s - b.val : ℕ) : ℝ) = (s : ℝ) + 1 := by
      rw [Nat.cast_sub b.isLt.le]
      push_cast
      ring
    rw [hα'def]
    simp only [Pi.sub_apply]
    linear_combination -ht - t * hcast
  have hρW : W.obj.IsIrreducible :=
    (isIrreducible_twist_iff _ V.obj.representation).mpr hV
  have hcW : IsKPStandardCuspidal σ D hn (Finset.univ.erase b : Finset (Fin (s + 1 - 1)))
      W.obj :=
    isKPStandardCuspidal_twist σ D hn _ V.obj
      (coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t))
      (isOpen_ker_coveredLeviBlockRealPowerCharacter _ σ D _)
      (fun _ _ x hx => coveredLeviBlockRealPowerCharacter_eq_one_of_mem_kpStandardUnipotent
        σ D hn _ x hx)
      (isKPStandardCuspidal_of_isKPLeviQuasicuspidal σ D hn _ V.obj hq)
  have hredW : ¬ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ
      (Finset.univ.erase b : Finset (Fin (s + 1 - 1))))).obj W.obj).IsIrreducible := by
    intro h
    apply hred
    apply (kpNormalizedInduction_isIrreducible_blockRealPowerTwist_const_iff σ D hn _ ε t V).mp
    have e := kpNormalizedInductionWholeLeviIso σ D hn ε
      (Finset.univ.erase b : Finset (Fin (s + 1 - 1))) W
    exact (isIrreducible_comp_continuousMulEquiv_iff _ (kpWholeLeviEquiv σ D)).mp
      (SmoothRep.isIrreducible_of_iso e.symm h)
  obtain ⟨hsize, g, hg, hgI, β, T, hT⟩ :=
    kpTwoBlock_reducible_core σ D hn hϖ hϖn hN0 hN1 b W.obj hρW hcW α' c' hα' hredW
  refine ⟨by omega, g, hg, hgI, β, T, fun x v => ?_⟩
  have hconj : coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t)
      ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ =
        coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t) x := by
    rw [coveredLeviBlockRealPowerCharacter_const]
    change kpRealPowerCharacter (projection σ) t (g * x.1 * g⁻¹) =
      kpRealPowerCharacter (projection σ) t x.1
    rw [map_mul, map_mul, map_inv, mul_comm (kpRealPowerCharacter (projection σ) t g),
      mul_inv_cancel_right]
  have key : ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t) x : ℂˣ) : ℂ) •
      T (V.obj.representation x v) =
        ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t) x : ℂˣ) : ℂ) •
          (((coveredLeviBlockRealPowerCharacter (maximalShape b) σ β x : ℂˣ) : ℂ) •
            V.obj.representation ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ (T v)) := by
    refine (T.map_smul _ _).symm.trans ?_
    refine (hT x v).trans ?_
    change ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ β x : ℂˣ) : ℂ) •
        (((coveredLeviBlockRealPowerCharacter (maximalShape b) σ (fun _ => t)
          ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ : ℂˣ) : ℂ) •
          V.obj.representation ⟨g * x.1 * g⁻¹, hg x.1 x.2⟩ (T v)) = _
    rw [hconj, smul_comm ((coveredLeviBlockRealPowerCharacter (maximalShape b) σ β x : ℂˣ) : ℂ)]
  exact smul_right_injective V.obj (Units.ne_zero _) key

end Genuine

set_option maxHeartbeats 1000000 in
/-- **Renard VII.1.3 for two-block covers (Kaplan, Lapid and Zou, proof of Proposition
6.10(1)).** -/
theorem kpTwoBlockCuspidalReducibility : KPTwoBlockCuspidalReducibilityStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H _ c hc ψ _ K G D ε r₁ r₂ h₁ h₂ ρ₁ ρ₂ _ _ hq₁ hq₂ B m ω τ hτ
    hred
  let : TopologicalSpace (G (r₁ + r₂)).Extension := (D (r₁ + r₂)).topology
  have hqτ : IsKPLeviQuasicuspidal (G (r₁ + r₂)) (D (r₁ + r₂)) hn B τ.obj.representation := by
    refine kpMetaplecticTensor_quasicuspidal (hτ := hτ) (hFactors := fun i => ?_)
    fin_cases i
    · exact hq₁
    · exact hq₂
  obtain ⟨hirr, -⟩ := hτ
  let a : Fin (r₁ + r₂ - 1) := ⟨r₁ - 1, by omega⟩
  have hB : kpRootShape (r₁ + r₂) (Finset.univ.erase a) = B :=
    kpRootShape_erase_eq_twoBlocks h₁ h₂ a (by change r₁ - 1 + 1 = r₁; omega)
  obtain ⟨ϖ, hϖ, hϖn, hN0, hN1⟩ := exists_uniformizingElement_pow_abs F n (NeZero.ne n)
  obtain ⟨hsize, g, hg, hgI, β, T, hT⟩ := kpTwoBlock_reducible_of_shape (G (r₁ + r₂))
    (D (r₁ + r₂)) hn ε hϖ hϖn hN0 hN1 a hB τ hirr hqτ hred
  refine ⟨?_, g, hg, hgI, β, T, fun x v => ?_⟩
  · change 2 * (r₁ - 1 + 1) = r₁ + r₂ at hsize
    omega
  · rw [hT x v, coe_coveredLeviBlockRealPowerCharacter]

end Langlands.KazhdanPatterson
