import Langlands.Covering.KazhdanPatterson.KPInducingSegmentOrder
import Langlands.Covering.KazhdanPatterson.KPInducingTwist
import Langlands.Covering.KazhdanPatterson.KPInducingScalarNecessity
import Langlands.Covering.KazhdanPatterson.KPWeakSupportScalarValues

/-! # Excluding several inducing segments -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection sectionMap)
open ValuativeRel (valuation)
open MeasureTheory CategoryTheory

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)} {r : ℕ}

local notation "G" => (fun r : ℕ => CentralTwoCocycle.pointwiseMul (K r) (determinantTwist H c))

private theorem first_ge_one (d : KPMultisegmentOrdering.{u,u} hn hA K H c D ε r)
    (hd : 0 < d.length) (a : Fˣ) (t : ℝ) (ht : 0 < t)
    (ho : Antitone fun i => weight a t (d.segments i))
    (hp : t ^ r * ‖∏ i, segmentScalarProduct a (d.segments i)‖ = 1) :
    1 ≤ t ^ (d.segments ⟨0, hd⟩).val.degree * ‖segmentScalarProduct a (d.segments ⟨0, hd⟩)‖ := by
  let b : Fin d.length := ⟨0, hd⟩
  let f (i : Fin d.length) := t ^ (d.segments i).val.degree * ‖segmentScalarProduct a (d.segments i)‖
  have hf (i) : 0 ≤ f i := mul_nonneg (pow_nonneg ht.le _) (norm_nonneg _)
  have hprod : ∏ i, f i = 1 := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← norm_prod, d.degree_sum]
    exact hp
  change 1 ≤ f b
  by_contra! hlt
  have hw : weight a t (d.segments b) < 1 := by
    by_contra! h
    have he := one_le_pow₀ h (n := (d.segments b).val.length)
    rw [weight_pow] at he
    exact (not_lt_of_ge he) (pow_lt_one₀ (hf b) hlt (by decide))
  have hle (i : Fin d.length) : f i ≤ 1 := by
    have h := (ho (show b ≤ i from Nat.zero_le _)).trans_lt hw
    have he := pow_lt_one₀ (weight_nonneg a t _) h (d.segments i).val.length_pos.ne'
    rw [weight_pow] at he
    by_contra! hi
    exact (not_lt_of_ge (one_le_pow₀ hi.le)) he
  have hrest : (∏ i ∈ Finset.univ.erase b, f i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hf i) (fun i _ => hle i)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b)] at hprod
  exact (ne_of_lt ((mul_le_of_le_one_right (hf b) hrest).trans_lt hlt)) hprod

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem ordered_scalar (n : ℕ) [NeZero n] {k : ℕ} (hk : 1 < k) (u : Fˣ) (hu : valuation F (u : F) < 1) :
    let b : Fin k := ⟨0, by omega⟩
    let a : Fin k → Fˣ := Pi.mulSingle b (u ^ n)
    Monotone (fun i => valuation F (a i : F)) ∧ valuation F (a b : F) < 1 ∧ a ⟨1, hk⟩ = 1 := by
  intro b a
  have hb : valuation F (a b : F) < 1 := by
    simp only [a, Pi.mulSingle_eq_same, Units.val_pow_eq_pow_val, map_pow]
    exact pow_lt_one₀ zero_le hu (NeZero.ne n)
  have he (i : Fin k) (h : i ≠ b) : a i = 1 := Pi.mulSingle_eq_of_ne h _
  refine ⟨?_, hb, he _ (by simp [b, Fin.ext_iff])⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  have hj : j ≠ b := ne_of_gt (lt_of_le_of_lt (show b ≤ i from Nat.zero_le _) h)
  dsimp only
  rw [he j hj, Units.val_one, map_one]
  by_cases hi : i = b
  · exact hi ▸ hb.le
  · rw [he i hi, Units.val_one, map_one]

private theorem powered_action (s : ℕ) (X : KPGenuineSmoothRep.{u,u} (G s) (D s).topology ε)
    (hX : letI := (D s).topology; X.obj.IsIrreducible) (a : Fˣ) :
    letI := (D s).topology
    ∀ v : X.obj, X.obj.representation (coverScalarPower (G s) n a) v =
      ((ε.val (coverScalarPower (G s) n a).left : ℂ) * kpScalarPowerValue X a) • v := by
  let : TopologicalSpace (G s).Extension := (D s).topology
  let z := coverScalarPower (G s) n a
  have hz : inl (G s) z.left * scalarPowerLift (G s) n a = z := by
    have he := inl_mul_sectionMap (G s) z
    change inl (G s) z.left * sectionMap (G s) (projection (G s) z) = z at he
    rw [show projection (G s) z = _ from projection_coverScalarPower _ n a] at he
    exact he
  have he := (scalarPowerClassValue_acts G D n (fun x => Subtype.ext x.property) s a X.obj hX).2
  intro v
  exact (congrArg (fun x => X.obj.representation x v) hz.symm).trans (by
    rw [map_mul, Module.End.mul_apply, he, X.property, smul_smul]; rfl)

set_option maxHeartbeats 1800000 in
/-- The first-block test excludes any second block in a product of segment heads
whose weights decrease and which contains the square-integrable twist source. -/
theorem length_one
    (hcmp : ∀ {s : ℕ}, 0 < s → ∀ B : BlockShape s, ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => K (B.size i)) H c) (G s)
      (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F), ∀ g, m.cochain g = 1)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a)
    (htorus : ∀ s (t v : Fin s → Fˣ), G s (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hr : 0 < r) (d : KPMultisegmentOrdering.{u,u} hn hA K H c D ε r) (hd : 0 < d.length)
    (a : Fˣ) (ha : valuation F (a : F) < 1) (t : ℝ) (ht : 0 < t)
    (ho : Antitone fun i => weight a t (d.segments i))
    (ω : Subgroup.center (G r).Extension →* ℂˣ)
    (P X : KPGenuineSmoothRep.{u,u} (G r) (D r).topology ε) (hP : d.IsCosocleProduct ω P)
    (χ : (G r).Extension →* ℂˣ) (ht₀ : ‖(χ (scalarPowerLift (G r) n a) : ℂ)‖ = t ^ r)
    (ht₁ : ∀ (B : BlockShape r) (i : Fin B.length) (x : (G r).Extension),
      projection (G r) x = B.blockScalar F (Pi.mulSingle i (a ^ n)) → ‖(χ x : ℂ)‖ = t ^ B.size i) :
    letI := (D r).topology
    letI := (D r).isTopologicalGroup
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (haar : Measure Q) [haar.IsHaarMeasure] (hχ : IsOpen (χ.ker : Set (G r).Extension)),
      (X.obj.twist χ hχ).IsSquareIntegrableModuloCenter haar →
      ∀ j : X.obj.representation.IntertwiningMap P.obj.representation,
      (∃ v, j v ≠ 0) → d.length = 1 := by
  cases r with
  | zero => omega
  | succ k =>
    let r := k + 1
    let : TopologicalSpace (G r).Extension := (D r).topology
    let : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
    let Q := (G r).Extension ⧸ Subgroup.center (G r).Extension
    let : MeasurableSpace Q := borel Q
    let : BorelSpace Q := ⟨rfl⟩
    intro _ haar _ hχ hsq j hj
    by_contra hne
    have hl : 1 < d.length := by omega
    obtain ⟨v, hv⟩ := hj
    have hp : ‖(χ (scalarPowerLift (G r) n a) : ℂ)‖ *
        ‖(ω ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩ : ℂ)‖ = 1 := by
      let z : Subgroup.center (G r).Extension :=
        ⟨scalarPowerLift (G r) n a, scalarPowerLift_mem_center (G r) n hA a⟩
      obtain ⟨U, -⟩ := hsq
      have he := congrArg (fun w : X.obj => j w) (U.acts z v)
      change j ((χ z.val : ℂ) • X.obj.representation z.val v) = j ((U.character z : ℂ) • v) at he
      have hact : P.obj.representation z.val (j v) = (ω z : ℂ) • j v := hP.hasCentralCharacter z _
      rw [map_smul, j.isIntertwining, hact, smul_smul, map_smul] at he
      change ‖(χ z.val : ℂ)‖ * ‖(ω z : ℂ)‖ = 1
      rw [← norm_mul, smul_left_injective ℂ hv he, U.norm_eq_one]
    rcases hP with ⟨hd', π, hπ, m, τ, hτ, ⟨e⟩⟩ | ⟨h0, -⟩
    · let B := d.shape
      let κ := fun i => K (B.size i)
      let Dᵢ := fun i => D (B.size i)
      have hi (i : Fin B.length) : letI := (Dᵢ i).topology; (π i).obj.IsIrreducible := by
        obtain ⟨ωᵢ, hh⟩ := hπ i
        exact (d.segments i).head_isIrreducible ωᵢ (π i) hh
      have hval (i : Fin B.length) : kpScalarPowerValue (π i) a =
          segmentScalarProduct a (d.segments i) := by
        obtain ⟨ωᵢ, hh⟩ := hπ i
        exact (d.segments i).kpScalarPowerValue_of_head hcmp hskew hrad htorus ωᵢ (π i) hh a
      obtain ⟨m', hm'⟩ := hcmp hr B
      have hτ' := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (G r) hn (D r) ε
        κ H c m m' hA Dᵢ hd' π ω τ).mp hτ
      rw [ht₀, hτ'.character_scalarPowerLift_eq_prod hn K H c D ε hA B hd' π hi m' hm' ω τ a,
        Finset.prod_congr rfl (fun i _ => hval i)] at hp
      have hfirst := first_ge_one d hd a t ht ho hp
      let b : Fin B.length := ⟨0, hd⟩
      let z := coveredLeviBlockScalarPower B (G r) κ H c m n b a
      let g : Subgroup.center (leviPreimage B (G r)) :=
        ⟨z, coveredLeviBlockScalarPower_mem_center B (G r) κ H c m n hA b a⟩
      have hg := (projection_coveredLeviBlockScalarPower B (G r) κ H c m n b a).trans
        (block_projection B b _)
      have hact := hτ.blockScalarPower_action B n (G r) hn (D r) ε κ H c m hA Dᵢ hd' b a _
        (powered_action (B.size b) (π b) (hi b) a)
      have hmon := ordered_scalar n hl a ha
      let E := SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e)
      have hlt := strict_bound (G r) (D r) hn B ε X τ g _ hg hmon.1 b ⟨1, hl⟩ hmon.2.1
        hmon.2.2 χ _ haar hχ hsq (E.toIntertwiningMap.comp j)
        ⟨v, fun h => hv (E.injective (h.trans (map_zero E).symm))⟩ hact
      rw [norm_mul, ht₁ B b _ hg, norm_mul,
        norm_coverScalarPower_coefficient hn K H c ε hA, one_mul, hval] at hlt
      exact (not_lt_of_ge hfirst) hlt
    · omega

end Langlands.KazhdanPatterson.InducingScalar
