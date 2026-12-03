import Langlands.Representation.Aubert.General.SecondAdjointnessCell
import Langlands.Representation.Jacquet.StablePairingAsymptotics

/-! # Detecting opposite-parabolic cell vectors in quotient Jacquet modules -/

noncomputable section

namespace Langlands.Aubert.General

open CategoryTheory

universe uG uV uW

section Coinvariants

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W}

/-- A nonzero image of `v` stays nonzero in the coinvariants if arbitrarily contracting
translates of `v` average to nonzero multiples of `v` at the chosen compact open level. -/
theorem jacquet_mk_intertwiner_ne_zero_of_contraction
    (hρ : IsSmooth ρ) (hσ : IsSmooth σ) (U : Subgroup G)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (q : ρ.IntertwiningMap σ) (v : V) (hq : q v ≠ 0)
    (hd : ∀ F : Finset G, (F : Set G) ⊆ U →
      ∃ (a : G) (z : ℂ), z ≠ 0 ∧ (∀ n ∈ F, a * n * a⁻¹ ∈ K) ∧
        Compact.averageMap ρ hρ K hK (ρ a v) = z • v) :
    Jacquet.Localization.mk σ U 1 (q v) ≠ 0 := by
  intro hz
  have hr := (Jacquet.Localization.mk_eq_zero σ U 1 (q v)).mp hz
  rw [Jacquet.Localization.relations_one] at hr
  obtain ⟨F, hF, kill⟩ := Jacquet.exists_finset_averageMap_apply_eq_zero σ hσ U K hK
    hr
  obtain ⟨a, z, hz0, ha, havg⟩ := hd F hF
  have hqavg := LinearMap.congr_fun (Compact.averageMap_commute ρ σ hρ hσ K hK q) (ρ a v)
  change q (Compact.averageMap ρ hρ K hK (ρ a v)) =
    Compact.averageMap σ hσ K hK (q (ρ a v)) at hqavg
  rw [havg, map_smul, q.isIntertwining ρ σ a v, kill a ha] at hqavg
  exact (smul_ne_zero hz0 hq) hqavg

end Coinvariants

section Cell

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M N U : Subgroup G}
  (h : IsSemidirectDecomposition P M N) (hN : IsClosed (N : Set G))

/-- The compact open levels at which the sections on `P K` are supported in the
open cell `P U`, with the right factor taken in `K ∩ U`. -/
def IsOppositeCellLevel (P U : Subgroup G) (K : OpenSubgroup G) : Prop :=
  ∀ k ∈ K, ∃ p ∈ P, ∃ u ∈ U, u ∈ K ∧ k = p * u

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] in
private theorem oppositeCellFactor_unique
    (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    {p p' u u' : G} (hp : p ∈ P) (hp' : p' ∈ P) (hu : u ∈ U) (hu' : u' ∈ U)
    (he : p * u = p' * u') : u = u' := by
  have hrel : p'⁻¹ * p = u' * u⁻¹ := by
    calc
      p'⁻¹ * p = p'⁻¹ * (p * u) * u⁻¹ := by group
      _ = p'⁻¹ * (p' * u') * u⁻¹ := by rw [he]
      _ = u' * u⁻¹ := by group
  have hmem : p'⁻¹ * p ∈ U := by
    rw [hrel]
    exact U.mul_mem hu' (U.inv_mem hu)
  have h1 := hPU _ (P.mul_mem (P.inv_mem hp') hp) hmem
  exact (mul_inv_eq_one.mp (hrel.symm.trans h1)).symm

variable (A : SmoothRep.{0, uG, uV} ℂ M)

/-- Scaling the value of a compact open cell scales its section. -/
theorem cellFunction_smul (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (t : A) (z : ℂ)
    (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup)
    (hz : z • t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    cellFunction h hN A K hK (z • t) hz = z • cellFunction h hN A K hK t ht := by
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro x
  change Induction.eval P (inducingRepresentation h hN A)
    (cellFunction h hN A K hK (z • t) hz) x =
      z • Induction.eval P (inducingRepresentation h hN A) (cellFunction h hN A K hK t ht) x
  by_cases hx : ∃ p : P, ∃ k : K, x = (p : G) * (k : G)
  · obtain ⟨p, k, rfl⟩ := hx
    rw [cellFunction_apply, cellFunction_apply, map_smul]
  · rw [cellFunction_eq_zero A K hK _ hz _ hx, cellFunction_eq_zero A K hK _ ht _ hx, smul_zero]

/-- The cell sections at a fixed level add with their values at the identity. -/
theorem cellFunction_add (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (t s : A)
    (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup)
    (hs : s ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    cellFunction h hN A K hK (t + s) (Submodule.add_mem _ ht hs) =
      cellFunction h hN A K hK t ht + cellFunction h hN A K hK s hs := by
  apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
  intro x
  change Induction.eval P (inducingRepresentation h hN A)
    (cellFunction h hN A K hK (t + s) _) x =
      Induction.eval P (inducingRepresentation h hN A) (cellFunction h hN A K hK t ht) x +
      Induction.eval P (inducingRepresentation h hN A) (cellFunction h hN A K hK s hs) x
  by_cases hx : ∃ p : P, ∃ k : K, x = (p : G) * (k : G)
  · obtain ⟨p, k, rfl⟩ := hx
    rw [cellFunction_apply, cellFunction_apply, cellFunction_apply, map_add]
  · rw [cellFunction_eq_zero A K hK _ _ _ hx, cellFunction_eq_zero A K hK _ ht _ hx,
      cellFunction_eq_zero A K hK _ hs _ hx, add_zero]

/-- Refining the compact open level preserves the fixed-vector condition. -/
theorem cell_fixed_of_level_le {K L : OpenSubgroup G} (hLK : L ≤ K)
    {t : A} (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup) :
    t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P L 1).toSubgroup := by
  intro p
  have hp : (p : P).val ∈ L := by
    have hp := (Induction.mem_conjOpenSubgroup (P := P) (K := L) (i := 1)).mp p.property
    simpa only [inv_one, one_mul, mul_one] using hp
  exact ht ⟨p, Induction.mem_conjOpenSubgroup.mpr (by simpa using hLK hp)⟩

set_option maxHeartbeats 1500000 in
/-- When a Levi element contracts `K ∩ U` into itself and acts by a scalar on the
inducing vector, averaging its translate of the cell function over `K` multiplies
the cell function by a nonzero scalar. -/
theorem average_translate_cellFunction_eq_smul
    (hU : IsClosed (U : Set G)) (hPU : ∀ x : G, x ∈ P → x ∈ U → x = 1)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (hfac : IsOppositeCellLevel P U K)
    (t : A) (ht : t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup)
    (a : P) (haN : a.val ∈ Subgroup.normalizer (U : Set G))
    (ha : ∀ u ∈ U, u ∈ K → a.val * u * a.val⁻¹ ∈ K)
    (z : ℂ) (hz : z ≠ 0) (hzt : inducingRepresentation h hN A a t = z • t) :
    let X := (normalizedInductionFunctor.{uG, uV} h hN).obj A
    ∃ c : ℂ, c ≠ 0 ∧ Compact.averageMap X.representation X.isSmooth K hK
      (X.representation a.val (cellFunction h hN A K hK t ht)) =
        c • cellFunction h hN A K hK t ht := by
  classical
  let X := (normalizedInductionFunctor.{uG, uV} h hN).obj A
  let C := (MulAut.conj a.val).symm.toMonoidHom
  have hC : Continuous C := by
    change Continuous (fun x : G => a.val⁻¹ * x * a.val)
    fun_prop
  let L := K ⊓ K.comap C hC
  have hLK : L ≤ K := inf_le_left
  have hL : IsCompact (L : Set G) :=
    hK.inter_right (K.isClosed.preimage hC)
  have hfacL : IsOppositeCellLevel P U L := by
    intro x hx
    obtain ⟨p, hp, u, hu, huK, hxu⟩ := hfac x hx.1
    obtain ⟨p', hp', u', hu', hu'K, hx'⟩ := hfac (C x) hx.2
    have hp'a := P.mul_mem (P.mul_mem a.property hp') (P.inv_mem a.property)
    have hu'a := (Subgroup.mem_normalizer_iff.mp haN u').mp hu'
    have hex : x = (a.val * p' * a.val⁻¹) * (a.val * u' * a.val⁻¹) := by
      change a.val⁻¹ * x * a.val = p' * u' at hx'
      calc
        x = a.val * (a.val⁻¹ * x * a.val) * a.val⁻¹ := by group
        _ = _ := by rw [hx']; group
    have he := oppositeCellFactor_unique hPU hp hp'a hu hu'a (hxu.symm.trans hex)
    refine ⟨p, hp, u, hu, ⟨huK, ?_⟩, hxu⟩
    change a.val⁻¹ * u * a.val ∈ K
    rw [he]
    convert hu'K using 1
    group
  have htK' : z • t ∈ fixedVectors (inducingRepresentation h hN A)
      (Induction.conjOpenSubgroup P K 1).toSubgroup := Submodule.smul_mem _ z ht
  have htL' := cell_fixed_of_level_le h hN A hLK htK'
  let v := cellFunction h hN A K hK t ht
  let w := cellFunction h hN A L hL (z • t) htL'
  have htranslate : X.representation a.val v = w := by
    apply Induction.FiniteProductTensorBijective.smoothFunctions_ext
    intro x
    change Induction.eval P (inducingRepresentation h hN A) v (x * a.val) =
      Induction.eval P (inducingRepresentation h hN A) w x
    by_cases hx : ∃ p : P, ∃ k : L, x = (p : G) * (k : G)
    · obtain ⟨p, k, rfl⟩ := hx
      let k' : K := ⟨C k.val, k.property.2⟩
      have he : (p : G) * k.val * a.val = (p * a : P).val * k'.val := by
        change (p : G) * k.val * a.val = ((p : G) * a.val) * (a.val⁻¹ * k.val * a.val)
        group
      rw [he, cellFunction_apply, cellFunction_apply, map_mul, Module.End.mul_apply, hzt]
    · have hnx : ¬ ∃ p : P, ∃ k : K, x * a.val = (p : G) * (k : G) := by
        rintro ⟨p, k, hk⟩
        obtain ⟨p', hp', u, hu, huK, hku⟩ := hfac k.val k.property
        let u' : L := ⟨a.val * u * a.val⁻¹, ha u hu huK, by
          change a.val⁻¹ * (a.val * u * a.val⁻¹) * a.val ∈ K
          convert huK using 1
          group⟩
        apply hx
        refine ⟨p * ⟨p', hp'⟩ * a⁻¹, u', ?_⟩
        calc
          x = x * a.val * a.val⁻¹ := by group
          _ = _ := by
            rw [hk, hku]
            change (p : G) * (p' * u) * a.val⁻¹ =
              ((p : G) * p' * a.val⁻¹) * (a.val * u * a.val⁻¹)
            group
      rw [cellFunction_eq_zero A K hK _ ht _ hnx, cellFunction_eq_zero A L hL _ htL' _ hx]
  let Q := ↥(K.toSubgroup ⊓ U) ⧸ L.toSubgroup.subgroupOf (K.toSubgroup ⊓ U)
  let : CompactSpace ↥(K.toSubgroup ⊓ U) := isCompact_iff_compactSpace.mp (by
    rw [Subgroup.coe_inf]
    exact hK.inter_right hU)
  let : Finite Q := Subgroup.quotient_finite_of_isOpen _
    (Subgroup.subgroupOf_isOpen _ _ L.isOpen)
  let : Fintype Q := Fintype.ofFinite Q
  have hsum : cellFunction h hN A K hK (z • t) htK' =
      ∑ q : Q, X.representation ((Quotient.out q : ↥(K.toSubgroup ⊓ U)) : G) w :=
    cellFunction_eq_sum A hPU hLK hL hK hfacL hfac (z • t) htL' htK'
  let avg := Compact.averageMap X.representation X.isSmooth K hK
  have hh := congrArg avg hsum
  rw [Compact.averageMap_id _ _ _ _ _ (cellFunction_mem_fixedVectors A K hK _ htK'),
    map_sum] at hh
  have hs : ∀ q : Q,
      avg (X.representation ((Quotient.out q : ↥(K.toSubgroup ⊓ U)) : G) w) = avg w :=
    fun q => Jacquet.averageMap_apply_of_mem _ _ K hK (Quotient.out q).property.1 w
  rw [cellFunction_smul h hN A K hK t z ht htK', Finset.sum_congr rfl fun q _ => hs q,
    Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ] at hh
  have hn : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨(Fintype.card Q : ℂ)⁻¹ * z, mul_ne_zero (inv_ne_zero hn) hz, ?_⟩
  change avg (X.representation a.val v) = _
  calc
    avg (X.representation a.val v) = avg w := congrArg avg htranslate
    _ = (Fintype.card Q : ℂ)⁻¹ • ((Fintype.card Q : ℂ) • avg w) := by
      rw [smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ = _ := by rw [← hh, smul_smul]

end Cell

end Langlands.Aubert.General
