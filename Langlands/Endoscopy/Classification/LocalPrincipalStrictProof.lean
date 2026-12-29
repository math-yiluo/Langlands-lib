import Langlands.Endoscopy.Classification.LocalPrincipalStrict
import Langlands.Representation.Plancherel.SourceGammaIndexProduct
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Endoscopy.TwistedSpaceChart

/-! # Principal orbit transport at a strict level -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open MeasureTheory HarmonicAnalysis
open scoped NNReal ENNReal
universe g b

section Index
open Plancherel.SourceGammaIndexProduct
variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

/-- The intersection with the forward conjugate of the level. -/
private def forward (K : OpenSubgroup A) (t : A) : OpenSubgroup A :=
  K ⊓ OpenSubgroup.comap (MulAut.conj t⁻¹).toMonoidHom
    (by change Continuous (fun x : A => t⁻¹ * x * (t⁻¹)⁻¹); fun_prop) K

private theorem mem_forward {K : OpenSubgroup A} {t x : A} :
    x ∈ forward K t ↔ x ∈ K ∧ t⁻¹ * x * t ∈ K := by
  change x ∈ K ∧ t⁻¹ * x * (t⁻¹)⁻¹ ∈ K ↔ _
  rw [inv_inv]

/-- Conjugators in the level that preserve `K t` under twisted conjugation. -/
private def inside (K : OpenSubgroup A) (t : A) (σ : MulAut A) (hc : Continuous σ) :
    OpenSubgroup A :=
  K ⊓ OpenSubgroup.comap (σ.trans (MulAut.conj t)).toMonoidHom
    (by change Continuous (fun x : A => t * σ x * t⁻¹); fun_prop) K

private theorem mem_inside {K : OpenSubgroup A} {t x : A} {σ : MulAut A} {hc : Continuous σ} :
    x ∈ inside K t σ hc ↔ x ∈ K ∧ t * σ x * t⁻¹ ∈ K := Iff.rfl

variable {K : OpenSubgroup A} {L N B : Subgroup A} {t : A} {σ : MulAut A}

omit [IsTopologicalGroup A] in
/-- Factor the trace on the parabolic by eliminating the opposite component. -/
private theorem split_trace (F : Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t σ)
    (hB : B ⊓ (L ⊔ N) = ⊥) (x : A) (hx : x ∈ K.toSubgroup ⊓ (L ⊔ N)) :
    ∃ l ∈ K.toSubgroup ⊓ L, ∃ n ∈ K.toSubgroup ⊓ N, x = l * n := by
  have hf := F.factor 0
  rw [F.level_zero] at hf
  obtain ⟨b, hb, l, hl, n, hn, e⟩ := hf x hx.1
  have hp : l * n ∈ L ⊔ N := Subgroup.mul_mem_sup hl.2 hn.2
  have hb' : b ∈ L ⊔ N := by
    have h := (L ⊔ N).mul_mem hx.2 ((L ⊔ N).inv_mem hp)
    rwa [e, mul_assoc b, mul_inv_cancel_right] at h
  have h1 : b ∈ B ⊓ (L ⊔ N) := ⟨hb.2, hb'⟩
  rw [hB, Subgroup.mem_bot] at h1
  exact ⟨l, hl, n, hn, by rw [e, h1, one_mul]⟩

omit [IsTopologicalGroup A] in
private theorem upper_mem (F : Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t σ)
    (n : A) (hn : n ∈ K.toSubgroup ⊓ N) : t * n * t⁻¹ ∈ K :=
  F.level_le 1 (F.upper 0 n (by rw [F.level_zero]; exact hn))

private theorem split_forward (F : Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t σ)
    (hB : B ⊓ (L ⊔ N) = ⊥) (ht : t ∈ L) (hnorm : L ≤ Subgroup.normalizer (N : Set A))
    (x : A) (hx : x ∈ (forward K t).toSubgroup ⊓ (L ⊔ N)) :
    ∃ l ∈ (forward K t).toSubgroup ⊓ L, ∃ n ∈ (forward K t).toSubgroup ⊓ N, x = l * n := by
  obtain ⟨hxK, htx⟩ := mem_forward.mp hx.1
  have htP : t ∈ L ⊔ N := Subgroup.mem_sup_left ht
  have hp := (L ⊔ N).mul_mem ((L ⊔ N).mul_mem ((L ⊔ N).inv_mem htP) hx.2) htP
  obtain ⟨l, hl, n, hn, e⟩ := split_trace F hB _ ⟨htx, hp⟩
  have he : x = (t * l * t⁻¹) * (t * n * t⁻¹) := by
    calc x = t * (t⁻¹ * x * t) * t⁻¹ := by group
         _ = _ := by rw [e]; group
  have hu := upper_mem F n hn
  have hv : t * l * t⁻¹ ∈ K := by
    have h := K.mul_mem hxK (K.inv_mem hu)
    rwa [he, mul_inv_cancel_right] at h
  exact ⟨_, ⟨mem_forward.mpr ⟨hv, by simpa [mul_assoc] using hl.1⟩,
      L.mul_mem (L.mul_mem ht hl.2) (L.inv_mem ht)⟩,
    _, ⟨mem_forward.mpr ⟨hu, by simpa [mul_assoc] using hn.1⟩,
      (Subgroup.mem_normalizer_iff.mp (hnorm ht) n).mp hn.2⟩, he⟩

/-- The inverse twist of the opposite component belongs to the forward intersection. -/
private theorem forward_reps (F : Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t σ)
    (hL : ∀ x, σ x ∈ L ↔ x ∈ L) (hN : ∀ x, σ x ∈ N ↔ x ∈ N)
    (x : A) (hx : x ∈ K.toSubgroup) :
    ∃ p ∈ K.toSubgroup ⊓ (L ⊔ N), ∃ b ∈ (forward K t).toSubgroup, x = p * b := by
  have hf := F.factor 0
  rw [F.level_zero] at hf
  obtain ⟨b, hb, l, hl, n, hn, e⟩ := hf (σ x⁻¹) ((F.stable_initial _).mpr (K.inv_mem hx))
  have back (y : A) (hy : y ∈ K.toSubgroup) : σ.symm y ∈ K.toSubgroup :=
    (F.stable_initial _).mp (by rwa [σ.apply_symm_apply])
  have hp : σ.symm l * σ.symm n ∈ K.toSubgroup ⊓ (L ⊔ N) := by
    refine ⟨K.mul_mem (back _ hl.1) (back _ hn.1), ?_⟩
    apply (L ⊔ N).mul_mem
    · exact Subgroup.mem_sup_left ((hL _).mp (by rw [σ.apply_symm_apply]; exact hl.2))
    · exact Subgroup.mem_sup_right ((hN _).mp (by rw [σ.apply_symm_apply]; exact hn.2))
  have hb' : σ.symm b ∈ forward K t := mem_forward.mpr ⟨back _ hb.1,
    F.level_le 1 (F.lower 0 b (by rw [F.level_zero]; exact hb))⟩
  refine ⟨_, (K.toSubgroup ⊓ (L ⊔ N)).inv_mem hp, _, (forward K t).inv_mem hb', ?_⟩
  have he := congrArg σ.symm e
  rw [σ.symm_apply_apply, map_mul, map_mul] at he
  rw [← inv_inv x, he]
  group

private theorem forward_index (F : Jacquet.StrictIwahoriFiltration K.toSubgroup N L B t σ)
    (hB : B ⊓ (L ⊔ N) = ⊥) (ht : t ∈ L) (hnorm : L ≤ Subgroup.normalizer (N : Set A))
    (hLN : L ⊓ N = ⊥) (hL : ∀ x, σ x ∈ L ↔ x ∈ L) (hN : ∀ x, σ x ∈ N ↔ x ∈ N) :
    (forward K t).toSubgroup.relIndex K.toSubgroup =
      ((forward K t).toSubgroup ⊓ L).relIndex (K.toSubgroup ⊓ L) *
      ((forward K t).toSubgroup ⊓ N).relIndex (K.toSubgroup ⊓ N) := by
  have hIK : (forward K t).toSubgroup ≤ K.toSubgroup := fun _ hx => hx.1
  have hpn : L ⊔ N ≤ Subgroup.normalizer (N : Set A) := sup_le hnorm N.le_normalizer
  have hdis : ∀ l ∈ L, l ∈ N → l = 1 := by
    intro l hl hn
    have h : l ∈ L ⊓ N := ⟨hl, hn⟩
    rwa [hLN, Subgroup.mem_bot] at h
  rw [← relIndex_eq_of_forall_mem_mul hIK inf_le_left (forward_reps F hL hN)]
  refine Eq.trans ?_ (relIndex_inf_eq_mul le_sup_right le_sup_left
    (fun p hp n hn => (Subgroup.mem_normalizer_iff.mp (hpn hp) n).mp hn)
    hdis hIK (split_trace F hB) (split_forward F hB ht hnorm))
  apply relIndex_congr_inf
  rw [inf_assoc, inf_left_comm (L ⊔ N), inf_idem]

omit [TopologicalSpace A] [IsTopologicalGroup A] in
private theorem trace_index {D : Type*} [Group D] (i : D →* A) (I K : Subgroup A) :
    (I ⊓ i.range).relIndex (K ⊓ i.range) = (I.comap i).relIndex (K.comap i) := by
  rw [Subgroup.relIndex_comap, Subgroup.map_comap_eq, inf_comm i.range]
  apply relIndex_congr_inf
  rw [inf_assoc, inf_left_comm i.range, inf_idem]

end Index

section Volume
variable {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] (μ : Measure A) [μ.IsHaarMeasure]
    {K : OpenSubgroup A}

private theorem index_mass (hK : IsCompact (K : Set A)) (J : OpenSubgroup A) (hj : J ≤ K) :
    (J.toSubgroup.relIndex K.toSubgroup : ℝ) * μ.real (J : Set A) = μ.real (K : Set A) := by
  have h := Haar.relIndex_mul_measure μ K.toSubgroup J.toSubgroup hK K.isOpen J.isOpen hj
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, OpenSubgroup.coe_toSubgroup,
    measureReal_def] using congrArg ENNReal.toReal h

omit [MeasurableSpace A] [BorelSpace A] in
private theorem inside_compact (hK : IsCompact (K : Set A)) (t : A) (σ : MulAut A)
    (hc : Continuous σ) : IsCompact (inside K t σ hc : Set A) :=
  hK.of_isClosed_subset (inside K t σ hc).isClosed (fun _ hx => hx.1)

/-- Unimodularity and twist stability let us count the level of conjugators
using the forward intersection. -/
private theorem forward_mass [μ.IsMulRightInvariant] (hK : IsCompact (K : Set A))
    (t : A) (σ : MulAut A) (hc : Continuous σ) (hs : ∀ a, σ a ∈ K ↔ a ∈ K) :
    ((forward K t).toSubgroup.relIndex K.toSubgroup : ℝ) * μ.real (inside K t σ hc : Set A) =
      μ.real (K : Set A) := by
  have hsK : K.toSubgroup.map σ.toMonoidHom = K.toSubgroup := by
    ext x
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact (hs a).mpr ha
    · intro hx
      exact ⟨σ.symm x, (hs _).mp (by rwa [σ.apply_symm_apply]), σ.apply_symm_apply x⟩
  have he : (inside K t σ hc).toSubgroup = (forward K t⁻¹).toSubgroup.comap σ.toMonoidHom := by
    ext x
    change x ∈ inside K t σ hc ↔ σ x ∈ forward K t⁻¹
    rw [mem_inside, mem_forward, hs, inv_inv]
  have hj := index_mass μ hK (inside K t σ hc) (fun _ hx => hx.1)
  rw [he, Subgroup.relIndex_comap, hsK] at hj
  have hh := index_mass μ hK (forward K t⁻¹) (fun _ hx => hx.1)
  have hn : ((forward K t⁻¹).toSubgroup.relIndex K.toSubgroup : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at hh
    exact (Hecke.HeckeAlgebra.compactOpen_mass_pos μ K hK).ne hh
  have hv := mul_left_cancel₀ hn (hj.trans hh.symm)
  have hset : (forward K t : Set A) = (fun a => t⁻¹ * a) ⁻¹'
      ((fun a => a * t) ⁻¹' (forward K t⁻¹ : Set A)) := by
    ext a
    change a ∈ forward K t ↔ t⁻¹ * a * t ∈ forward K t⁻¹
    rw [mem_forward, mem_forward, inv_inv, show t * (t⁻¹ * a * t) * t⁻¹ = a by group, and_comm]
  have hm : μ.real (forward K t : Set A) = μ.real (forward K t⁻¹ : Set A) := by
    rw [measureReal_def, measureReal_def, hset, measure_preimage_mul, measure_preimage_mul_right]
  rw [hv, ← hm]
  exact index_mass μ hK (forward K t) (fun _ hx => hx.1)

end Volume

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ)

private theorem twist_continuous {A : Type*} [Group A] [TopologicalSpace A] {σ : MulAut A}
    (h : (TwistedSpace.ofAut σ).IsTopological) : Continuous σ := by
  have hr : Continuous (fun x : A => 1 * σ x) :=
    h.continuous_right.comp (continuous_const.prodMk continuous_id)
  simpa only [one_mul] using hr

private theorem twist_i (m : M.X) : θ (P.chart.i m) = P.chart.i (τ m) := by
  have h := P.chart.right 1 m
  change P.chart.j (1 * τ m) = P.chart.j 1 * θ (P.chart.i m) at h
  rw [one_mul, P.inclusion, P.inclusion, map_one, one_mul] at h
  exact h.symm

private theorem twist_range (x : G.X) :
    θ x ∈ P.chart.i.toMonoidHom.range ↔ x ∈ P.chart.i.toMonoidHom.range := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨τ.symm m, θ.injective ?_⟩
    change θ (P.chart.i (τ.symm m)) = θ x
    rw [twist_i, τ.apply_symm_apply]
    exact hm
  · rintro ⟨m, rfl⟩
    exact ⟨τ m, (twist_i P m).symm⟩

private theorem forward_level (K : OpenSubgroup G.X) (m : M.X) :
    (forward K (P.chart.i m)).toSubgroup.comap P.chart.i.toMonoidHom =
      (forward (P.level K) m).toSubgroup := by
  ext x
  change P.chart.i x ∈ forward K (P.chart.i m) ↔ x ∈ forward (P.level K) m
  rw [mem_forward, mem_forward]
  change _ ↔ P.chart.i x ∈ K ∧ P.chart.i (m⁻¹ * x * m) ∈ K
  rw [map_mul, map_mul, map_inv]

private theorem inside_level (K : OpenSubgroup G.X) (a m : M.X) :
    m ∈ inside (P.level K) a τ (twist_continuous P.chart.levi) ↔
      P.chart.i m ∈ inside K (P.chart.i a) θ (twist_continuous P.chart.ambient) := by
  rw [mem_inside, mem_inside, twist_i]
  change P.chart.i m ∈ K ∧ P.chart.i (a * τ m * a⁻¹) ∈ K ↔ _
  rw [map_mul, map_mul, map_inv]

private theorem radical_action (a : M.X) (u : P.chart.U) :
    (P.chart.adU a u).val = P.chart.i a * θ u.val * (P.chart.i a)⁻¹ := by
  rw [P.chart.restrict, P.inclusion]
  have he := (TwistedSpace.ofAut θ).right_eq_left_ad (P.chart.i a) u.val
  change P.chart.i a * θ u.val = (TwistedSpace.ofAut θ).ad (P.chart.i a) u.val * P.chart.i a at he
  rw [he, mul_inv_cancel_right]

/-- Count the radical cosets by applying the pushforward formula to the
intersection inside the radical. -/
private theorem radical_index {K : OpenSubgroup G.X} (hK : IsCompact (K : Set G.X))
    (a : M.X) (hN : ∀ u, θ u ∈ P.chart.U ↔ u ∈ P.chart.U) {B : Subgroup G.X}
    (F : Jacquet.StrictIwahoriFiltration K.toSubgroup P.chart.U P.chart.i.toMonoidHom.range
      B (P.chart.i a) θ) :
    (((forward K (P.chart.i a)).toSubgroup ⊓ P.chart.U).relIndex
      (K.toSubgroup ⊓ P.chart.U) : ℝ) = ((P.chart.root a : ℝ) ^ 2)⁻¹ := by
  let W := OpenSubgroup.comap P.chart.U.subtype continuous_subtype_val K
  let Q := OpenSubgroup.comap P.chart.U.subtype continuous_subtype_val (forward K (P.chart.i a))
  have hc : IsCompact (W : Set P.chart.U) :=
    P.chart.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hle : Q ≤ W := fun _ hu => hu.1
  have hpre : (P.chart.adU a) ⁻¹' (Q : Set P.chart.U) = (W : Set P.chart.U) := by
    ext u
    change (P.chart.adU a u).val ∈ forward K (P.chart.i a) ↔ u.val ∈ K
    rw [mem_forward, radical_action,
      show (P.chart.i a)⁻¹ * (P.chart.i a * θ u.val * (P.chart.i a)⁻¹) * P.chart.i a =
        θ u.val by group]
    exact ⟨fun hu => (F.stable_initial _).mp hu.2, fun hu =>
      ⟨upper_mem F _ ⟨(F.stable_initial _).mpr hu, (hN _).mpr u.property⟩,
        (F.stable_initial _).mpr hu⟩⟩
  have hscale : P.chart.du (W : Set P.chart.U) =
      ((P.chart.root a : ℝ≥0∞) ^ 2)⁻¹ * P.chart.du (Q : Set P.chart.U) := by
    have hm : Measurable (P.chart.adU a) := (P.chart.adU a).continuous.measurable
    rw [← hpre, ← Measure.map_apply hm Q.isOpen.measurableSet,
      P.chart.modulus, Measure.smul_apply, smul_eq_mul]
  have hscale' : P.chart.du.real (W : Set P.chart.U) =
      ((P.chart.root a : ℝ) ^ 2)⁻¹ * P.chart.du.real (Q : Set P.chart.U) := by
    rw [measureReal_def, measureReal_def, hscale, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_pow, ENNReal.coe_toReal]
  have hcQ := hc.of_isClosed_subset Q.isClosed hle
  have hn := (Hecke.HeckeAlgebra.compactOpen_mass_pos P.chart.du Q hcQ).ne'
  have hi : ((forward K (P.chart.i a)).toSubgroup ⊓ P.chart.U).relIndex
      (K.toSubgroup ⊓ P.chart.U) = Q.toSubgroup.relIndex W.toSubgroup := by
    have hi := trace_index P.chart.U.subtype (forward K (P.chart.i a)).toSubgroup K.toSubgroup
    rw [Subgroup.range_subtype] at hi
    exact hi
  rw [hi]
  exact mul_right_cancel₀ hn ((index_mass P.chart.du hc Q hle).trans hscale')

private theorem volume_relation [G.haar.IsMulRightInvariant] [M.haar.IsMulRightInvariant]
    {K : OpenSubgroup G.X} (hK : IsCompact (K : Set G.X)) (hV : IsCompact (P.level K : Set M.X))
    (a : M.X) (hs : P.StrictAt K a) :
    G.haar.real (inside K (P.chart.i a) θ (twist_continuous P.chart.ambient) : Set G.X) *
        M.haar.real (P.level K : Set M.X) =
      (P.chart.root a : ℝ) ^ 2 * G.haar.real (K : Set G.X) *
        M.haar.real (inside (P.level K) a τ (twist_continuous P.chart.levi) : Set M.X) := by
  obtain ⟨hn, hd, hN, ⟨B, hB, ⟨F⟩⟩, -⟩ := hs
  have hG := forward_mass G.haar hK (P.chart.i a) θ (twist_continuous P.chart.ambient)
    F.stable_initial
  have hτ (m : M.X) : τ m ∈ P.level K ↔ m ∈ P.level K := by
    change P.chart.i (τ m) ∈ K ↔ P.chart.i m ∈ K
    rw [← twist_i]
    exact F.stable_initial _
  have hM := forward_mass M.haar hV a τ (twist_continuous P.chart.levi) hτ
  have hi := forward_index F hB ⟨a, rfl⟩ hn hd (twist_range P) hN
  rw [trace_index P.chart.i.toMonoidHom, forward_level] at hi
  rw [hi, Nat.cast_mul, radical_index P hK a hN F] at hG
  have hr : (P.chart.root a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (P.chart.positive a).ne'
  rw [← hG, ← hM]
  change _ * (_ * _) = _ * ((((forward (P.level K) a).toSubgroup.relIndex
    (P.level K).toSubgroup : ℝ) * _) * _) * _
  field_simp

section Geometry
variable {K : OpenSubgroup G.X} {z h : M.X}

private theorem translate_mul (hz : z ∈ Subgroup.center M.X) (m : M.X) :
    P.chart.i (z * m) = P.chart.i (m * h⁻¹) * P.chart.i (z * h) := by
  rw [← map_mul, ← mul_assoc (m * h⁻¹), Subgroup.mem_center_iff.mp hz (m * h⁻¹)]
  rw [mul_assoc z, inv_mul_cancel_right]

private theorem translate_conj (hz : z ∈ Subgroup.center M.X) (p y : M.X) :
    (TwistedSpace.ofAut θ).conj (P.chart.i p) (P.chart.i (z * y)) =
      P.chart.i (z * (TwistedSpace.ofAut τ).conj p y) := by
  change (P.chart.i p)⁻¹ * P.chart.i (z * y) * θ (P.chart.i p) =
    P.chart.i (z * (p⁻¹ * y * τ p))
  rw [twist_i, ← map_inv, ← map_mul, ← map_mul, ← mul_assoc p⁻¹,
    Subgroup.mem_center_iff.mp hz p⁻¹, mul_assoc z, mul_assoc z]

private theorem compact_trace (hV : IsCompact (P.level K : Set M.X)) :
    IsCompact ((K.toSubgroup ⊓ P.chart.i.toMonoidHom.range : Subgroup G.X) : Set G.X) := by
  have he : ((K.toSubgroup ⊓ P.chart.i.toMonoidHom.range : Subgroup G.X) : Set G.X) =
      P.chart.i '' (P.level K : Set M.X) := by
    ext x
    constructor
    · rintro ⟨hx, m, rfl⟩
      exact ⟨m, hx, rfl⟩
    · rintro ⟨m, hm, rfl⟩
      exact ⟨hm, m, rfl⟩
  rw [he]
  exact hV.image P.chart.i.continuous

/-- Removing a conjugator in the level leaves a point of the translated Levi
coset. The removed conjugator belongs to the smaller subgroup `inside`. -/
private theorem reduce_to_levi (hK : IsCompact (K : Set G.X))
    (hV : IsCompact (P.level K : Set M.X)) (a : M.X) (hs : P.StrictAt K a)
    (x q : G.X) (hq : (TwistedSpace.ofAut θ).conj q x * (P.chart.i a)⁻¹ ∈ K) :
    ∃ l ∈ K.toSubgroup ⊓ P.chart.i.toMonoidHom.range,
      ∃ k ∈ inside K (P.chart.i a) θ (twist_continuous P.chart.ambient),
        (TwistedSpace.ofAut θ).conj (q * k⁻¹) x = l * P.chart.i a := by
  obtain ⟨hn, -, -, ⟨B, -, ⟨F⟩⟩, -⟩ := hs
  let t := P.chart.i a
  let w := (TwistedSpace.ofAut θ).conj q x
  have hw : w ∈ DoubleCoset.doubleCoset t (K.toSubgroup : Set G.X) (K.toSubgroup : Set G.X) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨w * t⁻¹, hq, 1, K.one_mem, by group⟩
  rw [F.doubleCoset_eq_twistedLeviSaturation hn hK (compact_trace P hV)
    (twist_continuous P.chart.ambient)] at hw
  obtain ⟨i, hi, m, hm, e⟩ := hw
  let l := θ.symm m
  have hl : l ∈ K.toSubgroup ⊓ P.chart.i.toMonoidHom.range :=
    ⟨(F.stable_initial _).mp (by rw [θ.apply_symm_apply]; exact hm.1),
      (twist_range P _).mp (by rw [θ.apply_symm_apply]; exact hm.2)⟩
  let k := l * i
  have hk : k ∈ K := K.mul_mem hl.1 hi
  have he : k⁻¹ * (l * t) * θ k = w := by
    change (l * i)⁻¹ * (l * t) * θ (l * i) = w
    rw [map_mul, show θ l = m from θ.apply_symm_apply m, ← e]
    dsimp only [t]
    group
  have hk' : t * θ k * t⁻¹ ∈ K := by
    rw [show t * θ k * t⁻¹ = l⁻¹ * k * (w * t⁻¹) by rw [← he]; group]
    exact K.mul_mem (K.mul_mem (K.inv_mem hl.1) hk) hq
  refine ⟨l, hl, k, mem_inside.mpr ⟨hk, hk'⟩, ?_⟩
  rw [TwistedSpace.conj_mul]
  change k⁻¹⁻¹ * w * θ k⁻¹ = l * t
  rw [← he, map_inv]
  group

private theorem factor_conjugator (hK : IsCompact (K : Set G.X))
    (hV : IsCompact (P.level K : Set M.X)) (hz : z ∈ Subgroup.center M.X)
    (hs : P.StrictAt K (z * h)) {x s : G.X} {y : M.X}
    (he : (TwistedSpace.ofAut θ).conj s x = P.chart.i (z * y))
    (p : M.X) (hp : (TwistedSpace.ofAut τ).conj p y * h⁻¹ ∈ P.level K)
    (q : G.X) (hq : (TwistedSpace.ofAut θ).conj q x * (P.chart.i (z * h))⁻¹ ∈ K) :
    ∃ m, ∃ k ∈ inside K (P.chart.i (z * h)) θ (twist_continuous P.chart.ambient),
      q = s * P.chart.i m * k := by
  obtain ⟨l, hl, k, hk, eq⟩ := reduce_to_levi P hK hV (z * h) hs x q hq
  let u := (TwistedSpace.ofAut τ).conj p y * h⁻¹
  let r := s * P.chart.i p
  have er : (TwistedSpace.ofAut θ).conj r x = P.chart.i u * P.chart.i (z * h) := by
    rw [show r = s * P.chart.i p from rfl, TwistedSpace.conj_mul, he,
      translate_conj P hz, translate_mul P (h := h) hz]
  let d := r⁻¹ * (q * k⁻¹)
  have ed : (TwistedSpace.ofAut θ).conj d (P.chart.i u * P.chart.i (z * h)) =
      l * P.chart.i (z * h) := by
    rw [← er, ← TwistedSpace.conj_mul, show r * d = q * k⁻¹ by simp [d], eq]
  have hd : d ∈ P.chart.i.toMonoidHom.range :=
    hs.2.2.2.2 d (P.chart.i u) l ⟨hp, u, rfl⟩ hl ed
  obtain ⟨v, hv⟩ := hd
  change P.chart.i v = d at hv
  refine ⟨p * v, k, hk, ?_⟩
  rw [map_mul, hv]
  dsimp only [d, r]
  group

end Geometry

/-- The mass-one translate on a unimodular group. -/
private theorem coset_values (A : LocalGroup.{g}) [NonarchimedeanGroup A.X]
    [A.haar.IsMulRightInvariant] (K : OpenSubgroup A.X) (hK : IsCompact (K : Set A.X))
    (a : A.X) :
    (∀ x, Jacquet.DeepLevel.coset A.haar K hK a x ≠ 0 ↔ x * a⁻¹ ∈ K) ∧
    ∀ x, x * a⁻¹ ∈ K → Jacquet.DeepLevel.coset A.haar K hK a x =
      (A.haar.real (K : Set A.X) : ℂ)⁻¹ := by
  have hscale : Hecke.haarScale a = 1 := by
    change ((Measure.modularCharacterFun a : ℝ) : ℂ) = 1
    have hone (μ : Measure A.X) [μ.IsHaarMeasure] (he : μ = A.haar) :
        μ.haarScalarFactor A.haar = 1 := by
      subst μ
      exact Measure.haarScalarFactor_self _
    rw [Measure.modularCharacterFun_eq_haarScalarFactor A.haar a,
      hone _ (map_mul_right_eq_self A.haar a)]
    simp
  have hv (x : A.X) : Jacquet.DeepLevel.coset A.haar K hK a x =
      (A.haar.real (K : Set A.X) : ℂ)⁻¹ * (K : Set A.X).indicator (fun _ => (1 : ℂ)) (x * a⁻¹) := by
    change Hecke.haarScale a * Hecke.HeckeAlgebra.normalizedIndicator A.haar K hK (x * a⁻¹) = _
    rw [hscale, one_mul, Hecke.HeckeAlgebra.normalizedIndicator_apply]
  have hn := Hecke.HeckeAlgebra.compactOpen_complex_mass_ne_zero A.haar K hK
  constructor
  · intro x
    rw [hv]
    by_cases hx : x * a⁻¹ ∈ (K : Set A.X)
    · rw [Set.indicator_of_mem hx, mul_one]
      exact iff_of_true (inv_ne_zero hn) hx
    · rw [Set.indicator_of_notMem hx, mul_zero]
      exact iff_of_false (not_not.mpr rfl) hx
  · intro x hx
    rw [hv, Set.indicator_of_mem (show x * a⁻¹ ∈ (K : Set A.X) from hx), mul_one]

private theorem normalization {r d e j k u v : ℝ} (hr : r ≠ 0) (hk : k ≠ 0) (hv : v ≠ 0)
    (hd : d * r = e) (hvol : j * v = r ^ 2 * k * u) :
    (d : ℂ) * ((r : ℂ)⁻¹ * (k : ℂ)⁻¹) * (j : ℂ) = (e : ℂ) * (v : ℂ)⁻¹ * (u : ℂ) := by
  have hj := (eq_div_iff hv).mpr hvol
  have hr' := Complex.ofReal_ne_zero.mpr hr
  have hk' := Complex.ofReal_ne_zero.mpr hk
  have hv' := Complex.ofReal_ne_zero.mpr hv
  rw [hj, ← hd]
  push_cast
  field_simp

set_option maxHeartbeats 1200000 in
/-- Strict contraction, Levi separation and the given correspondence of classes
suffice for single-coset transport with the inverse half-modulus weight. -/
theorem strictOrbit : StrictOrbitStatement.{g,b} := by
  intro G M θ τ _ _ _ _ P K hK hV z h x hz hs f φ
  let a := z * h
  let t := P.chart.i a
  let J := inside K t θ (twist_continuous P.chart.ambient)
  let U := inside (P.level K) a τ (twist_continuous P.chart.levi)
  let c := (P.chart.root a : ℂ)⁻¹ * (G.haar.real (K : Set G.X) : ℂ)⁻¹
  let d := (M.haar.real (P.level K : Set M.X) : ℂ)⁻¹
  have hr : (P.chart.root a : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr (P.chart.positive a).ne'
  have hr' : (P.chart.root a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  obtain ⟨hf, hval⟩ := coset_values G K hK t
  obtain ⟨hφ, hval'⟩ := coset_values M (P.level K) hV h
  have hsupport (w : G.X) : f w ≠ 0 ↔ w * t⁻¹ ∈ K := by
    change (P.chart.root a : ℂ)⁻¹ * Jacquet.DeepLevel.coset G.haar K hK t w ≠ 0 ↔ _
    rw [mul_ne_zero_iff, and_iff_right (inv_ne_zero hr'), hf]
  have hbase (m : M.X) : φ m ≠ 0 ↔ m * h⁻¹ ∈ P.level K := hφ m
  have htest (m : M.X) : f (P.chart.i (z * m)) ≠ 0 ↔ φ m ≠ 0 := by
    rw [hsupport, hbase, translate_mul P (h := h) hz]
    change P.chart.i (m * h⁻¹) * t * t⁻¹ ∈ K ↔ P.chart.i (m * h⁻¹) ∈ K
    rw [mul_inv_cancel_right]
  constructor
  · constructor
    · rintro ⟨q, hq⟩
      obtain ⟨l, hl, k, -, e⟩ := reduce_to_levi P hK hV a hs x.point q ((hsupport _).mp hq)
      obtain ⟨v, hv⟩ := hl.2
      change P.chart.i v = l at hv
      refine ⟨v * h, (hbase _).mpr ?_, q * k⁻¹, ?_⟩
      · rw [mul_inv_cancel_right]
        change P.chart.i v ∈ K
        rw [hv]
        exact hl.1
      · rw [e, translate_mul P (h := h) hz (v * h), mul_inv_cancel_right, hv]
    · rintro ⟨m, hm, q, eq⟩
      exact ⟨q, by rw [eq]; exact (htest m).mpr hm⟩
  · rintro y ⟨hd, s, he, hc⟩ ⟨p, hp⟩
    have hJ : Piece θ J f c := by
      refine ⟨inside_compact hK t θ (twist_continuous P.chart.ambient), ?_⟩
      intro w hw
      have hw' := (hsupport w).mp hw
      constructor
      · change (P.chart.root a : ℂ)⁻¹ * Jacquet.DeepLevel.coset G.haar K hK t w = c
        rw [hval w hw']
      · intro k hk
        obtain ⟨hkK, htk⟩ := mem_inside.mp hk
        apply (hsupport _).mpr
        change k⁻¹ * w * θ k * t⁻¹ ∈ K
        rw [show k⁻¹ * w * θ k * t⁻¹ = k⁻¹ * (w * t⁻¹) * (t * θ k * t⁻¹) by group]
        exact K.mul_mem (K.mul_mem (K.inv_mem hkK) hw') htk
    refine ⟨hz, s, J, U, c, d, he, hc, inside_level P K a, hJ, ?_, htest, ?_, ?_⟩
    · refine ⟨inside_compact hV a τ (twist_continuous P.chart.levi), ?_⟩
      intro m hm
      refine ⟨hval' m ((hbase m).mp hm), ?_⟩
      intro k hk
      apply (htest _).mp
      rw [← translate_conj P hz]
      exact (hJ.2 _ ((htest m).mpr hm)).2 _ ((inside_level P K a k).mp hk)
    · intro q hq
      exact factor_conjugator P hK hV hz hs he p ((hbase _).mp hp) q ((hsupport _).mp hq)
    · exact normalization hr (Hecke.HeckeAlgebra.compactOpen_mass_pos G.haar K hK).ne'
        (Hecke.HeckeAlgebra.compactOpen_mass_pos M.haar (P.level K) hV).ne' hd
        (volume_relation P hK hV a hs)

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent
