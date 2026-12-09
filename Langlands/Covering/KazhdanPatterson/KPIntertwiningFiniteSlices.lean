import Langlands.Covering.CentralCoverRationalQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverBorelData
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDiagonalSlices
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit
import Langlands.Global.AdelicGLIwasawa
import Langlands.Global.AdelicGLInverseTranspose
import Langlands.Global.RankinSelberg.TriangularDiagonal

/-! # Purely finite factors in Kazhdan–Patterson sections -/

noncomputable section

set_option autoImplicit false

open Filter Set Topology

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic NumberField
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
open Langlands.Global.RankinSelbergGlobal.GaugeDescent
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "L₀" => coveredLevi p (BlockShape.singletons r)
local notation "p∞" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.infinite K r)) (kpNumberFieldAdelicProjection D)
local notation "pf" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.finite K r)) (kpNumberFieldAdelicProjection D)

omit [NeZero n] in
private theorem kpLocal_commute_of_right_eq_one {v : KTheory.NumberFieldPlace K}
    (x y : (D.localCocycle v).Extension) (hx : x.right = 1) : Commute x y := by
  have he : x = inl (D.localCocycle v) x.left := NormalizedTwoCocycle.Extension.ext rfl hx
  rw [he]
  exact ((Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center _ _)) y).symm

/-- Purely archimedean and purely finite elements of the cover commute. At each place,
one component of their preimages in the restricted product is central. -/
theorem kpCommute_archimedean_finite (a b : E) (ha : pf a = 1) (hb : p∞ b = 1) :
    Commute a b := by
  obtain ⟨x, rfl⟩ := D.coverMap_surjective a
  obtain ⟨y, rfl⟩ := D.coverMap_surjective b
  change D.coverMap x * D.coverMap y = D.coverMap y * D.coverMap x
  rw [← map_mul, ← map_mul]
  congr 1
  apply RestrictedProduct.ext
  rintro (v | w)
  · change x (.inl v) * y (.inl v) = y (.inl v) * x (.inl v)
    apply kpLocal_commute_of_right_eq_one D
    rw [← kpAdelicGLEval_projection_coverMap, ← (kpAdelicGLEval r (Sum.inl v)).map_one]
    apply Units.ext
    ext i j
    simp only [kpAdelicGLEval_apply_val]
    change AdelicGL.finite K r (p (D.coverMap x)) = 1 at ha
    have hij := congrArg (fun g : FiniteAdelicGL K r =>
      (finitePlaceCompletionRingEquiv v).symm (g i j v)) ha
    rw [← (AdelicGL.finite K r).map_one] at hij
    exact hij
  · change x (.inr w) * y (.inr w) = y (.inr w) * x (.inr w)
    apply (kpLocal_commute_of_right_eq_one D _ _ ?_).symm
    rw [← kpAdelicGLEval_projection_coverMap, ← (kpAdelicGLEval r (Sum.inr w)).map_one]
    apply Units.ext
    ext i j
    simp only [kpAdelicGLEval_apply_val]
    change AdelicGL.infinite K r (p (D.coverMap y)) = 1 at hb
    rw [← (AdelicGL.infinite K r).map_one] at hb
    exact congrArg (fun g : InfiniteAdelicGL K r => g i j w) hb

private theorem kpFinite_iwasawa
    (L : upperUnipotent r (Adeles K) →* E) (hL : ∀ u, p (L u) = u.val)
    (b : E) (hb : p∞ b = 1) :
    ∃ (u : upperUnipotent r (Adeles K)) (m : L₀) (k : E),
      b = L u * m.val * k ∧ p∞ (L u) = 1 ∧ p∞ m = 1 ∧ p∞ k = 1 ∧
      pf k ∈ FiniteAdelicGL.standardIntegral K r := by
  obtain ⟨β, κ, hβκ, hβ, hκ⟩ :=
    PrimitiveAdelicHeight.exists_finite_iwasawa K r (pf b)
  let t : upperTriangularSubgroup r (FiniteAdeles K) := ⟨β, hβ⟩
  let v := triangularUnipotent t
  let d := diagonalMatrixUnits (FiniteAdeles K) (triangularDiagonal r (FiniteAdeles K) t)
  have hv : AdelicGL.ofFinite K r v.val ∈ upperUnipotent r (Adeles K) := by
    constructor
    · intro i j hij
      change ((1 : InfiniteAdelicGL K r) i j, v.val i j) = (0, 0)
      apply Prod.ext
      · exact Matrix.one_apply_ne (ne_of_gt hij)
      · exact UpperUnipotent.entry_eq_zero v hij
    · intro i
      change ((1 : InfiniteAdelicGL K r) i i, v.val i i) = (1, 1)
      apply Prod.ext
      · exact Matrix.one_apply_eq i
      · exact UpperUnipotent.entry_diag v i
  let u : upperUnipotent r (Adeles K) := ⟨AdelicGL.ofFinite K r v.val, hv⟩
  obtain ⟨m, hm⟩ := kpNumberFieldAdelicProjection_surjective D (AdelicGL.ofFinite K r d)
  have hmL : m ∈ L₀ := by
    change p m ∈ (BlockShape.singletons r).leviSubgroup (Adeles K)
    rw [hm]
    apply BlockShape.mem_leviSubgroup_of_apply_eq_zero
    intro i j hij
    have hne : i ≠ j := ne_of_apply_ne _ hij
    change ((1 : InfiniteAdelicGL K r) i j, d i j) = (0, 0)
    apply Prod.ext
    · exact Matrix.one_apply_ne hne
    · exact Matrix.diagonal_apply_ne _ hne
  have huInf : p∞ (L u) = 1 := by
    change AdelicGL.infinite K r (p (L u)) = 1
    rw [hL, show u.val = AdelicGL.ofFinite K r v.val from rfl, AdelicGL.infinite_ofFinite]
  have hmInf : p∞ m = 1 := by
    change AdelicGL.infinite K r (p m) = 1
    rw [hm, AdelicGL.infinite_ofFinite]
  let k := (L u * m)⁻¹ * b
  refine ⟨u, ⟨m, hmL⟩, k, (mul_inv_cancel_left _ _).symm, huInf, hmInf, ?_, ?_⟩
  · change p∞ ((L u * m)⁻¹ * b) = 1
    simp only [map_mul, map_inv, hb, huInf, hmInf, mul_one, inv_one]
  · have huf : pf (L u) = v.val := by
      change AdelicGL.finite K r (p (L u)) = v.val
      rw [hL, show u.val = AdelicGL.ofFinite K r v.val from rfl, AdelicGL.finite_ofFinite]
    have hmf : pf m = d := by
      change AdelicGL.finite K r (p m) = d
      rw [hm, AdelicGL.finite_ofFinite]
    rw [show pf k = κ from by
      rw [show k = (L u * m)⁻¹ * b from rfl, map_mul, map_inv, map_mul, huf, hmf,
        show v.val * d = β from triangularUnipotent_mul_diagonal t, hβκ, inv_mul_cancel_left]]
    exact hκ

variable [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
private theorem exists_kpFiniteCompactRepresentatives (J : Subgroup E)
    (hJ : letI := D.adelicTopology
      ∀ᶠ k in 𝓝 (1 : E), p∞ k = 1 → k ∈ J) :
    ∃ S : Finset E, (∀ k ∈ S, p∞ k = 1) ∧
      ∀ b : E, p∞ b = 1 → pf b ∈ FiniteAdelicGL.standardIntegral K r →
        ∃ k ∈ S, ∃ l : J, b = k * l.val := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let C : Set E := {b | p∞ b = 1 ∧ pf b ∈ FiniteAdelicGL.standardIntegral K r}
  have hp : IsProperMap p := by
    refine isProperMap_groupHom_of_finiteKernel
      (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
      (kpNumberFieldAdelicProjection_isOpenMap D hOpen hπ)
      (kpNumberFieldAdelicProjection_surjective D) ((finite_range (inl D.cocycle)).subset ?_)
    intro x hx
    exact ⟨x.left, ((kpNumberFieldAdelicProjection_eq_one_iff D x).mp hx).symm⟩
  have hC : IsCompact C :=
    ((AdelicGL.split K r).toHomeomorph.isProperMap.comp hp).isCompact_preimage
      (isCompact_singleton.prod (FiniteAdelicGL.isCompact_standardIntegral K r))
  let N (k : E) : Set E := {b | k⁻¹ * b ∈ J}
  have hN (k : E) (hk : k ∈ C) : N k ∈ 𝓝[C] k := by
    have hc : ContinuousAt (fun b : E => k⁻¹ * b) k :=
      (continuous_const.mul continuous_id).continuousAt
    have hJ' : ∀ᶠ b in 𝓝 k, p∞ (k⁻¹ * b) = 1 → k⁻¹ * b ∈ J :=
      hc.eventually (by simpa only [inv_mul_cancel] using hJ)
    filter_upwards [hJ'.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with b hb hbC
    apply hb
    rw [map_mul, map_inv, hk.1, hbC.1, inv_one, one_mul]
  obtain ⟨S, hSC, hS⟩ := hC.elim_nhdsWithin_subcover N hN
  refine ⟨S, fun k hk => (hSC k hk).1, fun b hb hbf => ?_⟩
  obtain ⟨k, hk, hl⟩ := mem_iUnion₂.mp (hS (show b ∈ C from ⟨hb, hbf⟩))
  exact ⟨k, hk, ⟨k⁻¹ * b, hl⟩, (mul_inv_cancel_left _ _).symm⟩

/-- At a prescribed finite level, finitely many right translates of the archimedean
restriction determine every section. For each purely finite argument, the chosen translate
and its scalar are common to all sections of the fixed inducing character. -/
def kpFiniteSliceRepresentatives (c : ℤ) (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (hr : 0 < r) (hA : ∀ a : A, a ^ n = 1)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (J : Subgroup E)
    (hJ : letI := D.adelicTopology
      ∀ᶠ k in 𝓝 (1 : E), p∞ k = 1 → k ∈ J) :
    {R : Finset E // (∀ t ∈ R, p∞ t = 1) ∧
      ∀ b : E, p∞ b = 1 → ∃ t ∈ R, ∃ s : ℂˣ,
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (∀ (k : J) g, f (g * k.val) = f g) →
          ∀ a : E, pf a = 1 → f (a * b) = (s : ℂ) * f (a * t)} := by
  classical
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  apply Classical.indefiniteDescription
  obtain ⟨S, hS, hred⟩ := exists_kpFiniteCompactRepresentatives D hOpen hπ J hJ
  let J' : Subgroup E := ⨅ k : S, J.comap (MulAut.conj (k.val⁻¹)).toMonoidHom
  have hJ' : ∀ᶠ q in 𝓝 (1 : E), p∞ q = 1 → q ∈ J' := by
    have hc (k : S) : ContinuousAt (fun q : E => k.val⁻¹ * q * k.val) 1 :=
      ((continuous_const.mul continuous_id).mul continuous_const).continuousAt
    have he (k : S) : ∀ᶠ q in 𝓝 (1 : E),
        p∞ (k.val⁻¹ * q * k.val) = 1 → k.val⁻¹ * q * k.val ∈ J :=
      (hc k).eventually (by simpa only [mul_one, inv_mul_cancel] using hJ)
    filter_upwards [Filter.eventually_all.mpr he] with q hq hqInf
    apply Subgroup.mem_iInf.mpr
    intro k
    change (MulAut.conj (k.val⁻¹)) q ∈ J
    rw [MulAut.conj_apply, inv_inv]
    apply hq
    rw [map_mul, map_mul, map_inv, hqInf, mul_one, inv_mul_cancel]
  let T := kpDiagonalFiniteRepresentatives D c σ hσ hOpen hπ hr J' hJ'
  refine ⟨(T.val.product S).image (fun tk => tk.1.val * tk.2), ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨t, k⟩, htk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht, hk⟩ := Finset.mem_product.mp htk
    have htInf : p∞ t.val = 1 := T.property.1 t ht
    change p∞ (t.val * k) = 1
    rw [map_mul, htInf, hS k hk, mul_one]
  · let hcent := kpNumberFieldAdelicProjection_ker_le_center D
    let hpow := kpNumberFieldAdelicProjection_ker_pow_eq_one D hA
    let hsurj := kpNumberFieldAdelicProjection_surjective D
    let L := borelUnipotentSplitting hcent hpow (NeZero.pos n) hsurj
    intro b hb
    obtain ⟨u, m, k, hbm, huInf, hmInf, hkInf, hk⟩ := kpFinite_iwasawa D L.val L.property b hb
    obtain ⟨k₀, hk₀, l, hl⟩ := hred k hkInf hk
    obtain ⟨t, ht, h, q, hm, hqInf⟩ := T.property.2 m
    change p∞ q.val = 1 at hqInf
    obtain ⟨s, hs⟩ := exists_scalar_kpRationalPowerCenter D c σ hσ hOpen hπ hA ω h
    have hqJ : k₀⁻¹ * q.val * k₀ ∈ J := by
      have hq := (Subgroup.mem_iInf.mp q.property) ⟨k₀, hk₀⟩
      simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
        using hq
    let l' : J := ⟨k₀⁻¹ * q.val * k₀, hqJ⟩
    have hqk : q.val * k₀ = k₀ * l'.val := by
      change _ = k₀ * (k₀⁻¹ * q.val * k₀)
      rw [← mul_assoc k₀, mul_inv_cancel_left]
    refine ⟨t.val * k₀, Finset.mem_image.mpr ⟨(t, k₀), Finset.mem_product.mpr ⟨ht, hk₀⟩, rfl⟩,
      s, fun f hf hfix a ha => ?_⟩
    let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
    have hL : IsCompatibleBorelLift U L.val :=
      isCompatibleBorelLift_splitting U (NeZero.pos n) hcent hpow hsurj
    have hind := (mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1
    have hu := invariant_borelLift_of_block U L.val hL f hind.2.2.2.2 u
    have hcommu := (kpCommute_archimedean_finite D a (L.val u) ha huInf).eq
    have hcommm := (kpCommute_archimedean_finite D a m.val ha hmInf).eq
    have hcommt := (kpCommute_archimedean_finite D a t.val ha (T.property.1 t ht)).eq
    have hcommk := (kpCommute_archimedean_finite D a k₀ ha (hS k₀ hk₀)).eq
    calc
      f (a * b) = f (L.val u * (m.val * (a * k))) := by
        rw [hbm, ← mul_assoc, ← mul_assoc, hcommu, mul_assoc (L.val u) a, hcommm,
          mul_assoc (L.val u), mul_assoc m.val]
      _ = f (m.val * (k₀ * (a * l.val))) := by
        rw [hu, hl, ← mul_assoc a, hcommk, mul_assoc]
      _ = (s : ℂ) * f (t.val * (k₀ * (l'.val * (a * l.val)))) := by
        rw [hm, mul_assoc h.val t.val, mul_assoc h.val, hs f hf, mul_assoc t.val,
          ← mul_assoc q.val, hqk, mul_assoc k₀]
      _ = (s : ℂ) * f (a * (t.val * k₀)) := by
        have hcomml := (kpCommute_archimedean_finite D a l'.val ha (by
          change p∞ (k₀⁻¹ * q.val * k₀) = 1
          rw [map_mul, map_mul, map_inv, hqInf, mul_one, inv_mul_cancel])).eq
        rw [← mul_assoc l'.val, ← mul_assoc k₀, ← mul_assoc t.val, hfix l]
        rw [← hcomml, ← mul_assoc k₀, ← hcommk, ← mul_assoc t.val, hfix l',
          ← mul_assoc t.val, ← hcommt, mul_assoc a]

end Langlands.KazhdanPatterson
