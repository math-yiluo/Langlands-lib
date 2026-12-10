import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumannCenter
import Langlands.Covering.KazhdanPatterson.TorusPowerSelmerFinite
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Global.Arithmetic.LocalGlobalUnitPowers
import Langlands.Global.CompletionPadic

/-! # The topology of the rational extension of the power center -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField IsDedekindDomain KTheory Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.ClassFieldTheory.Global Langlands.Global.Arithmetic.LocalGlobalUnitPowers
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

private theorem mem_scalarPowers_iff {U : Type*} [CommGroup U] {r n : ℕ} (c : ℤ)
    (t : Fin r → U) :
    t ∈ torusScalarPowerSubgroup c n r ↔
      (∀ i j, t i / t j ∈ (powMonoidHom n : U →* U).range) ∧
      ∀ i, t i ^ ((r : ℤ) - 1 + 2 * r * c) ∈ (powMonoidHom n : U →* U).range := by
  let P := (powMonoidHom n : U →* U).range
  let e := (r : ℤ) - 1 + 2 * r * c
  change t ∈ scalarPiSubgroup P (P.comap (zpowGroupHom e)) ↔
    (∀ i j, t i / t j ∈ P) ∧ ∀ i, t i ^ e ∈ P
  rw [mem_scalarPiSubgroup]
  constructor
  · rintro ⟨δ, hδ, ht⟩
    change δ ^ e ∈ P at hδ
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · simpa only [div_div_div_cancel_right] using P.div_mem (ht i) (ht j)
    · rw [show t i ^ e = (t i / δ) ^ e * δ ^ e by rw [← mul_zpow, div_mul_cancel]]
      exact P.mul_mem (P.zpow_mem (ht i) e) hδ
  · rintro ⟨hdiv, hpow⟩
    rcases isEmpty_or_nonempty (Fin r) with h | ⟨⟨i⟩⟩
    · exact ⟨1, Subgroup.one_mem _, fun j => isEmptyElim j⟩
    · exact ⟨t i, hpow i, fun j => hdiv j i⟩

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ} [NeZero n]

local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits
local notation "Place" => Langlands.Global.FinitePlace K
local notation "deg" c => ((r : ℤ) - 1 + 2 * r * c)

private theorem ideleExponent_eq_one_of_integral_diagonal (a : Fin r → Ideles K)
    (ha : AdelicGL.finite K r (diag (Adeles K) a) ∈ FiniteAdelicGL.standardIntegral K r)
    (i : Fin r) (v : Place) : ideleExponent v (a i) = 1 := by
  have h := (FiniteAdelicGL.mem_standardIntegral _ _ _).mp ha
  have h₁ := h.1 i i v
  have h₂ := h.2 i i v
  rw [← map_inv (AdelicGL.finite K r),
    ← map_inv (GroupScheme.GeneralLinear.diagonalMatrixUnits (n := Fin r) (Adeles K))] at h₂
  simp only [AdelicGL.finite_apply, GroupScheme.GeneralLinear.diagonalMatrixUnits_val,
    Matrix.diagonal_apply_eq, Pi.inv_apply] at h₁ h₂
  let x := ideleCoordinate v (a i)
  change (x : v.adicCompletion K) ∈ v.adicCompletionIntegers K at h₁
  change ((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) ∈ v.adicCompletionIntegers K at h₂
  rw [ideleExponent_eq_one_iff]
  change Valued.v (x : v.adicCompletion K) = 1
  have hmul : Valued.v (x : v.adicCompletion K) *
      Valued.v ((x⁻¹ : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    rw [← Valuation.map_mul, Units.mul_inv, Valuation.map_one]
  have hle : Valued.v (x : v.adicCompletion K) * Valued.v (↑x⁻¹ : v.adicCompletion K) ≤
      Valued.v (x : v.adicCompletion K) := mul_le_of_le_one_right' h₂
  exact le_antisymm h₁ (hmul ▸ hle)

omit [NeZero n] in
private theorem rational_selmer_of_integral_diagonal (c : ℤ) (t : Fin r → Kˣ)
    (a : Fin r → Ideles K) (ha : a ∈ torusScalarPowerSubgroup c n r)
    (hint : AdelicGL.finite K r (diag (Adeles K) (fun i => diagonalUnits K (t i) * a i)) ∈
      FiniteAdelicGL.standardIntegral K r) :
    (∀ i j, t i / t j ∈ powerSelmer K n ∅) ∧ ∀ i, t i ^ (deg c) ∈ powerSelmer K n ∅ := by
  have hval (v : Place) (i : Fin r) : unitExponent K v (t i) = (ideleExponent v (a i))⁻¹ := by
    have h := ideleExponent_eq_one_of_integral_diagonal _ hint i v
    rw [map_mul] at h
    exact eq_inv_of_mul_eq_one_left h
  obtain ⟨hdiv, hpow⟩ := (mem_scalarPowers_iff c a).mp ha
  constructor
  · intro i j
    apply mem_powerSelmer_iff.mpr
    intro v _
    obtain ⟨x, hx⟩ := hdiv i j
    refine ⟨(ideleExponent v x)⁻¹, ?_⟩
    change x ^ n = a i / a j at hx
    rw [map_div, hval, hval, inv_div_inv, inv_pow, ← map_pow, hx, map_div, inv_div]
  · intro i
    apply mem_powerSelmer_iff.mpr
    intro v _
    obtain ⟨x, hx⟩ := hpow i
    refine ⟨(ideleExponent v x)⁻¹, ?_⟩
    change x ^ n = a i ^ (deg c) at hx
    rw [map_zpow, hval, inv_zpow, inv_pow, ← map_pow, hx, map_zpow]

section Cover

variable {A : Type*} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

local notation "T" => kpAdelicTorusPreimage D
local notation "M" => kpPowerCenterPreimage D c
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "p" => kpNumberFieldAdelicProjection D

/-- The power-center preimage as a subgroup of its product with the lifted rational torus. -/
def kpPowerCenterInRationalProduct : Subgroup S :=
  (M).subgroupOf S

private def rationalPowerLift : (Fin r → Kˣ) →* S :=
  (σ.comp (diag K)).codRestrict S fun t => Subgroup.mem_sup_left ⟨t, rfl⟩

include hσ in
private theorem rationalPowerLift_mem_of_mem_scalarPowers {t : Fin r → Kˣ}
    (ht : t ∈ torusScalarPowerSubgroup c n r) : (rationalPowerLift D c σ t : D.cocycle.Extension) ∈ M := by
  exact ⟨fun i => diagonalUnits K (t i), piMap_mem_torusScalarPowerSubgroup _ c n ht,
    ((hσ (diag K t)).trans (adelicGL_rational_diagonalMatrixUnits K r t)).symm⟩

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

set_option maxHeartbeats 400000 in
include hσ hOpen hπ in
private theorem isClosed_powerCenterInRationalProduct (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ m ∈ M, ∀ x ∈ T, m * x = x * m) :
    letI := D.adelicTopology
    IsClosed (kpPowerCenterInRationalProduct D c σ : Set S) := by
  let := D.adelicTopology
  let u := (kpDiagonalTorusEquiv (Adeles K) r).symm.toMonoidHom.comp
    ((p).subgroupComap (diag (Adeles K)).range)
  let ι := Subgroup.inclusion (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ)
  let U (v : Place) := (powMonoidHom n : (v.adicCompletion K)ˣ →* _).range
  let e (v : Place) := Units.map (finiteProjection K v).toMonoidHom
  let f (v : Place) (i : Fin r) (s : S) := e v (u (ι s) i)
  have hmap (v : Place) {x : Ideles K} (hx : x ∈ (powMonoidHom n : Ideles K →* _).range) :
      e v x ∈ U v := by
    obtain ⟨y, rfl⟩ := hx
    exact ⟨e v y, (map_pow (e v) y n).symm⟩
  have hf (v : Place) (i : Fin r) : Continuous (f v i) := by
    have hp : Continuous ((p).subgroupComap (diag (Adeles K)).range : T → _) :=
      ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val).subtype_mk _
    have hu : Continuous u := (continuous_kpDiagonalTorusEquiv_symm (Adeles K) r).comp hp
    exact ((continuous_finiteProjection K v).units_map _).comp
      ((continuous_apply i).comp (hu.comp (continuous_subtype_val.subtype_mk _)))
  have hfdiag (s : S) (a : Fin r → Ideles K) (hs : p s = diag (Adeles K) a)
      (v : Place) (i : Fin r) : f v i s = e v (a i) := by
    have hg : (p).subgroupComap (diag (Adeles K)).range (ι s) = kpDiagonalTorusEquiv (Adeles K) r a :=
      Subtype.ext hs
    simp only [f, u, MonoidHom.comp_apply, hg, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  let C (v : Place) : Set S :=
    {s | (∀ i j, f v i s / f v j s ∈ U v) ∧ ∀ i, f v i s ^ (deg c) ∈ U v}
  have hC (v : Place) : IsClosed (C v) := by
    let : ValuativeRel (v.adicCompletion K) := (CompletionPadic.topologicalData v).valuativeRel
    let : IsNonarchimedeanLocalField (v.adicCompletion K) := (CompletionPadic.topologicalData v).localField
    have hV : IsOpen (U v : Set (v.adicCompletion K)ˣ) :=
      GaloisCohomology.Local.isOpen_range_powMonoidHom (Nat.cast_ne_zero.mpr (NeZero.ne n))
    have hU := (⟨U v, hV⟩ : OpenSubgroup (v.adicCompletion K)ˣ).isClosed
    change IsClosed ({s : S | ∀ i j, f v i s / f v j s ∈ U v} ∩
      {s | ∀ i, f v i s ^ (deg c) ∈ U v})
    simp only [Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_iInter fun j =>
      hU.preimage ((hf v i).div' (hf v j))).inter
      (isClosed_iInter fun i => hU.preimage ((hf v i).zpow (deg c)))
  suffices (kpPowerCenterInRationalProduct D c σ : Set S) = ⋂ v, C v by
    rw [this]
    exact isClosed_iInter hC
  ext s
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨a, ha, hs⟩ v
    have he (i : Fin r) := hfdiag s a hs.symm v i
    obtain ⟨hd, hz⟩ := (mem_scalarPowers_iff c a).mp ha
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [he, he, ← map_div]
      exact hmap v (hd i j)
    · rw [he, ← map_zpow]
      exact hmap v (hz i)
  · intro h
    obtain ⟨t, m, hm, hs⟩ := (mem_kpRationalPowerCenterSubgroup_iff σ hσ hcent).mp s.2
    obtain ⟨a, ha, hma⟩ := hm
    have hs' : p s = diag (Adeles K) (fun i => diagonalUnits K (t i) * a i) := by
      rw [hs, map_mul, hσ, adelicGL_rational_diagonalMatrixUnits K r, ← hma, ← map_mul]
      rfl
    have htest (v : Place) (i : Fin r) :
        f v i s = e v (diagonalUnits K (t i)) * e v (a i) := by
      rw [hfdiag _ _ hs', map_mul]
    obtain ⟨hd, hz⟩ := (mem_scalarPowers_iff c a).mp ha
    have hdescent (b : Kˣ) (hb : ∀ v : Place, e v (diagonalUnits K b) ∈ U v) :
        b ∈ (powMonoidHom n : Kˣ →* Kˣ).range := by
      apply exists_pow_eq_of_eventually_pow (NeZero.ne n) hζ
      apply Eventually.of_forall
      intro v
      obtain ⟨x, hx⟩ := hb v
      exact ⟨(x : v.adicCompletion K), congrArg Units.val hx⟩
    have ht : t ∈ torusScalarPowerSubgroup c n r := by
      apply (mem_scalarPowers_iff c t).mpr
      refine ⟨fun i j => hdescent _ fun v => ?_, fun i => hdescent _ fun v => ?_⟩
      · have hq := (h v).1 i j
        rw [htest, htest, mul_div_mul_comm, ← map_div, ← map_div] at hq
        simpa only [map_div, mul_div_cancel_right] using (U v).div_mem hq (hmap v (hd i j))
      · have hq := (h v).2 i
        rw [htest, mul_zpow, ← map_zpow, ← map_zpow] at hq
        simpa only [map_zpow, mul_div_cancel_right] using (U v).div_mem hq (hmap v (hz i))
    change (s : D.cocycle.Extension) ∈ M
    rw [hs]
    exact (M).mul_mem (rationalPowerLift_mem_of_mem_scalarPowers D c σ hσ ht)
      ⟨a, ha, hma⟩

set_option maxHeartbeats 400000 in
include hσ hOpen hπ in
/-- The power-center preimage is open in its product with the lifted rational diagonal torus. -/
theorem isOpen_kpPowerCenterPreimage_subgroupOf (hζ : (primitiveRoots n K).Nonempty)
    (hcent : ∀ m ∈ M, ∀ x ∈ T, m * x = x * m) :
    letI := D.adelicTopology
    IsOpen (kpPowerCenterInRationalProduct D c σ : Set S) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let N := kpPowerCenterInRationalProduct D c σ
  let : N.Normal := Subgroup.normal_of_le_center fun s hs => Subgroup.mem_center_iff.mpr fun x =>
    Subtype.ext (hcent s hs x (kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ x.2)).symm
  let : T1Space (S ⧸ N) := QuotientGroup.t1Space_iff.mpr
    (isClosed_powerCenterInRationalProduct D c σ hσ hOpen hπ hζ hcent)
  let q := QuotientGroup.mk' N
  let B : Set S := {s | AdelicGL.finite K r (p s) ∈ FiniteAdelicGL.standardIntegral K r}
  have hB : IsOpen B := (FiniteAdelicGL.standardIntegral K r).isOpen.preimage
    ((AdelicGL.finite K r).continuous.comp
      ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val))
  have hB₁ : (1 : S) ∈ B := by
    change AdelicGL.finite K r (p 1) ∈ FiniteAdelicGL.standardIntegral K r
    rw [map_one, map_one]
    exact (FiniteAdelicGL.standardIntegral K r).one_mem
  let P := torusScalarPowerSubgroup (U := Kˣ) c n r
  let φ := QuotientGroup.lift P (q.comp (rationalPowerLift D c σ)) (by
    intro t ht
    exact (QuotientGroup.eq_one_iff _).mpr (rationalPowerLift_mem_of_mem_scalarPowers D c σ hσ ht))
  have hfin : (q '' B).Finite := by
    refine ((finite_image_mk_torusScalarPowerSubgroup (K := K) (NeZero.ne n) ∅ c r).image φ).subset ?_
    rintro _ ⟨s, hsB, rfl⟩
    obtain ⟨t, m, hm, hs⟩ := (mem_kpRationalPowerCenterSubgroup_iff σ hσ hcent).mp s.2
    obtain ⟨a, ha, hma⟩ := hm
    have hm : m ∈ M := ⟨a, ha, hma⟩
    have ht : (∀ i j, t i / t j ∈ powerSelmer K n ∅) ∧ ∀ i, t i ^ (deg c) ∈ powerSelmer K n ∅ := by
      apply rational_selmer_of_integral_diagonal c t a ha
      change AdelicGL.finite K r (p s) ∈ FiniteAdelicGL.standardIntegral K r at hsB
      rw [hs, map_mul, hσ, adelicGL_rational_diagonalMatrixUnits K r, ← hma, ← map_mul] at hsB
      exact hsB
    refine ⟨QuotientGroup.mk' P t, ⟨t, ht, rfl⟩, ?_⟩
    let m' : S := ⟨m, Subgroup.mem_sup_right hm⟩
    have hs' : s = rationalPowerLift D c σ t * m' := Subtype.ext hs
    have hq : q m' = 1 := (QuotientGroup.eq_one_iff _).mpr hm
    rw [hs', map_mul, hq, mul_one]
    rfl
  let bad := (q '' B) \ {1}
  have hbad : IsClosed bad := (hfin.subset Set.sdiff_subset).isClosed
  have hgood : IsOpen (B ∩ q ⁻¹' badᶜ) := hB.inter
    (hbad.isOpen_compl.preimage QuotientGroup.continuous_mk)
  apply Subgroup.isOpen_of_mem_nhds N (g := 1)
  refine Filter.mem_of_superset (hgood.mem_nhds ⟨hB₁, ?_⟩) ?_
  · change q 1 ∉ bad
    rw [map_one]
    exact fun h => h.2 rfl
  · rintro s ⟨hsB, hs⟩
    apply (QuotientGroup.eq_one_iff _).mp
    by_contra hne
    exact hs ⟨⟨s, hsB, rfl⟩, hne⟩

end Cover

end Langlands.KazhdanPatterson
