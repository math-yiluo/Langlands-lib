import Langlands.Covering.KazhdanPatterson.KPLeviTensorEvaluation
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement

/-! # Compact block scalars detect the support of a tame Levi product -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace Langlands.KazhdanPatterson
open GeneralLinear GeneralLinear.Iwasawa Conductor ValuativeRel
open NormalizedTwoCocycle.Extension (projection inl)
open scoped commutatorElement
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r k n : ℕ} {m : Fin k → ℕ}
  (d : (Σ i, Fin (m i + 1)) ≃ Fin (r+1))

/-- The diagonal with a fixed scalar in a single block. -/
def kpLeviUnitDiagonal (i : Fin k) (a : Fˣ) : Fin (r+1) → Fˣ :=
  ∏ j : Fin (m i+1), Pi.mulSingle (d ⟨i,j⟩) a

theorem kpLeviUnitDiagonal_apply (i l : Fin k) (a : Fˣ) (b : Fin (m l+1)) :
    kpLeviUnitDiagonal d i a (d ⟨l,b⟩) = if l = i then a else 1 := by
  unfold kpLeviUnitDiagonal
  rw [Finset.prod_apply]
  by_cases h : l = i
  · subst l
    rw [ite_eq_left rfl,Finset.prod_eq_single_of_mem b (Finset.mem_univ _)]
    · simp
    · intro j _ hj
      apply Pi.mulSingle_eq_of_ne
      simpa using Ne.symm hj
  · rw [ite_eq_right h]
    apply Finset.prod_eq_one
    intro j _
    apply Pi.mulSingle_eq_of_ne
    exact fun he => h (congrArg Sigma.fst (d.injective he))

private theorem block_sums_dvd {c : ℤ} (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (t : Fin (r+1) → ℤ)
    (h : ∀ i, (n : ℤ) ∣ ∑ j, ((∑ a, t a) * (2*c+1) - t (d ⟨i,j⟩))) :
    ∀ i, (n : ℤ) ∣ ∑ j, t (d ⟨i,j⟩) := by
  have hsum : (n : ℤ) ∣ ∑ x, ((∑ a, t a) * (2*c+1) - t x) := by
    rw [← Equiv.sum_comp d, Fintype.sum_sigma]
    exact Finset.dvd_sum fun i _ => h i
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hd : (n : ℤ) ∣ ∑ a, t a := by
    apply (Int.isCoprime_iff_gcd_eq_one.mpr (h1 _ hr le_rfl).2).dvd_of_dvd_mul_left
    convert hsum using 1
    ring
  intro i
  have hi := h i
  rw [Finset.sum_sub_distrib] at hi
  exact (dvd_sub_right (Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_left hd _)).mp hi

private theorem prod_uniformizer {ι : Type} [Fintype ι] (π : Fˣ) (a : ι → ℤ) :
    (∏ j, π ^ a j) = π ^ (∑ j, a j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih => rw [Finset.prod_insert hj,Finset.sum_insert hj,ih,zpow_add]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [NeZero n] {c : ℤ} (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- Trivial commutators against compact block scalars force divisibility
of each block valuation under the ambient coprimality hypothesis. -/
theorem kpLeviUnitDiagonal_dvd (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (hres : (n : 𝓀[F]) ≠ 0) {π : Fˣ} (hπ : IsUniformizingElement (valuation F) π)
    (t : Fin (r+1) → ℤ) (hc : ∀ i a, a ∈ FML.unitGroup F →
      torusCommutatorPairing H c (fun l => π ^ t l) (kpLeviUnitDiagonal d i a) = 1) :
    ∀ i, (n : ℤ) ∣ ∑ j, t (d ⟨i,j⟩) := by
  apply block_sums_dvd d hr h1 t
  intro i
  let b := fun j : Fin (m i+1) => (∑ l, t l) * (2*c+1) - t (d ⟨i,j⟩)
  have ho (j : ℤ) : FML.ord F ((π ^ j : Fˣ) : F) = (j : WithTop ℤ) := by
    have hp (l : ℕ) : FML.ord F ((π : F) ^ l) = ((l : ℤ) : WithTop ℤ) := by
      rw [AddValuation.map_pow,ord_eq_one_of_isUniformizingElement hπ,nsmul_one]
      rfl
    rw [Units.val_zpow_eq_zpow_val]
    cases j with
    | ofNat l => rw [Int.ofNat_eq_natCast,zpow_natCast,hp]
    | negSucc l => rw [zpow_negSucc,AddValuation.map_inv,hp]; rfl
  apply (hilbert_forall_unitGroup_eq_one_iff hζ hH hres _ (ho (∑ j, b j))).mp
  intro a ha
  have h := hc i a ha
  rw [kpLeviUnitDiagonal,map_prod] at h
  simp only [torusCommutatorPairing_mulSingle H (hilbert_swap hζ hH),diagonalDeterminant_apply,
    prod_uniformizer,← zpow_mul] at h
  rw [← prod_uniformizer,map_prod,MonoidHom.finsetProd_apply]
  simp only [b,zpow_sub,div_eq_mul_inv] at h ⊢
  exact h

namespace KPLeviPresentation

variable {P : Type} [Group P] {B C : Fin k → Type} [∀ i, Group (B i)] [∀ i, Group (C i)]
  (N : ∀ i, CoverSphericalModel (valuation F) (m i) (B i) (C i))

/-- Lifts of diagonals with power determinants and of compact block scalars.
For the former, only the projection to the linear group is specified. -/
structure HasBlockLifts {G Z : Type} [Group G] [Group Z]
    (M : CoverSphericalModel (valuation F) r G Z) (J : KPLeviPresentation G B P) : Prop where
  powers : ∀ t : Fin (r+1) → ℤ, (∀ i, (M.n : ℤ) ∣ ∑ j, t (d ⟨i,j⟩)) →
    ∃ p, M.proj (J.j p) = torus M.ϖ t
  scalar : ∀ i a, a ∈ FML.unitGroup F → ∃ p, J.j p ∈ M.κ.range ∧
    M.proj (J.j p) = diagonalUnits (kpLeviUnitDiagonal d i a) ∧ J.w p = 1 ∧
    ∀ l, J.b l p ∈ (N l).κ.range ∧ ∃ x, (N l).proj (J.b l p) = GeneralLinear.scalar x

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem conjugate_scalar {G Z : Type} [Group G] [Group Z]
    (M : CoverSphericalModel (valuation F) r G Z) (x y : G)
    (hx : x ∈ M.nU.range) (hy : ∃ a, M.proj y = GeneralLinear.scalar a) : x * y * x⁻¹ = y := by
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨a,ha⟩ := hy
  have h : M.proj y * u.val * (M.proj y)⁻¹ = u.val := by
    rw [ha,Matrix.GeneralLinearGroup.scalar_commute,mul_inv_cancel_right]
  have he := M.conj_nU y u (h.symm ▸ u.property)
  rw [show (⟨_,_⟩ : upperUnipotent (r+1) F) = u from Subtype.ext h] at he
  rw [← mul_inv_eq_iff_eq_mul.mp he,mul_inv_cancel_right]

variable {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ a b : Fin (r+1) → Fˣ, σ (diagonalUnits a,diagonalUnits b) = torusPairing H c a b)
  {ϖ : Fˣ} (hϖ : IsUniformizingElement (valuation F) ϖ)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (χ : Subgroup.center σ.Extension →* ℂˣ)
  (hε : ∀ a, χ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hu : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χ z = 1)
  {J : KPLeviPresentation σ.Extension B P}

local notation "M" => kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hϖ ε χ hε hu

/-- The compact block scalars detect every coset outside the parabolic
cell, by Iwasawa decomposition and the tame diagonal commutator. -/
theorem HasBlockLifts.detectsOutside (hr : 1 < r+1) (h1 : KPMezoAssumptionOne n (r+1) c)
    (hc : J.Compatible M N d) (hl : J.HasBlockLifts d N M) : J.DetectsOutside M N := by
  intro g hg
  obtain ⟨u,hU,t,k,hk,hg'⟩ := exists_iwasawa hϖ ((M).proj g)
  let q := (M).κ ⟨k,hk⟩
  let x := (M).nU ⟨u,hU⟩
  let e := x⁻¹ * g * q⁻¹
  have hge : g = x * e * q := by simp [e,mul_assoc]
  have he : (M).proj e = torus ϖ t := by
    simp only [e,x,q,map_mul,map_inv,(M).proj_nU,(M).proj_κ,hg']
    group
  obtain ⟨s,hs,hw,hb⟩ := hc.unipotent ⟨u,hU⟩
  change J.j s = x at hs
  have hbad : ¬∀ i a, a ∈ FML.unitGroup F → torusCommutatorPairing H c
      (fun l => ϖ ^ t l) (kpLeviUnitDiagonal d i a) = 1 := by
    intro h
    obtain ⟨p,hp⟩ := hl.powers t (kpLeviUnitDiagonal_dvd d hζ hH hr h1
      (natCast_residue_ne_zero_of_abs_eq_one hn hn1) hϖ t h)
    have hk' : (M).proj (e * (J.j p)⁻¹) = 1 := by
      rw [map_mul,map_inv,hp,he]; exact mul_inv_cancel _
    obtain ⟨z,hz⟩ := (M).ker_proj _ hk'
    obtain ⟨l,_,hl',_⟩ := hc.center z
    apply hg
    refine ⟨s*(l*p),⟨q,⟨_,rfl⟩⟩,?_⟩
    change J.j (s*(l*p)) * q = g
    rw [map_mul,map_mul,hs,hl',hz,inv_mul_cancel_right,hge]
  push Not at hbad
  obtain ⟨i,a,ha,hne⟩ := hbad
  obtain ⟨p,hp,hproj,hwp,hbp⟩ := hl.scalar i a ha
  let b := torusCommutatorPairing H c (fun l => ϖ ^ t l) (kpLeviUnitDiagonal d i a)
  have he' : e.right = diagonalUnits (fun l => ϖ ^ t l) := he
  have hp' : (J.j p).right = diagonalUnits (kpLeviUnitDiagonal d i a) := hproj
  have hcomm : Commute e.right (J.j p).right := by
    rw [he',hp']
    exact ((Commute.all _ _).map diagonalUnits)
  have hbr : ⁅e,J.j p⁆ = inl σ b := by
    rw [CentralTwoCocycle.commutator_of_commute σ _ _ hcomm,he',hp',hσ,hσ]
    rfl
  let z : Subgroup.center σ.Extension := ⟨inl σ b⁻¹,σ.inl_mem_center _⟩
  have hz : (M).χ z ≠ 1 := by
    change χ ⟨inl σ b⁻¹,_⟩ ≠ 1
    rw [hε,map_inv,Ne,inv_eq_one]
    exact fun h => hne (ε.property (h.trans (map_one ε.val).symm))
  have hpe : J.j p * e = (M).ζ z * (e * J.j p) := by
    change J.j p * e = inl σ b⁻¹ * (e * J.j p)
    rw [map_inv,← hbr,commutatorElement_def]
    group
  have hq : q ∈ (M).κ.range := ⟨_,rfl⟩
  refine ⟨s*p*s⁻¹,z,⟨q⁻¹*J.j p*q,mul_mem (mul_mem (inv_mem hq) hp) hq⟩,?_,hz,?_,?_⟩
  · change J.j (s*p*s⁻¹) * g = (M).ζ z * (g * (q⁻¹*J.j p*q))
    rw [map_mul,map_mul,map_inv,hs,hge,(M).ζ_comm]
    calc
      _ = x * (J.j p * e) * q := by group
      _ = _ := by
        rw [hpe,(M).ζ_comm,← mul_assoc x, mul_assoc _ ((M).ζ z) q,(M).ζ_comm z q]
        group
  · simp [hw,hwp]
  · intro l
    rw [map_mul,map_mul,map_inv,conjugate_scalar (N l) _ _ (hb l) (hbp l).2]
    exact (hbp l).1

end KPLeviPresentation
end Langlands.KazhdanPatterson
