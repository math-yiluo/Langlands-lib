import Langlands.Covering.KazhdanPatterson.KPStarInverseTransferStatement
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusCosets
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusMaximalAbelianProof
import Langlands.Covering.KazhdanPatterson.KPSectionTorusSlice
import Langlands.Covering.KazhdanPatterson.KPTorusStoneVonNeumann

/-! # Inversion of the Kazhdan–Patterson section average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical _root_.Topology commutatorElement

attribute [local instance] trivialCoefficientAction

universe u v w

section Torus

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {T S H P Z : Subgroup E}
  {χ₀ : S →* ℂˣ} {χ' : H →* ℂˣ} (d : IsKPTorusStoneVonNeumannDatum p T S H P Z χ₀ χ')
  {Γ : Type w} [CommGroup Γ] (R : Γ →* S)

local notation "ιR" =>
  MonoidHom.comp (Subgroup.inclusion (IsKPTorusStoneVonNeumannDatum.S_le d)) R
local notation "B" => H.comap (S.subtype.comp R)
local notation "Q" => Γ ⧸ B
local notation "L" => H ⧸ S.subgroupOf H

private def torusTransfer (φ : T → ℂ) (x : T) : ℂ :=
  ∑' q : Q, φ (ιR q.out * x)

variable {d R}

private theorem finite_torusTransfer_cosets (F : Finset T) (x : T) :
    {q : Q | ∃ y ∈ F, (((ιR q.out * x) * y⁻¹ : T) : E) ∈ H}.Finite := by
  -- Left cosets of `H` are represented by the inverses in this right quotient.
  let j (q : Q) : T ⧸ H.subgroupOf T := QuotientGroup.mk ((ιR q.out * x)⁻¹)
  have hj : Function.Injective j := by
    intro q q' h
    have hm := QuotientGroup.eq.mp h
    change (((ιR q.out * x)⁻¹⁻¹ * (ιR q'.out * x)⁻¹ : T) : E) ∈ H at hm
    rw [inv_inv, mul_inv_rev, mul_assoc, mul_inv_cancel_left, ← map_inv, ← map_mul] at hm
    have hr : q.out / q'.out ∈ B := by
      change ((ιR (q.out / q'.out)) : E) ∈ H
      rw [div_eq_mul_inv]
      exact hm
    simpa only [QuotientGroup.out_eq'] using
      (QuotientGroup.eq_iff_div_mem (N := B)).mpr hr
  refine Set.Finite.of_finite_image ((F.finite_toSet.image fun y : T =>
    (QuotientGroup.mk y⁻¹ : T ⧸ H.subgroupOf T)).subset ?_) hj.injOn
  rintro _ ⟨q, ⟨y, hy, h⟩, rfl⟩
  refine ⟨y, hy, (QuotientGroup.eq.mpr ?_).symm⟩
  change (((ιR q.out * x)⁻¹⁻¹ * y⁻¹ : T) : E) ∈ H
  simpa only [inv_inv] using h

private theorem finite_torusTransfer_support {φ : T → ℂ}
    (hφ : φ ∈ kpTorusInducedFunctions p T H d.H_le χ') (x : T) :
    (Function.support fun q : Q => φ (ιR q.out * x)).Finite := by
  obtain ⟨F, hF⟩ := d.exists_finset_support hφ.2.1 hφ.2.2
  exact (finite_torusTransfer_cosets (d := d) (R := R) F x).subset fun q hq => hF _ hq

private theorem torusTransfer_term_eq (hR : ∀ b, χ₀ (R b) = 1) {φ : T → ℂ}
    (hφ : ∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x)
    {b b' : Γ} (hb : (QuotientGroup.mk b : Q) = QuotientGroup.mk b') (x : T) :
    φ (ιR b * x) = φ (ιR b' * x) := by
  let k := b / b'
  have hk : (R k : E) ∈ H := (QuotientGroup.eq_iff_div_mem (N := B)).mp hb
  have hkb : k * b' = b := by simp [k, div_eq_mul_inv, mul_assoc]
  have hχ : χ' ⟨R k, hk⟩ = 1 := (d.agree _ (R k).2 hk).symm.trans (hR k)
  rw [← hkb, map_mul, mul_assoc]
  change φ (⟨((⟨R k, hk⟩ : H) : E), d.H_le hk⟩ * (ιR b' * x)) = _
  rw [hφ, hχ, Units.val_one, one_mul]

/-- The rational-torus inverse of section averaging is a sum on a common finite
set of rational cosets for a family with fixed inducing character and level. -/
def KPSectionAverageUniformInverseStatement [MeasurableSpace (H ⧸ S.subgroupOf H)]
    (μ : Measure (H ⧸ S.subgroupOf H)) (α : Type*) [IsTopologicalGroup E]
    [BorelSpace (H ⧸ S.subgroupOf H)] [CompactSpace (H ⧸ S.subgroupOf H)]
    [IsProbabilityMeasure μ] [SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ] : Prop :=
  ∀ (_hp : Continuous p) (_hTT : T ≤ borelTorusPreimage p) (hT : T ≤ borelPreimage p),
    (∀ b, χ₀ (R b) = 1) →
    (∀ s : S, ∃ b : Γ, ∃ z ∈ P, (s : E) = (R b : E) * z) →
    (∀ b : Γ, borelHalfModulus p ⟨(ιR b : E), hT (ιR b).2⟩ = 1) →
    ∀ f : α → E → ℂ,
      (∀ᶠ u in 𝓝 (1 : E), AdelicGL.infinite K r (p u) = 1 →
        ∀ i g, f i (g * u) = f i g) →
      (∀ i (s : S) g, f i (s * g) = kpSectionFactor p S (d.S_le.trans hT) χ₀ s * f i g) →
      ∀ g, let term (i : α) (q : Q) :=
        kpSectionAverage p H S (d.H_le.trans hT) χ' μ (f i) ((ιR q.out : E) * g)
      ∃ F : Finset Q, ∀ i, (∀ q ∉ F, term i q = 0) ∧ (∑ q ∈ F, term i q) = f i g

variable [IsTopologicalGroup E]

private theorem torusTransfer_mem (hR : ∀ b, χ₀ (R b) = 1)
    (hS : ∀ s : S, ∃ b : Γ, ∃ z ∈ P, (s : E) = (R b : E) * z)
    {φ : T → ℂ} (hφ : φ ∈ kpTorusInducedFunctions p T H d.H_le χ') :
    torusTransfer d R φ ∈ kpTorusInducedFunctions p T S d.S_le χ₀ := by
  have hlevel : HasFiniteLevel (p.comp T.subtype) (torusTransfer d R φ) := by
    filter_upwards [hφ.2.1] with u hu hfin x
    exact tsum_congr fun q => by
      rw [← mul_assoc, hu hfin]
  have hleft (s : S) (x : T) :
      torusTransfer d R φ (Subgroup.inclusion d.S_le s * x) =
        (χ₀ s : ℂ) * torusTransfer d R φ x := by
    obtain ⟨b, z, hz, hsz⟩ := hS s
    let m : H := ⟨z, d.P_le_H hz⟩
    have hsχ : χ₀ s = χ' m := by
      have hs : s = R b * ⟨z, d.P_le_S hz⟩ := Subtype.ext hsz
      rw [hs, map_mul, hR, one_mul, d.agree _ (d.P_le_S hz) (d.P_le_H hz)]
    let shift : Q ≃ Q := Equiv.mulRight (QuotientGroup.mk b : Q)
    calc
      _ = ∑' q : Q, (χ' m : ℂ) * φ (ιR (shift q).out * x) := by
        unfold torusTransfer
        refine tsum_congr fun q => ?_
        have hprod : ιR q.out * (Subgroup.inclusion d.S_le s * x) =
            Subgroup.inclusion d.H_le m * (ιR (q.out * b) * x) := by
          apply Subtype.ext
          change (R q.out : E) * ((s : E) * x) = z * ((R (q.out * b) : E) * x)
          rw [hsz, map_mul, Subgroup.coe_mul, ← mul_assoc, ← mul_assoc,
            ← d.P_central z hz _ (d.S_le (S.mul_mem (R q.out).2 (R b).2)), mul_assoc]
        rw [hprod]
        refine (hφ.2.2 m (ιR (q.out * b) * x)).trans ?_
        congr 1
        apply torusTransfer_term_eq (d := d) (R := R) hR hφ.2.2 _ x
        calc
          (QuotientGroup.mk (q.out * b) : Q) = shift q := by
            change QuotientGroup.mk (q.out * b) = q * QuotientGroup.mk b
            rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']
          _ = QuotientGroup.mk (shift q).out := (QuotientGroup.out_eq' _).symm
      _ = _ := by
        rw [tsum_mul_left, hsχ]
        exact congrArg ((χ' m : ℂ) * ·) (shift.tsum_eq (fun q : Q => φ (ιR q.out * x)))
  refine ⟨d.continuous_of_hasFiniteLevel hlevel (fun z hz x => ?_), hlevel, hleft⟩
  exact (hleft ⟨z, d.P_le_S hz⟩ x).trans
    (congrArg (fun c : ℂˣ => (c : ℂ) * torusTransfer d R φ x) (d.agree _ _ _))

omit [IsTopologicalGroup E] in
private theorem gamma_inv_eq_beta (s : S) (h : H) :
    d.gamma s⁻¹ (QuotientGroup.mk h) = (d.beta (Subgroup.inclusion d.S_le s) h : ℂ) := by
  rw [d.gamma_mk, IsKPTorusStoneVonNeumannDatum.beta]
  apply congrArg (fun m : H => (χ' m : ℂ))
  apply Subtype.ext
  change ⁅(h : E), (s : E)⁻¹⁆ = ⁅(s : E), (h : E)⁆
  have hcomm := commutatorElement_mul_right_of_commute (a := (h : E)) (b := (s : E))
    (c := (s : E)⁻¹) (d.commutator_central (d.H_le h.2) (d.S_le (S.inv_mem s.2)) (d.S_le s.2))
  rw [mul_inv_cancel, commutatorElement_one_right] at hcomm
  rw [eq_inv_of_mul_eq_one_right hcomm.symm]
  simp only [commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]

variable [MeasurableSpace (H ⧸ S.subgroupOf H)] [hBorel : BorelSpace (H ⧸ S.subgroupOf H)]
  [hCompact : CompactSpace (H ⧸ S.subgroupOf H)] (μ : Measure (H ⧸ S.subgroupOf H))
  [hProbability : IsProbabilityMeasure μ] [hInvariant : SMulInvariantMeasure H (H ⧸ S.subgroupOf H) μ]

omit hCompact in
include hProbability hInvariant in
private theorem integral_gamma_inv (s : S) :
    (∫ q, d.gamma s⁻¹ q ∂μ) = if (s : E) ∈ H then 1 else 0 := by
  by_cases hs : (s : E) ∈ H
  · have hconst : d.gamma s⁻¹ = fun _ => 1 := by
      funext q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      rw [gamma_inv_eq_beta, d.beta_of_mem_H hs, Units.val_one]
    simp [hs, hconst]
  · obtain ⟨m, hm⟩ := d.exists_beta_ne_one (y := Subgroup.inclusion d.S_le s) hs
    have hmul (q : L) : d.gamma s⁻¹ (m • q) =
        (d.beta (Subgroup.inclusion d.S_le s) m : ℂ) * d.gamma s⁻¹ q := by
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective q
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, gamma_inv_eq_beta, gamma_inv_eq_beta,
        IsKPTorusStoneVonNeumannDatum.beta, IsKPTorusStoneVonNeumannDatum.beta,
        IsKPTorusStoneVonNeumannDatum.beta]
      have hc : (⟨⁅(s : E), ((m * h : H) : E)⁆,
          d.commutator_mem_H (d.S_le s.2) (d.H_le (m * h).2)⟩ : H) =
          ⟨⁅(s : E), (m : E)⁆, d.commutator_mem_H (d.S_le s.2) (d.H_le m.2)⟩ *
          ⟨⁅(s : E), (h : E)⁆, d.commutator_mem_H (d.S_le s.2) (d.H_le h.2)⟩ :=
        Subtype.ext (commutatorElement_mul_right_of_commute
          (d.commutator_central (d.S_le s.2) (d.H_le h.2) (d.H_le m.2)))
      simpa only [map_mul, Units.val_mul, Subgroup.coe_inclusion] using
        congrArg (fun m : H => (χ' m : ℂ)) hc
    have he := integral_smul_eq_self (μ := μ) (d.gamma s⁻¹) (g := m)
    simp_rw [hmul, integral_const_mul] at he
    rw [ite_eq_right hs]
    exact (mul_eq_zero.mp (show ((d.beta (Subgroup.inclusion d.S_le s) m : ℂ) - 1) *
      (∫ q, d.gamma s⁻¹ q ∂μ) = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left
      (sub_ne_zero.mpr fun h => hm (Units.ext h))

include hBorel hCompact hProbability hInvariant

private theorem torusAverage_transfer (hR : ∀ b, χ₀ (R b) = 1) {φ : T → ℂ}
    (hφ : ∀ (m : H) (x : T), φ (⟨m, d.H_le m.2⟩ * x) = (χ' m : ℂ) * φ x)
    (x : T) (hfin : (Function.support fun q : Q => φ (ιR q.out * x)).Finite) :
    kpTorusAverage T H S d.H_le χ' μ (torusTransfer d R φ) x = φ x := by
  let F := (hfin.insert (1 : Q)).toFinset
  have h₁ : (1 : Q) ∈ F := by simp [F]
  let term (q : Q) (l : L) := d.gamma (R q.out)⁻¹ l * φ (ιR q.out * x)
  have hterm (q : Q) (h : H) :
      (χ' h : ℂ)⁻¹ * φ (ιR q.out * (Subgroup.inclusion d.H_le h * x)) =
        term q (QuotientGroup.mk h) := by
    have hright := d.apply_mul_mem_H (φ := fun t => φ (t * x))
      (fun m t => by simpa only [mul_assoc] using hφ m (t * x)) (ιR q.out) h
    change φ (ιR q.out * Subgroup.inclusion d.H_le h * x) = _ at hright
    dsimp only [term]
    rw [← mul_assoc, hright, gamma_inv_eq_beta]
    field_simp [Units.ne_zero (χ' h)]
    exact mul_comm _ _
  have hintegrand (l : L) :
      kpTorusAverageIntegrand T H S d.H_le χ' (torusTransfer d R φ) x l =
        ∑ q ∈ F, term q l := by
    let h := kpCosetRepresentative H S l
    have hl : QuotientGroup.mk h = l := QuotientGroup.out_eq' l
    change (χ' h : ℂ)⁻¹ * (∑' q : Q, φ (ιR q.out * (Subgroup.inclusion d.H_le h * x))) = _
    rw [← tsum_mul_left]
    simp_rw [hterm, hl]
    refine tsum_eq_sum fun q hq => ?_
    have hzero : φ (ιR q.out * x) = 0 := by
      by_contra hnz
      exact hq ((hfin.insert (1 : Q)).mem_toFinset.mpr (Set.mem_insert_of_mem _ hnz))
    simp only [term, hzero, mul_zero]
  have hint (q : Q) : Integrable (term q) μ :=
    integrable_of_continuous_of_compactSpace μ
      ((d.isLocallyConstant_gamma (R q.out)⁻¹).continuous.mul continuous_const)
  have hmem (q : Q) : (R q.out : E) ∈ H ↔ q = 1 := by
    change q.out ∈ B ↔ q = 1
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.out_eq']
  unfold kpTorusAverage
  simp_rw [hintegrand]
  rw [integral_finsetSum F (fun q _ => hint q)]
  simp_rw [term, integral_mul_const, integral_gamma_inv μ, hmem]
  rw [Finset.sum_eq_single 1 (fun q _ hq => by simp [hq]) (fun h => (h h₁).elim), ite_eq_left rfl,
    one_mul]
  have hq : (QuotientGroup.mk ((1 : Q).out) : Q) = QuotientGroup.mk (1 : Γ) := by
    rw [QuotientGroup.out_eq', QuotientGroup.mk_one]
  simpa only [map_one, one_mul] using
    torusTransfer_term_eq (d := d) (R := R) hR hφ hq x

private theorem hasSum_torusAverage (hR : ∀ b, χ₀ (R b) = 1)
    (hS : ∀ s : S, ∃ b : Γ, ∃ z ∈ P, (s : E) = (R b : E) * z)
    {f : T → ℂ} (hf : f ∈ kpTorusInducedFunctions p T S d.S_le χ₀) (x : T) :
    HasSum (fun q : Q => kpTorusAverage T H S d.H_le χ' μ f (ιR q.out * x)) (f x) := by
  let φ := kpTorusAverage T H S d.H_le χ' μ f
  have hφ : φ ∈ kpTorusInducedFunctions p T H d.H_le χ' := d.average_mem μ hf
  have hfin := finite_torusTransfer_support (d := d) (R := R) hφ
  have hTφ := torusTransfer_mem (d := d) (R := R) hR hS hφ
  have hEq : (⟨torusTransfer d R φ, hTφ⟩ : kpTorusInducedFunctions p T S d.S_le χ₀) = ⟨f, hf⟩ := by
    apply d.averageMap_injective μ
    apply Subtype.ext
    funext y
    exact torusAverage_transfer (d := d) (R := R) μ hR hφ.2.2 y (hfin y)
  have hval : torusTransfer d R φ x = f x := congrFun (congrArg Subtype.val hEq) x
  rw [← hval]
  exact (summable_of_hasFiniteSupport (hfin x)).hasSum

theorem kpSectionAverageUniformInverse (α : Type*) :
    KPSectionAverageUniformInverseStatement (d := d) (R := R) μ α := by
  intro hp hTT hT hR hS hδ f hfl hf g term
  let φ (i : α) := kpSectionTorusSlice p T hT (f i) g
  let ψ (i : α) := kpTorusAverage T H S d.H_le χ' μ (φ i)
  have hφS (i : α) (s : S) (x : T) : φ i (⟨s, d.S_le s.2⟩ * x) = (χ₀ s : ℂ) * φ i x :=
    kpSectionTorusSlice_mul_left p hT d.S_le χ₀ (hf i) g s x
  have hφfl : ∀ᶠ u : T in 𝓝 (1 : T), AdelicGL.infinite K r (p u) = 1 →
      ∀ i (x : T), φ i (x * u) = φ i x :=
    kpSectionTorusSlice_eventually_rightInvariant p hp hTT hT f hfl g
  have hφ (i : α) : φ i ∈ kpTorusInducedFunctions p T S d.S_le χ₀ := by
    have hlev : HasFiniteLevel (p.comp T.subtype) (φ i) :=
      hφfl.mono fun _ hy hu x => hy hu i x
    refine ⟨d.continuous_of_hasFiniteLevel hlev ?_, hlev, hφS i⟩
    intro a ha x
    have heq := hφS i ⟨a, d.P_le_S ha⟩ x
    rw [d.agree _ (d.P_le_S ha) (d.P_le_H ha)] at heq
    exact heq
  obtain ⟨U, hU, hUφ⟩ := eventually_iff_exists_mem.mp hφfl
  have hψU (i : α) (u : T) (hu : u ∈ U) (hinf : AdelicGL.infinite K r (p u) = 1)
      (x : T) : ψ i (x * u) = ψ i x := by
    unfold ψ kpTorusAverage
    congr 1
    funext q
    simp only [kpTorusAverageIntegrand, ← mul_assoc, hUφ u hu hinf i]
  obtain ⟨F, hF⟩ := d.exists_finset_of_rightInvariant U hU
  have hfin := finite_torusTransfer_cosets (d := d) (R := R) F 1
  let F' := hfin.toFinset
  have hzero (i : α) (q : Q) (hq : q ∉ F') : ψ i (ιR q.out * 1) = 0 := by
    by_contra hnz
    exact hq (hfin.mem_toFinset.mpr (hF (ψ i) (d.average_mem μ (hφ i)).2.2 (hψU i) _ hnz))
  have hterm (i : α) (q : Q) : ψ i (ιR q.out * 1) = term i q := by
    rw [mul_one]
    change kpTorusAverage T H S d.H_le χ' μ (kpSectionTorusSlice p T hT (f i) g) (ιR q.out) =
      term i q
    rw [kpTorusAverage_kpSectionTorusSlice, hδ, Units.val_one, inv_one, one_mul]
  have hφone (i : α) : φ i 1 = f i g := by
    change kpSectionTorusSlice p T hT (f i) g 1 = f i g
    have h1 : borelHalfModulus p ⟨((1 : T) : E), hT (1 : T).2⟩ = 1 :=
      map_one (borelHalfModulus p)
    rw [kpSectionTorusSlice_apply, h1, Units.val_one, inv_one, one_mul, OneMemClass.coe_one, one_mul]
  refine ⟨F', fun i => ⟨fun q hq => (hterm i q).symm.trans (hzero i q hq), ?_⟩⟩
  have hsum : (∑' q : Q, ψ i (ιR q.out * 1)) = φ i 1 :=
    (hasSum_torusAverage (d := d) (R := R) μ hR hS (hφ i) 1).tsum_eq
  rw [tsum_eq_sum (hzero i)] at hsum
  simpa only [hterm, hφone] using hsum

end Torus

/-- The two inversion identities for the section average and the rational-torus transfer. -/
theorem kpStarInverseTransfer : KPStarInverseTransferStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift
    hζ c hc ρ hJ s hs hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity _ _).mp a.property)
  change KPStarInverseTransferProperties D c hOpen hπ hA σ hσ ε
  let E := D.cocycle.Extension
  let : TopologicalSpace E := D.adelicTopology
  let : IsTopologicalGroup E := D.adelic_isTopologicalGroup hOpen
  let p := kpNumberFieldAdelicProjection D
  let T := kpAdelicTorusPreimage D
  let S := kpRationalPowerCenterSubgroup D c σ
  let P := kpPowerCenterPreimage D c
  let Z := kpCoefficientSubgroup D
  have hTB := kpAdelicTorusPreimage_le_borelPreimage D
  have hSmax : T ⊓ Subgroup.centralizer (S : Set E) = S :=
    kpAdelicTorusMaximalAbelian.2 K n hζ r c hc ρ J hJ s hs hcoeff hTor
  have hSle : S ≤ T := kpRationalPowerCenterSubgroup_le_kpAdelicTorusPreimage D c σ hσ
  have hPS : P ≤ S := le_sup_right
  have hZP : Z ≤ P := kpCoefficientSubgroup_le_kpPowerCenterPreimage D c
  have hskew (a b : _root_.IdeleGroup K) :
      (ideleHilbertPairing hζ)⁻¹ b a = ((ideleHilbertPairing hζ)⁻¹ a b)⁻¹ := by
    simp only [MonoidHom.inv_apply, ideleHilbertPairing_swap hζ a b]
  have hPcent (a : E) (ha : a ∈ P) (b : E) (hb : b ∈ T) : a * b = b * a := by
    refine kpPowerCenterPreimage_central D c (ideleHilbertPairing hζ)⁻¹ hskew hA ?_ ha hb
    intro x y t w hx hy
    exact kpIdelicDiagonal_commute_iff hζ c D hc ρ s
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ) (ideleHilbertPairing hζ)⁻¹
      (Or.inr ⟨rfl, rfl⟩) (fun _ => rfl) hcoeff hx hy
  have hdecomp := WeilHilbertSymbol.kpLocalTameTorus_decomposition_of_commutes
    hζ c hc ρ hJ s hs hcoeff
  intro ω hω H hH hPH hT ω' hω'
  obtain ⟨ω₀, hω₀⟩ := exists_kpRationalExtension D c σ hσ hPcent hω
  let Hs := kpAdelicLocalProduct D H
  let Q := kpStarQuotient D c σ H
  have hHmax : T ⊓ Subgroup.centralizer (Hs : Set E) = Hs :=
    kpAdelicTorusPreimage_inf_centralizer_kpAdelicLocalProduct D H hH
  have hP_local := kpLocalPowerCenterPreimage_le_of_adelic_central D H c hH hPcent
  let d : IsKPTorusStoneVonNeumannDatum p T S Hs P Z ω₀ ω' := {
    S_le := hSle
    H_le := hT
    H_comm := fun _ ha _ hb => kpAdelicLocalProduct_commute D H hH.2.1 ha hb
    H_max := fun x hx hcom => by
      rw [← hHmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    S_comm := fun a ha b hb => by
      have ha' : a ∈ T ⊓ Subgroup.centralizer (S : Set E) := hSmax.symm ▸ ha
      exact (Subgroup.mem_centralizer_iff.mp ha'.2 b hb).symm
    S_max := fun x hx hcom => by
      rw [← hSmax]
      exact ⟨hx, Subgroup.mem_centralizer_iff.mpr (fun z hz => (hcom z hz).symm)⟩
    Z_le_S := hZP.trans hPS
    Z_le_H := hZP.trans hPH
    Z_finite := kpCoefficientSubgroup_finite D
    Z_central := fun _ hz x _ => kpCoefficientSubgroup_central D hz x
    commutator_mem := fun _ hx _ hy => commutatorElement_mem_kpCoefficientSubgroup D hx hy
    P_le_S := hPS
    P_le_H := hPH
    P_central := hPcent
    agree := kpRationalExtension_eq_kpStarCharacter hσ hPcent hω₀ hω'
    eq_one_of_mem_Z := fun _ hz => kpStarCharacter_eq_one_of_mem_kpCoefficientSubgroup hε hω hω' hz
    continuous_χ' := hω'.1
    isOpen_H := isOpen_kpAdelicLocalProduct D H hOpen c hH hπ hP_local
    small := kpAdelicTorus_small D hOpen c hπ
    support := kpAdelicTorus_support D c H hdecomp hH hP_local }
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let : CompactSpace Q := compactSpace_kpStarQuotient D c H hdecomp σ hOpen hπ hH
  intro μ hμ hμH
  let : IsProbabilityMeasure μ := hμ
  let : SMulInvariantMeasure Hs Q μ := hμH
  let R : (Fin r → Kˣ) →* S :=
    (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K)).codRestrict S
      (fun t => Subgroup.mem_sup_left ⟨t, rfl⟩)
  let lift : (Fin r → Kˣ) →* T := (Subgroup.inclusion d.S_le).comp R
  let C := (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H
  have hR (t : Fin r → Kˣ) : ω₀ (R t) = 1 := hω₀.2 t (R t) rfl
  have hS (s : S) : ∃ t : Fin r → Kˣ, ∃ z ∈ P, (s : E) = (R t : E) * z :=
    exists_eq_mul_of_mem_kpRationalPowerCenterSubgroup D c σ hσ s.2
  have hδ (t : Fin r → Kˣ) : borelHalfModulus p ⟨lift t, hTB (lift t).2⟩ = 1 :=
    borelHalfModulus_eq_one_of_map_eq_rational _ t (hσ _)
  have hslice_one (f : E → ℂ) (g : E) : kpSectionTorusSlice p T hTB f g 1 = f g := by
    have h1 : borelHalfModulus p ⟨((1 : T) : E), hTB (1 : T).2⟩ = 1 :=
      map_one (borelHalfModulus p)
    rw [kpSectionTorusSlice_apply, h1, Units.val_one, inv_one, one_mul, OneMemClass.coe_one, one_mul]
  refine ⟨?_, ?_⟩
  · intro f hf g
    let fT := kpSectionTorusSlice p T hTB f g
    have hfT : fT ∈ kpTorusInducedFunctions p T S d.S_le ω₀ :=
      kpSectionTorusSlice_mem_kpTorusInducedFunctions p
        (kpNumberFieldAdelicProjection_continuous D hOpen hπ) T S le_rfl hTB d.S_le ω₀
        hf.1.1 hf.1.2.2.1
        (kpEisensteinSections_mul_of_mem_rational D c σ hσ hOpen hπ hA ω ω₀ hω₀ hf) g
    have hsum : HasSum (fun q : C => kpTorusAverage T Hs S d.H_le ω' μ fT (lift q.out * 1))
        (fT 1) := hasSum_torusAverage (d := d) (R := R) μ hR hS hfT 1
    have hterm (q : C) :
        kpTorusAverage T Hs S d.H_le ω' μ fT (lift q.out * 1) =
          kpSectionAverage p Hs S (hT.trans hTB) ω' μ f ((lift q.out : E) * g) := by
      rw [mul_one]
      change kpTorusAverage T Hs S d.H_le ω' μ (kpSectionTorusSlice p T hTB f g) (lift q.out) = _
      rw [kpTorusAverage_kpSectionTorusSlice, hδ, Units.val_one, inv_one, one_mul]
    change HasSum (fun q : C =>
      kpSectionAverage p Hs S (hT.trans hTB) ω' μ f ((lift q.out : E) * g)) (f g)
    have hf1 : fT 1 = f g := hslice_one f g
    simpa only [hterm, hf1] using hsum
  · intro W hW hWfin g
    let φ := kpSectionTorusSlice p T hTB W g
    have hφ (m : Hs) (x : T) :
        φ (⟨m, d.H_le m.2⟩ * x) = (ω' m : ℂ) * φ x := by
      change kpSectionTorusSlice p T hTB W g (⟨m, d.H_le m.2⟩ * x) =
        (ω' m : ℂ) * kpSectionTorusSlice p T hTB W g x
      rw [kpSectionTorusSlice_apply, kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul,
        Subgroup.coe_mul, mul_assoc]
      change _ * W ((m : E) * ((x : E) * g)) = _
      rw [hW m]
      have hδm : (⟨(((⟨m, d.H_le m.2⟩ : T) : E)), hTB (d.H_le m.2)⟩ :
          borelPreimage p) = ⟨m, (hT.trans hTB) m.2⟩ := rfl
      rw [hδm]
      have hm : (borelHalfModulus p ⟨m, (hT.trans hTB) m.2⟩ : ℂ) ≠ 0 := Units.ne_zero _
      have hx : (borelHalfModulus p ⟨x, hTB x.2⟩ : ℂ) ≠ 0 := Units.ne_zero _
      field_simp
      rfl
    have hterm (q : C) (t : T) :
        φ (lift q.out * t) = (borelHalfModulus p ⟨t, hTB t.2⟩ : ℂ)⁻¹ *
          W ((lift q.out : E) * ((t : E) * g)) := by
      change kpSectionTorusSlice p T hTB W g (lift q.out * t) = _
      rw [kpSectionTorusSlice_apply, borelHalfModulus_subgroup_mul, hδ, Units.val_one, one_mul,
        Subgroup.coe_mul, mul_assoc]
    have htransfer : kpSectionTorusSlice p T hTB (kpStarTransfer D σ H W) g =
        torusTransfer d R φ := by
      funext t
      rw [kpSectionTorusSlice_apply, kpStarTransfer, ← tsum_mul_left]
      exact tsum_congr fun q : C => (hterm q t).symm
    have hfin : (Function.support fun q : C => φ (lift q.out * 1)).Finite := by
      refine (hWfin g).subset ?_
      intro q hq
      change φ (lift q.out * 1) ≠ 0 at hq
      change W ((lift q.out : E) * g) ≠ 0
      intro hz
      exact hq (by simp only [hterm, OneMemClass.coe_one, one_mul, hz, mul_zero])
    rw [kpSectionAverage_eq_kpTorusAverage p T Hs S hTB hT, htransfer]
    exact (torusAverage_transfer (d := d) (R := R) μ hR hφ 1 hfin).trans (hslice_one W g)

end Langlands.KazhdanPatterson
