import Langlands.Representation.Plancherel.CompactFamilyTestDual
import Langlands.Representation.Plancherel.CompactIntertwiningCompression
import Langlands.Representation.Plancherel.DynamicOppositeContragredientScalarReduction
import Langlands.Representation.Jacquet.BlockCompressionProof

/-! # Nondegeneracy of the compact-picture duality pairing

Test sections on `(P ∩ K) Q` exist in compact pictures. With them, the compact-picture duality
pairing `⟨φ, φ̌⟩ = ∫_K φ̌(k)(φ(k)) dk` is nondegenerate in each argument. For an open subgroup
`Q`, every linear form on the `Q ∩ K`-fixed sections (when these form a finite-dimensional
space) is the pairing with a `Q ∩ K`-fixed section of the contragredient. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Plancherel

open Aubert.General Induction

universe uG uV

section TestSection

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (A : SmoothRep.{0, uG, uV} ℂ M) (Q : Subgroup K) (x : A)

set_option hygiene false in
local notation "σK" => compactPictureInducingRepresentation h K A
set_option hygiene false in
local notation "PK" => P.comap K.toSubgroup.subtype

/-- The function on `K` equal to `σ(p) x` at `p q` (`p ∈ P ∩ K`, `q ∈ Q`) and to `0` off
`(P ∩ K) Q`. It is well defined when `x` is fixed by `σ` on `P ∩ Q`. -/
def compactTestValue (k : K) : A := by
  classical
  exact if hk : ∃ p ∈ PK, ∃ q ∈ Q, k = p * q then
    σK ⟨Classical.choose hk, (Classical.choose_spec hk).1⟩ x else 0

variable {h K A Q x}

omit [IsTopologicalGroup G] in
/-- Two decompositions `p q = p' q'` give the same value `σ(p) x = σ(p') x`. -/
theorem compactTestValue_aux (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (p p' : PK) (q q' : K)
    (hq : q ∈ Q) (hq' : q' ∈ Q) (he : (p : K) * q = p' * q') : σK p x = σK p' x := by
  have hr : (p' : K)⁻¹ * p = q' * q⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← he, mul_inv_cancel_right]
  let r : PK := ⟨(p' : K)⁻¹ * p, (P.comap K.toSubgroup.subtype).mul_mem
    ((P.comap K.toSubgroup.subtype).inv_mem p'.2) p.2⟩
  have hrQ : (r : K) ∈ Q := by
    change (p' : K)⁻¹ * p ∈ Q
    rw [hr]
    exact Q.mul_mem hq' (Q.inv_mem hq)
  have hpr : p = p' * r := Subtype.ext (mul_inv_cancel_left (p' : K) (p : K)).symm
  rw [hpr, map_mul, Module.End.mul_apply, hx r hrQ]

omit [IsTopologicalGroup G] in
/-- The value of the test function at `p q`. -/
theorem compactTestValue_mul (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (p : PK) (q : K)
    (hq : q ∈ Q) : compactTestValue h K A Q x ((p : K) * q) = σK p x := by
  classical
  have hk : ∃ p' ∈ PK, ∃ q' ∈ Q, (p : K) * q = p' * q' := ⟨p, p.2, q, hq, rfl⟩
  unfold compactTestValue
  rw [dite_eq_left_of_eq_true (eq_true hk)]
  exact (compactTestValue_aux hx p ⟨_, (Classical.choose_spec hk).1⟩ q _ hq
    (Classical.choose_spec hk).2.choose_spec.1 (Classical.choose_spec hk).2.choose_spec.2).symm

omit [IsTopologicalGroup G] in
/-- The test function vanishes off `(P ∩ K) Q`. -/
theorem compactTestValue_eq_zero (k : K) (hk : k ∉ compactTestSupport P K Q) :
    compactTestValue h K A Q x k = 0 := by
  classical
  unfold compactTestValue
  exact dite_eq_right_of_eq_false (eq_false hk)

omit [IsTopologicalGroup G] in
/-- The test function is covariant under `P ∩ K`. -/
theorem compactTestValue_covariant (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (p₀ : PK)
    (k : K) :
    compactTestValue h K A Q x ((p₀ : K) * k) = σK p₀ (compactTestValue h K A Q x k) := by
  by_cases hk : k ∈ compactTestSupport P K Q
  · obtain ⟨p, hp, q, hq, rfl⟩ := hk
    calc compactTestValue h K A Q x ((p₀ : K) * (p * q))
        = compactTestValue h K A Q x (((p₀ * ⟨p, hp⟩ : PK) : K) * q) :=
          congrArg (compactTestValue h K A Q x) (mul_assoc _ _ _).symm
      _ = σK (p₀ * ⟨p, hp⟩) x := compactTestValue_mul hx _ q hq
      _ = σK p₀ (σK ⟨p, hp⟩ x) := by rw [map_mul, Module.End.mul_apply]
      _ = σK p₀ (compactTestValue h K A Q x (p * q)) :=
          (congrArg (σK p₀) (compactTestValue_mul hx ⟨p, hp⟩ q hq)).symm
  · have hk' : (p₀ : K) * k ∉ compactTestSupport P K Q := by
      rintro ⟨p, hp, q, hq, he⟩
      exact hk ⟨(p₀ : K)⁻¹ * p, (P.comap K.toSubgroup.subtype).mul_mem
        ((P.comap K.toSubgroup.subtype).inv_mem p₀.2) hp, q, hq, by
        rw [mul_assoc, ← he, inv_mul_cancel_left]⟩
    rw [compactTestValue_eq_zero k hk, compactTestValue_eq_zero _ hk', map_zero]

omit [IsTopologicalGroup G] in
/-- The test function is right invariant under `Q`. -/
theorem compactTestValue_mul_right (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (k q : K)
    (hq : q ∈ Q) : compactTestValue h K A Q x (k * q) = compactTestValue h K A Q x k := by
  by_cases hk : k ∈ compactTestSupport P K Q
  · obtain ⟨p, hp, q', hq', rfl⟩ := hk
    calc compactTestValue h K A Q x (p * q' * q)
        = compactTestValue h K A Q x (((⟨p, hp⟩ : PK) : K) * (q' * q)) :=
          congrArg (compactTestValue h K A Q x) (mul_assoc _ _ _)
      _ = σK ⟨p, hp⟩ x := compactTestValue_mul hx _ _ (Q.mul_mem hq' hq)
      _ = compactTestValue h K A Q x (p * q') := (compactTestValue_mul hx ⟨p, hp⟩ q' hq').symm
  · have hk' : k * q ∉ compactTestSupport P K Q := by
      rintro ⟨p, hp, q', hq', he⟩
      exact hk ⟨p, hp, q' * q⁻¹, Q.mul_mem hq' (Q.inv_mem hq), by
        rw [← mul_assoc, ← he, mul_inv_cancel_right]⟩
    rw [compactTestValue_eq_zero k hk, compactTestValue_eq_zero _ hk']

variable (h K A Q x)

/-- **The test section on `(P ∩ K) Q`.** For an open subgroup `Q` of `K` and a vector `x`
fixed by `σ` on `P ∩ Q`, the compact-picture section equal to `σ(p) x` at `p q` and to `0` off
`(P ∩ K) Q`. -/
def compactTestSection (hQ : IsOpen (Q : Set K)) (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) :
    CompactInductionPicture h K A :=
  smoothFunctionOf PK σK (compactTestValue h K A Q x) (compactTestValue_covariant hx)
    ⟨Q, hQ⟩ (fun q k => compactTestValue_mul_right hx k q q.2)

variable {h K A Q x}

omit [IsTopologicalGroup G] in
/-- The test section equals `x` on `Q`. -/
theorem compactTestSection_eval_of_mem (hQ : IsOpen (Q : Set K))
    (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (q : Q) :
    eval _ _ (compactTestSection h K A Q x hQ hx) q = x := by
  have h1 := compactTestValue_mul hx 1 (q : K) q.2
  rw [map_one, Module.End.one_apply] at h1
  exact (congrArg (compactTestValue h K A Q x) (one_mul (q : K)).symm).trans h1

omit [IsTopologicalGroup G] in
/-- The test section vanishes off `(P ∩ K) Q`. -/
theorem compactTestSection_eval_eq_zero (hQ : IsOpen (Q : Set K))
    (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (k : K) (hk : k ∉ compactTestSupport P K Q) :
    eval _ _ (compactTestSection h K A Q x hQ hx) k = 0 :=
  compactTestValue_eq_zero k hk

omit [IsTopologicalGroup G] in
/-- The test section is right invariant under `Q`. -/
theorem compactTestSection_eval_mul (hQ : IsOpen (Q : Set K))
    (hx : ∀ p : PK, (p : K) ∈ Q → σK p x = x) (q : Q) (k : K) :
    eval _ _ (compactTestSection h K A Q x hQ hx) (k * q) =
      eval _ _ (compactTestSection h K A Q x hQ hx) k :=
  compactTestValue_mul_right hx k q q.2

end TestSection

section FixedSubgroup

variable {G : Type uG} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hm : Continuous h.projection)

include hm in
/-- Every vector `x` is fixed by `σ` on `P ∩ Q` for some open subgroup `Q` of `K`. -/
theorem exists_compactPicture_fixed (A : SmoothRep.{0, uG, uV} ℂ M) (x : A) :
    ∃ Q : Subgroup K, IsOpen (Q : Set K) ∧ ∀ p : P.comap K.toSubgroup.subtype, (p : K) ∈ Q →
      compactPictureInducingRepresentation h K A p x = x := by
  obtain ⟨Hx, hHx⟩ := A.isSmooth x
  let Hp : OpenSubgroup P := Hx.comap h.projection hm
  obtain ⟨O, hO, he⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp Hp.isOpen
  have h1 : (1 : G) ∈ O := by
    have hh : (1 : P) ∈ (Subtype.val : P → G) ⁻¹' O :=
      (Set.ext_iff.mp he (1 : P)).mpr Hp.one_mem
    exact hh
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean O (hO.mem_nhds h1)
  refine ⟨V.toSubgroup.comap K.toSubgroup.subtype, V.isOpen.preimage continuous_subtype_val, ?_⟩
  intro p hp
  have hpO : ((p : K) : G) ∈ O := hV hp
  have hpH : (⟨((p : K) : G), p.2⟩ : P) ∈ Hp := (Set.ext_iff.mp he _).mp hpO
  exact hHx ⟨_, hpH⟩

end FixedSubgroup

section Nondegeneracy

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- **The compact pairing of a test section.** Let `φ` be a compact-picture section for `A`
that equals `x` on an open subgroup `Q` of `K` and vanishes off `(P ∩ K) Q`, and let `φ̌` be a
compact-picture section for the smooth contragredient that is right invariant under `Q`. Then
`⟨φ, φ̌⟩ = μ((P ∩ K) Q) · φ̌(1)(x)`, for the Haar probability `μ` on `K`. -/
theorem compactPictureDualPairing_eq_of_test_left (A : SmoothRep.{0, uG, uV} ℂ M)
    (Q : Subgroup K) (hQ : IsOpen (Q : Set K))
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient)
    (x : A)
    (hφQ : ∀ q : Q, eval _ _ φ q = x)
    (hφ0 : ∀ k : K, k ∉ compactTestSupport P K Q → eval _ _ φ k = 0)
    (hφ' : ∀ (q : Q) (k : K), eval _ _ φ' (k * q) = eval _ _ φ' k) :
    compactPictureDualPairing h K hK A φ φ' =
      ((CompactInduction.measure K hK (compactTestSupport P K Q)).toReal : ℂ) *
        smoothDualPairing A.representation
          (eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient) φ' 1) x := by
  have hS : MeasurableSet (compactTestSupport P K Q) :=
    (isOpen_compactTestSupport P K Q hQ).measurableSet
  unfold compactPictureDualPairing
  calc _ = ∫ k : K, (compactTestSupport P K Q).indicator
        (fun _ => smoothDualPairing A.representation
          (eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient) φ' 1) x) k
          ∂CompactInduction.measure K hK := by
        refine integral_congr_ae (ae_of_all _ fun k => ?_)
        by_cases hk : k ∈ compactTestSupport P K Q
        · rw [Set.indicator_of_mem hk]
          obtain ⟨p, hp, q, hq, rfl⟩ := hk
          have h1 := eval_covariant (P.comap K.toSubgroup.subtype)
            (compactPictureInducingRepresentation h K A.contragredient) φ' ⟨p, hp⟩ (q : K)
          have h2 := eval_covariant (P.comap K.toSubgroup.subtype)
            (compactPictureInducingRepresentation h K A) φ ⟨p, hp⟩ (q : K)
          have h3 := hφ' ⟨q, hq⟩ 1
          rw [one_mul] at h3
          refine (congrArg₂ (fun a b => smoothDualPairing A.representation a b)
            (h1.trans (congrArg _ h3)) (h2.trans (congrArg _ (hφQ ⟨q, hq⟩)))).trans ?_
          change smoothDualPairing A.representation
              (smoothContragredient A.representation _ _) (A.representation _ x) = _
          change smoothDualPairing A.representation _
              (A.representation _⁻¹ (A.representation _ x)) = _
          rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
          rfl
        · rw [Set.indicator_of_notMem hk]
          refine (congrArg (fun a => smoothDualPairing A.representation
            (eval _ (compactPictureInducingRepresentation h K A.contragredient) φ' k) a)
            (hφ0 k hk)).trans ?_
          exact map_zero _
    _ = _ := by rw [integral_indicator_const _ hS, Measure.real, Complex.real_smul]

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- The test support `(P ∩ K) Q` of an open subgroup `Q` of `K` has positive finite mass. -/
theorem compactTestSupport_measure_ne_zero (Q : Subgroup K) (hQ : IsOpen (Q : Set K)) :
    ((CompactInduction.measure K hK (compactTestSupport P K Q)).toReal : ℂ) ≠ 0 := by
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  let hmK : Measure.IsHaarMeasure (CompactInduction.measure K hK) :=
    CompactInduction.measure_isHaar K hK
  let _ : (CompactInduction.measure K hK).IsOpenPosMeasure := hmK.toIsOpenPosMeasure
  have hpos := (isOpen_compactTestSupport P K Q hQ).measure_pos (CompactInduction.measure K hK)
    ⟨1, 1, (P.comap K.toSubgroup.subtype).one_mem, 1, Q.one_mem, (mul_one 1).symm⟩
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hpos.ne' (measure_ne_top _ _)).ne'

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- Right translation by `k` moves the value at `k` to `1`. -/
theorem eval_compactPictureAction_one (A : SmoothRep.{0, uG, uV} ℂ M) (k : K)
    (φ : CompactInductionPicture h K A) :
    eval _ _ (compactPictureAction h K A k φ) 1 = eval _ _ φ k := by
  change eval _ _ φ (1 * k) = _
  rw [one_mul]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A compact-picture section that is not zero takes a nonzero value. -/
theorem exists_eval_ne_zero (A : SmoothRep.{0, uG, uV} ℂ M) (φ : CompactInductionPicture h K A)
    (hφ : φ ≠ 0) : ∃ k : K, eval _ _ φ k ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hφ (Subtype.ext (Subtype.ext (funext hall)))

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] in
/-- A smooth section is right invariant under some open subgroup of `K`. -/
theorem exists_eval_mul_right (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A) :
    ∃ Q : Subgroup K, IsOpen (Q : Set K) ∧ ∀ (q : Q) (k : K), eval _ _ φ (k * q) = eval _ _ φ k := by
  obtain ⟨L, hL⟩ := φ.property
  exact ⟨L.toSubgroup, L.isOpen, fun q k => congrArg (fun f => f.1 k) (hL ⟨q, q.2⟩)⟩

variable (hm : Continuous h.projection)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
include hm in
/-- **Nondegeneracy in the dual argument.** A compact-picture section of the contragredient
that pairs to zero with every compact-picture section is zero. -/
theorem compactPicture_eq_zero_of_pairing_right (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ' : CompactInductionPicture h K A.contragredient)
    (H0 : ∀ φ : CompactInductionPicture h K A, compactPictureDualPairing h K hK A φ φ' = 0) :
    φ' = 0 := by
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero h K A.contragredient φ' hne
  let ψ' := compactPictureAction h K A.contragredient k₀ φ'
  have hψ1 : eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient) ψ' 1 =
      eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient) φ' k₀ :=
    eval_compactPictureAction_one h K _ k₀ φ'
  have H1 : ∀ φ : CompactInductionPicture h K A, compactPictureDualPairing h K hK A φ ψ' = 0 := by
    intro φ
    have e := compactPictureDualPairing_compactPictureAction h K hK A k₀
      (compactPictureAction h K A k₀⁻¹ φ) φ'
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    rw [e]
    exact H0 _
  obtain ⟨a, ha⟩ : ∃ a : A, smoothDualPairing A.representation
      (eval (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A.contragredient) ψ' 1) a ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hk₀
    rw [← hψ1]
    exact Subtype.ext (LinearMap.ext hall)
  obtain ⟨Q₁, hQ₁, hψ'⟩ := exists_eval_mul_right h K A.contragredient ψ'
  obtain ⟨Q₂, hQ₂, hfix⟩ := exists_compactPicture_fixed h K hm A a
  let Q : Subgroup K := Q₁ ⊓ Q₂
  have hQ : IsOpen (Q : Set K) := hQ₁.inter hQ₂
  let φ := compactTestSection h K A Q a hQ (fun p hp => hfix p hp.2)
  have hpair := compactPictureDualPairing_eq_of_test_left h K hK A Q hQ φ ψ' a
    (compactTestSection_eval_of_mem hQ _) (compactTestSection_eval_eq_zero hQ _)
    (fun q k => hψ' ⟨q, q.2.1⟩ k)
  rw [H1 φ] at hpair
  exact mul_ne_zero (compactTestSupport_measure_ne_zero K hK Q hQ) ha hpair.symm

variable [T2Space G] (hP : IsClosed (P : Set G))

omit [SecondCountableTopology G] in
include hm hP in
/-- **Nondegeneracy in the first argument.** A compact-picture section that pairs to zero with
every compact-picture section of the contragredient is zero. -/
theorem compactPicture_eq_zero_of_pairing_left (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A)
    (H0 : ∀ φ' : CompactInductionPicture h K A.contragredient,
      compactPictureDualPairing h K hK A φ φ' = 0) :
    φ = 0 := by
  by_contra hne
  obtain ⟨k₀, hk₀⟩ := exists_eval_ne_zero h K A φ hne
  let ψ := compactPictureAction h K A k₀ φ
  have hψ1 : eval _ _ ψ 1 = eval _ _ φ k₀ := eval_compactPictureAction_one h K A k₀ φ
  have H1 : ∀ φ' : CompactInductionPicture h K A.contragredient,
      compactPictureDualPairing h K hK A ψ φ' = 0 := by
    intro φ'
    have e := compactPictureDualPairing_compactPictureAction h K hK A k₀ φ
      (compactPictureAction h K A.contragredient k₀⁻¹ φ')
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
    rw [e]
    exact H0 _
  obtain ⟨lam, hlam⟩ := exists_smoothDual_ne_zero
    (compactOpenCofinal_of_isClosed (h.isClosed_levi hP hm)) A.representation A.isSmooth
    (eval _ _ ψ 1) (hψ1 ▸ hk₀)
  obtain ⟨Q₁, hQ₁, hψ⟩ := exists_eval_mul_right h K A ψ
  obtain ⟨Q₂, hQ₂, hfix⟩ := exists_compactPicture_fixed h K hm A.contragredient lam
  let Q : Subgroup K := Q₁ ⊓ Q₂
  have hQ : IsOpen (Q : Set K) := hQ₁.inter hQ₂
  let φ' := compactTestSection h K A.contragredient Q lam hQ (fun p hp => hfix p hp.2)
  have hpair := compactPictureDualPairing_eq_of_test h K hK A Q hQ ψ φ' lam
    (fun q k => hψ ⟨q, q.2.1⟩ k) (compactTestSection_eval_of_mem hQ _)
    (compactTestSection_eval_eq_zero hQ _)
  rw [H1 φ'] at hpair
  exact mul_ne_zero (compactTestSupport_measure_ne_zero K hK Q hQ) hlam hpair.symm

end Nondegeneracy

section FixedDual

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (Q : OpenSubgroup G)

/-- The open subgroup `Q ∩ K` of `K`. -/
def compactFixedOpenSubgroup : OpenSubgroup K :=
  { compactFixedSubgroup K Q with isOpen' := Q.isOpen.preimage continuous_subtype_val }

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
include hK in
theorem isCompact_compactFixedOpenSubgroup :
    IsCompact (compactFixedOpenSubgroup K Q : Set K) := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  exact (compactFixedOpenSubgroup K Q).isClosed.isCompact

/-- The average over `Q ∩ K` on compact-picture sections. -/
def compactFixedAverage (A : SmoothRep.{0, uG, uV} ℂ M) :
    CompactInductionPicture h K A →ₗ[ℂ] CompactInductionPicture h K A :=
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  Compact.averageMap (compactPictureAction h K A)
    (smoothInduced_smooth (P.comap K.toSubgroup.subtype) (compactPictureInducingRepresentation h K A))
    (compactFixedOpenSubgroup K Q) (isCompact_compactFixedOpenSubgroup K hK Q)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The average lies in the fixed sections. -/
theorem compactFixedAverage_mem (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A) :
    compactFixedAverage h K hK Q A φ ∈ CompactFixedVectors h K A Q :=
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  Compact.averageMap_mem_fixedVectors (compactPictureAction h K A)
    (smoothInduced_smooth (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A))
    (compactFixedOpenSubgroup K Q) (isCompact_compactFixedOpenSubgroup K hK Q) φ

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- The average fixes the fixed sections. -/
theorem compactFixedAverage_of_mem (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A) (hφ : φ ∈ CompactFixedVectors h K A Q) :
    compactFixedAverage h K hK Q A φ = φ :=
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  Compact.averageMap_id (compactPictureAction h K A)
    (smoothInduced_smooth (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A))
    (compactFixedOpenSubgroup K Q) (isCompact_compactFixedOpenSubgroup K hK Q) φ hφ

omit [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A linear form `f` with `f(k · φ) = f(φ)` for all `k ∈ Q ∩ K` takes the same value at a
section and at its average. -/
theorem map_compactFixedAverage (A : SmoothRep.{0, uG, uV} ℂ M)
    (f : CompactInductionPicture h K A →ₗ[ℂ] ℂ)
    (hf : ∀ (k : K), (k : G) ∈ Q → ∀ φ, f (compactPictureAction h K A k φ) = f φ)
    (φ : CompactInductionPicture h K A) :
    f (compactFixedAverage h K hK Q A φ) = f φ :=
  let _ : IsTopologicalGroup K := inferInstanceAs (IsTopologicalGroup (K : Subgroup G))
  Jacquet.map_averageMap_of_forall_eq (compactPictureAction h K A)
    (smoothInduced_smooth (P.comap K.toSubgroup.subtype)
      (compactPictureInducingRepresentation h K A))
    (compactFixedOpenSubgroup K Q) (isCompact_compactFixedOpenSubgroup K hK Q) f φ (f φ)
    (fun k => hf k.val k.2 φ)

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Pairing with a fixed section of the contragredient does not see the average. -/
theorem compactPictureDualPairing_compactFixedAverage_left (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient)
    (hφ' : φ' ∈ CompactFixedVectors h K A.contragredient Q) :
    compactPictureDualPairing h K hK A (compactFixedAverage h K hK Q A φ) φ' =
      compactPictureDualPairing h K hK A φ φ' := by
  refine map_compactFixedAverage h K hK Q A ((compactPictureDualBilin h K hK A).flip φ')
    (fun k hk ψ => ?_) φ
  change compactPictureDualPairing h K hK A (compactPictureAction h K A k ψ) φ' =
    compactPictureDualPairing h K hK A ψ φ'
  have hk' : compactPictureAction h K A.contragredient k φ' = φ' := hφ' ⟨k, hk⟩
  conv_lhs => rw [← hk']
  exact compactPictureDualPairing_compactPictureAction h K hK A k ψ φ'

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- Pairing a fixed section with a section of the contragredient does not see the average of
the latter. -/
theorem compactPictureDualPairing_compactFixedAverage_right (A : SmoothRep.{0, uG, uV} ℂ M)
    (φ : CompactInductionPicture h K A) (φ' : CompactInductionPicture h K A.contragredient)
    (hφ : φ ∈ CompactFixedVectors h K A Q) :
    compactPictureDualPairing h K hK A φ (compactFixedAverage h K hK Q A.contragredient φ') =
      compactPictureDualPairing h K hK A φ φ' := by
  refine map_compactFixedAverage h K hK Q A.contragredient (compactPictureDualBilin h K hK A φ)
    (fun k hk ψ => ?_) φ'
  change compactPictureDualPairing h K hK A φ (compactPictureAction h K A.contragredient k ψ) =
    compactPictureDualPairing h K hK A φ ψ
  have hk' : compactPictureAction h K A k φ = φ := hφ ⟨k, hk⟩
  conv_lhs => rw [← hk']
  exact compactPictureDualPairing_compactPictureAction h K hK A k φ ψ

variable [T2Space G] (hP : IsClosed (P : Set G)) (hm : Continuous h.projection)

omit [SecondCountableTopology G] in
include hP hm in
/-- **Fixed dual sections represent linear forms on fixed sections.** If the sections fixed by
`Q ∩ K` form a finite-dimensional space `W`, then every linear form `f` on `W` is the pairing
with a section of the contragredient fixed by `Q ∩ K`. -/
theorem exists_compactFixed_dual (A : SmoothRep.{0, uG, uV} ℂ M)
    [FiniteDimensional ℂ (CompactFixedVectors h K A Q)]
    (f : Module.Dual ℂ (CompactFixedVectors h K A Q)) :
    ∃ b ∈ CompactFixedVectors h K A.contragredient Q, ∀ s : CompactFixedVectors h K A Q,
      compactPictureDualPairing h K hK A s.val b = f s := by
  let T : CompactFixedVectors h K A.contragredient Q →ₗ[ℂ]
      Module.Dual ℂ (CompactFixedVectors h K A Q) :=
    ((compactPictureDualBilin h K hK A).compl₁₂ (CompactFixedVectors h K A Q).subtype
      (CompactFixedVectors h K A.contragredient Q).subtype).flip
  have hco : (LinearMap.range T).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro s hs
    rw [Submodule.mem_bot]
    have hs' : ∀ b : CompactFixedVectors h K A.contragredient Q, compactPictureDualPairing h K hK A s.val b.val = 0 := fun b =>
      (Submodule.mem_dualCoannihilator _).mp hs (T b) (LinearMap.mem_range_self T b)
    apply Subtype.ext
    apply compactPicture_eq_zero_of_pairing_left h K hK hm hP A s.val
    intro φ'
    rw [← compactPictureDualPairing_compactFixedAverage_right h K hK Q A s.val φ' s.property]
    exact hs' ⟨_, compactFixedAverage_mem h K hK Q A.contragredient φ'⟩
  have hT : LinearMap.range T = ⊤ := by
    have hD : FiniteDimensional ℂ (Module.Dual ℂ (CompactFixedVectors h K A Q)) :=
      Module.dual_finite
    have : FiniteDimensional ℂ (LinearMap.range T) :=
      FiniteDimensional.finiteDimensional_submodule (LinearMap.range T)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range T), hco,
      Submodule.dualAnnihilator_bot]
  obtain ⟨b, hb⟩ : f ∈ LinearMap.range T := hT ▸ Submodule.mem_top
  exact ⟨b.val, b.property, fun s => LinearMap.congr_fun hb s⟩

omit [SecondCountableTopology G] in
include hP hm in
/-- **A dual family for the average.** If the sections fixed by `Q ∩ K` form a
finite-dimensional space, there are finitely many fixed sections `uⱼ`, linear forms `cⱼ` and
fixed sections `bⱼ` of the contragredient such that the average over `Q ∩ K` of every section
`s` is `∑ⱼ cⱼ(s) uⱼ` and `⟨s, bⱼ⟩ = cⱼ(s)` for every section `s`. -/
theorem exists_compactFixed_dualFamily (A : SmoothRep.{0, uG, uV} ℂ M)
    [FiniteDimensional ℂ (CompactFixedVectors h K A Q)] :
    ∃ (r : ℕ) (u : Fin r → CompactInductionPicture h K A)
      (c : Fin r → CompactInductionPicture h K A →ₗ[ℂ] ℂ)
      (b : Fin r → CompactInductionPicture h K A.contragredient),
      (∀ j, u j ∈ CompactFixedVectors h K A Q) ∧
      (∀ j, b j ∈ CompactFixedVectors h K A.contragredient Q) ∧
      (∀ s, compactFixedAverage h K hK Q A s = ∑ j, c j s • u j) ∧
      ∀ j s, compactPictureDualPairing h K hK A s (b j) = c j s := by
  let bW := Module.finBasis ℂ (CompactFixedVectors h K A Q)
  let avg : CompactInductionPicture h K A →ₗ[ℂ] CompactFixedVectors h K A Q :=
    LinearMap.codRestrict _ (compactFixedAverage h K hK Q A) (compactFixedAverage_mem h K hK Q A)
  have hdual : ∀ j, ∃ b ∈ CompactFixedVectors h K A.contragredient Q,
      ∀ s : CompactFixedVectors h K A Q,
        compactPictureDualPairing h K hK A s.val b = bW.coord j s :=
    fun j => exists_compactFixed_dual h K hK Q hP hm A (bW.coord j)
  choose b hbmem hb using hdual
  refine ⟨_, fun j => (bW j).val, fun j => bW.coord j ∘ₗ avg, b, fun j => (bW j).property, hbmem,
    fun s => ?_, fun j s => ?_⟩
  · calc compactFixedAverage h K hK Q A s
        = ((avg s : CompactFixedVectors h K A Q) : CompactInductionPicture h K A) := rfl
      _ = ((∑ j, bW.repr (avg s) j • bW j : CompactFixedVectors h K A Q) :
            CompactInductionPicture h K A) := by rw [bW.sum_repr]
      _ = _ := by
        rw [Submodule.coe_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Submodule.coe_smul]
        rfl
  · rw [← compactPictureDualPairing_compactFixedAverage_left h K hK Q A s (b j) (hbmem j)]
    exact hb j (avg s)

end FixedDual

end Langlands.Plancherel
