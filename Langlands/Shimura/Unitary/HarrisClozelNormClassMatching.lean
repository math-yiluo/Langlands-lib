import Langlands.Shimura.Unitary.HarrisClozelUnitaryNormRepresentatives
import Langlands.Shimura.Unitary.HarrisClozelUnitaryAmbientExpansion

/-! # Matching division fibres with unitary ambient classes

The geometric side of the twisted trace formula on the Harris division group is a sum over the
least indices of the twisted norm fibres (`divisionFibreRepresentatives`). The geometric side of
the trace formula on the unitary group `G₀` is a sum over the least indices of the ambient classes
of the coordinates of the representatives (`sum_twistedOrbitalTerm_eq_sum_leastIndices`). Both
kinds of index are labelled by the conjugacy class in `Aˣ` of a twisted norm, and the labels are
injective on the least indices. This module matches the two sums through these labels: they agree
when matched terms agree and unmatched terms vanish. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

section Generic

/-- **Matching two sums through injective labels.** Let `c` and `d` label the elements of
finite sets `s` and `t`, injectively on each set. If `F i = G j` whenever `c i = d j`, `F i = 0`
when the label of `i` is not the label of an element of `t`, and `G j = 0` when the label of `j`
is not the label of an element of `s`, then the sums of `F` over `s` and of `G` over `t` agree. -/
theorem sum_eq_sum_of_injOn_match {α β X M : Type*} [AddCommMonoid M] {s : Finset α}
    {t : Finset β} {c : α → X} {d : β → X} (hc : Set.InjOn c s) (hd : Set.InjOn d t)
    {F : α → M} {G : β → M} (hFG : ∀ i ∈ s, ∀ j ∈ t, c i = d j → F i = G j)
    (hF : ∀ i ∈ s, (∀ j ∈ t, c i ≠ d j) → F i = 0)
    (hG : ∀ j ∈ t, (∀ i ∈ s, c i ≠ d j) → G j = 0) :
    ∑ i ∈ s, F i = ∑ j ∈ t, G j := by
  have hex (i : α) (hi : i ∈ s) (hFi : F i ≠ 0) : ∃ j ∈ t, c i = d j := by
    by_contra h
    push Not at h
    exact hFi (hF i hi h)
  refine Finset.sum_bij_ne_zero (fun i hi hFi => (hex i hi hFi).choose)
    (fun i hi hFi => (hex i hi hFi).choose_spec.1) ?_ ?_ ?_
  · intro i₁ hi₁ hF₁ i₂ hi₂ hF₂ h
    apply hc hi₁ hi₂
    rw [(hex i₁ hi₁ hF₁).choose_spec.2, (hex i₂ hi₂ hF₂).choose_spec.2, h]
  · intro j hj hGj
    have h : ∃ i ∈ s, c i = d j := by
      by_contra h
      push Not at h
      exact hGj (hG j hj h)
    obtain ⟨i, hi, hij⟩ := h
    have hFi : F i ≠ 0 := by
      rw [hFG i hi j hj hij]
      exact hGj
    refine ⟨i, hi, hFi, hd (hex i hi hFi).choose_spec.1 hj ?_⟩
    rw [← (hex i hi hFi).choose_spec.2, hij]
  · intro i hi hFi
    exact hFG i hi _ (hex i hi hFi).choose_spec.1 (hex i hi hFi).choose_spec.2

end Generic

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

section Division

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

omit [Algebra.IsCentral F A] in
/-- **Distinct division fibres have non-conjugate twisted norms.** If each point `r k` lies in
the twisted norm fibre of `δ k`, then the conjugacy class in `Aˣ` of the twisted norm of `δ k`
is injective on the least fibre indices `divisionFibreRepresentatives D δ r`. -/
theorem injOn_conjClasses_divisionFibreRepresentatives {m : ℕ} (δ : Fin m → Aˣ)
    (r : Fin m → Γ)
    (hδ : ∀ k, (s).twistedNorm (coord (r k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) :
    Set.InjOn (fun k => ConjClasses.mk (D.involution.twistedNorm (δ k)))
      (divisionFibreRepresentatives D δ r : Set (Fin m)) := by
  intro k hk k' hk' h
  have hk := (Finset.mem_filter.mp hk).2
  have hk' := (Finset.mem_filter.mp hk').2
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hθ : θN (divisionRationalNormOne F A c) ∈ Γ :=
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D _).mpr
      (divisionRationalNormOne_mem (F := F) c)
  have hΓ : twistedConj θN (divisionRationalNormOne F A c) (r k' : Nd) ∈ Γ := by
    rw [twistedConj_apply]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.inv_mem _ (divisionRationalNormOne_mem (F := F) c)) (r k').prop) hθ
  obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp hΓ
  have hmem : k' ∈ divisionFibreIndices D (δ k) r := by
    rw [mem_divisionFibreIndices]
    refine ⟨q, ?_, ?_⟩
    · rw [hq, twistedNorm_coord_twistedConj_divisionRationalNormOne, hδ k',
        twistedNorm_baseChange, twistedNorm_baseChange, ← hc, ← _root_.map_inv,
        ← _root_.map_mul, ← _root_.map_mul]
      congr 1
      group
    · rw [hq]
      exact ⟨_, divisionRationalNormOne_mem (F := F) c, rfl⟩
  have hfib := divisionFibreIndices_eq_of_mem D (δ k) (δ k') r k' (hδ k') hmem
  have hk'k : k ∈ divisionFibreIndices D (δ k') r := by
    rw [hfib]
    exact hk.1
  exact le_antisymm (hk.2 k' hmem) (hk'.2 k hk'k)

end Division

section Unitary

variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]

local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "N₀" => normOneSubgroup ℚ G₀
local notation "Γ₀" => rationalNormOneSubgroup ℚ G₀

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

open Classical in
/-- **The least indices of the ambient classes.** For a family `r` of contributing twisted
classes of the unitary group and units `δ k` of `A`, the indices `k` that belong to the set
`ambientRepresentativeIndices D r (δ k)` of indices whose coordinates lie in the ambient class of
the twisted norm of `δ k`, and are its least element. These are the indices of the sum in
`sum_twistedOrbitalTerm_eq_sum_leastIndices`. -/
def unitaryAmbientRepresentatives (δ : Fin r.count → Aˣ) : Finset (Fin r.count) :=
  Finset.univ.filter fun k => k ∈ ambientRepresentativeIndices D r (δ k) ∧
    ∀ j ∈ ambientRepresentativeIndices D r (δ k), k ≤ j

omit [FiniteDimensional F A] [Algebra.IsCentral F A] in
open Classical in
/-- The least indices of the ambient classes, written out as the index set of
`sum_twistedOrbitalTerm_eq_sum_leastIndices`. -/
theorem unitaryAmbientRepresentatives_eq (δ : Fin r.count → Aˣ) :
    unitaryAmbientRepresentatives D r δ =
      Finset.univ.filter (fun k => k ∈ ambientRepresentativeIndices D r (δ k) ∧
        ∀ j ∈ ambientRepresentativeIndices D r (δ k), k ≤ j) :=
  rfl

/-- **Distinct ambient classes have non-conjugate twisted norms.** If the coordinates of each
representative `k` are the twisted norm of `δ k`, then the conjugacy class in `Aˣ` of the twisted
norm of `δ k` is injective on `unitaryAmbientRepresentatives D r δ`. -/
theorem injOn_conjClasses_unitaryAmbientRepresentatives (δ : Fin r.count → Aˣ)
    (hδ : ∀ k, contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δ k)) :
    Set.InjOn (fun k => ConjClasses.mk (D.involution.twistedNorm (δ k)))
      (unitaryAmbientRepresentatives D r δ : Set (Fin r.count)) := by
  classical
  obtain ⟨-, hconst⟩ := ambientRepresentativeIndices_partition D r δ hδ
  intro k hk k' hk' h
  have hk := (Finset.mem_filter.mp hk).2
  have hk' := (Finset.mem_filter.mp hk').2
  obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  have hj : k' ∈ ambientRepresentativeIndices D r (δ k) := by
    rw [mem_ambientRepresentativeIndices_iff]
    refine ⟨contributingUnitaryRepresentative_mem_unitary D r k', c⁻¹, ?_⟩
    rw [inv_inv, hc, hδ k']
  have hfib := hconst k' k hj
  have hkk' : k ∈ ambientRepresentativeIndices D r (δ k') := by
    rw [hfib]
    exact hk.1
  exact le_antisymm (hk.2 k' hj) (hk'.2 k hkk')

end Unitary

section Matching

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

variable {f : normOneSubgroup ℚ D.rationalUnitaryGroupScheme → ℂ}
  (r : ContributingTwistedClasses (rationalNormOneSubgroup ℚ D.rationalUnitaryGroupScheme)
    (MonoidHom.id (normOneSubgroup ℚ D.rationalUnitaryGroupScheme)) f)

/-- **Matching the division fibres with the unitary ambient classes.** Let `rd k` be rational
norm-one points of the division group lying in the twisted norm fibres of units `δd k`, and let
the coordinates of the unitary representatives `k'` be the twisted norms of units `δu k'`.
Suppose that for each `k` the twisted norm of `δd k` either equals the twisted norm of `δu k'`
for a least ambient index `k'`, or has no conjugate in `Aˣ` of this kind. Let `Fd` and `Fu` be
families with values in a commutative monoid such that

* `Fd k = Fu k'` for least indices `k` and `k'` whose twisted norms are equal,
* `Fd k = 0` for a least fibre index `k` whose twisted norm is conjugate to none of the twisted
  norms of the least ambient indices,
* `Fu k' = 0` for a least ambient index `k'` whose twisted norm is conjugate to none of the twisted
  norms of the least fibre indices.

Then the sum of `Fd` over the least fibre indices is the sum of `Fu` over the least ambient
indices. -/
theorem sum_divisionFibreRepresentatives_eq_sum_unitaryAmbientRepresentatives {m : ℕ}
    (δd : Fin m → Aˣ) (rd : Fin m → Γ)
    (hδd : ∀ k, (s).twistedNorm (coord (rd k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δd k)))
    (δu : Fin r.count → Aˣ)
    (hδu : ∀ k, contributingUnitaryRepresentative D r k = D.involution.twistedNorm (δu k))
    (hT : ∀ k, D.involution.twistedNorm (δd k) ∈
        (fun k' => D.involution.twistedNorm (δu k')) ''
          (unitaryAmbientRepresentatives D r δu : Set (Fin r.count)) ∨
      ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δd k) * y ∉
        (fun k' => D.involution.twistedNorm (δu k')) ''
          (unitaryAmbientRepresentatives D r δu : Set (Fin r.count)))
    {M : Type*} [AddCommMonoid M] (Fd : Fin m → M) (Fu : Fin r.count → M)
    (hFG : ∀ k ∈ divisionFibreRepresentatives D δd rd,
      ∀ k' ∈ unitaryAmbientRepresentatives D r δu,
        D.involution.twistedNorm (δd k) = D.involution.twistedNorm (δu k') → Fd k = Fu k')
    (hFd : ∀ k ∈ divisionFibreRepresentatives D δd rd,
      (∀ k' ∈ unitaryAmbientRepresentatives D r δu,
        ¬IsConj (D.involution.twistedNorm (δd k)) (D.involution.twistedNorm (δu k'))) →
      Fd k = 0)
    (hFu : ∀ k' ∈ unitaryAmbientRepresentatives D r δu,
      (∀ k ∈ divisionFibreRepresentatives D δd rd,
        ¬IsConj (D.involution.twistedNorm (δd k)) (D.involution.twistedNorm (δu k'))) →
      Fu k' = 0) :
    ∑ k ∈ divisionFibreRepresentatives D δd rd, Fd k =
      ∑ k' ∈ unitaryAmbientRepresentatives D r δu, Fu k' := by
  have hinj := injOn_conjClasses_unitaryAmbientRepresentatives D r δu hδu
  refine sum_eq_sum_of_injOn_match
    (injOn_conjClasses_divisionFibreRepresentatives D δd rd hδd) hinj ?_ ?_ ?_
  · intro k hk k' hk' h
    refine hFG k hk k' hk' ?_
    obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    rcases hT k with ⟨k'', hk'', he⟩ | hno
    · have he' : D.involution.twistedNorm (δu k'') = D.involution.twistedNorm (δd k) := he
      have hkk : k'' = k' := hinj hk'' (Finset.mem_coe.mpr hk') (by
        change ConjClasses.mk _ = ConjClasses.mk _
        rw [he']
        exact h)
      subst hkk
      exact he'.symm
    · exfalso
      refine hno c⁻¹ ⟨k', Finset.mem_coe.mpr hk', ?_⟩
      change D.involution.twistedNorm (δu k') = _
      rw [inv_inv, hc]
  · intro k hk h
    exact hFd k hk fun k' hk' hc => h k' hk' (ConjClasses.mk_eq_mk_iff_isConj.mpr hc)
  · intro k' hk' h
    exact hFu k' hk' fun k hk hc => h k hk (ConjClasses.mk_eq_mk_iff_isConj.mpr hc)

end Matching

end Langlands.Shimura.HarrisClozel
