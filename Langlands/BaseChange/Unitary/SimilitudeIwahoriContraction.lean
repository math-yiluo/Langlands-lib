import Langlands.BaseChange.Unitary.SimilitudeIwahoriFactorization
import Langlands.BaseChange.Unitary.SimilitudeElementaryTrace
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.GaloisCohomology.Local.Arithmetic.Uniqueness
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-!
# Iwahori contraction for unramified unitary similitude groups

The standard Iwahori subgroup of a similitude model is a compact open subgroup. For a
positive elementary parameter `t = π^τ` of shape `P` whose scalar `π` has valuation less than
one in every coefficient field, the standard Iwahori subgroup, the radical, the standard Levi
and the opposite radical of `P` satisfy the Iwahori factorization and contraction conditions
of `Jacquet.IsIwahoriContraction` with contracting element `t`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands

/-- If a subgroup `K` contains the conjugate `m I m⁻¹` of a subgroup `I`, then translation by
`m⁻¹` carries the nonzero `K`-fixed vectors to nonzero `I`-fixed vectors. -/
theorem fixedVectors_ne_bot_of_map_conj_le {M W : Type*} [Group M] [AddCommGroup W]
    [Module ℂ W] (σ : Representation ℂ M W) {I K : Subgroup M} (m : M)
    (hm : I.map (MulAut.conj m).toMonoidHom ≤ K) (hne : fixedVectors σ K ≠ ⊥) :
    fixedVectors σ I ≠ ⊥ := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
  rw [Submodule.ne_bot_iff]
  refine ⟨σ m⁻¹ x, (Representation.mem_invariants _ _).mpr fun k => ?_, fun h0 => hx0 ?_⟩
  · have hk : m * k.val * m⁻¹ ∈ K := hm (Subgroup.mem_map_of_mem _ k.property)
    have hfix : σ (m * k.val * m⁻¹) x = x := (Representation.mem_invariants _ _).mp hx ⟨_, hk⟩
    change σ k.val (σ m⁻¹ x) = σ m⁻¹ x
    have e : k.val * m⁻¹ = m⁻¹ * (m * k.val * m⁻¹) := by group
    rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hfix]
  · have h1 := congrArg (σ m) h0
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply,
      map_zero] at h1

end Langlands

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open GeneralLinear (BlockShape)
open Filter _root_.Topology

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Each matrix entry is a continuous function on the similitude group. -/
theorem continuous_matrixEntry (w : C.unitary.W) (i j : Fin n) :
    Continuous fun g : C.G => (C.matrixUnit g).val w i j :=
  ((continuous_apply w).comp (Units.continuous_val.comp C.continuous_matrixUnit)).matrix_elem i j

/-- The open unit ball of a nonarchimedean local field is open. -/
theorem isOpen_valuation_lt_one (E : Type*) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] : IsOpen {x : E | ValuativeRel.valuation E x < 1} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  rw [IsValuativeTopology.mem_nhds_iff']
  refine ⟨1, fun z hz => ?_⟩
  simp only [Set.mem_ofPred_eq, Units.val_one] at hz hx ⊢
  rw [← sub_add_cancel z x]
  exact (ValuativeRel.valuation E).map_add_lt hz hx

/-- The opposite radical is closed. -/
theorem isClosed_standardOppositeRadical (P : StandardLeviShape C.unitary) :
    IsClosed (C.standardOppositeRadical P : Set C.G) :=
  (isClosed_set_pi fun w _ =>
    (P.blocks w).isClosed_oppositeUnipotentSubgroup (C.unitary.B w)).preimage
    (ContinuousMulEquiv.piUnits.continuous.comp C.continuous_matrixUnit)

/-- The scalar `π` in the coefficient factor `w`, as a unit. -/
def scalarFactorUnit (π : Sˣ) (w : C.unitary.W) : (C.unitary.B w)ˣ :=
  Units.map ((Pi.evalRingHom C.unitary.B w).comp C.scalar).toMonoidHom π

@[simp] theorem scalarFactorUnit_val (π : Sˣ) (w : C.unitary.W) :
    (C.scalarFactorUnit π w : C.unitary.B w) = C.scalar (π : S) w := rfl

/-- The matrix of an element of the similitude group in the coefficient factor `w`. -/
private def component (w : C.unitary.W) : C.G →* Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w) :=
  (Pi.evalMonoidHom (fun w => Matrix.GeneralLinearGroup (Fin n) (C.unitary.B w)) w).comp
    (MulEquiv.piUnits.toMonoidHom.comp C.matrixUnit)

private theorem component_apply (w : C.unitary.W) (g : C.G) (i j : Fin n) :
    (C.component w g).val i j = (C.matrixUnit g).val w i j := rfl

theorem sub_one_apply (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    ((C.matrixUnit g : C.unitary.R) - 1) w i j =
      (C.matrixUnit g).val w i j - (1 : Matrix (Fin n) (Fin n) (C.unitary.B w)) i j := rfl

/-- Below the diagonal, the entries of an element of the radical vanish. -/
theorem isLowerIwahori_of_mem_standardRadical (P : StandardLeviShape C.unitary) {y : C.G}
    (hy : y ∈ C.standardRadical P) : C.IsLowerIwahori y := by
  intro w i j hij
  have hb := (P.blocks w).coordinateBlock_mono hij.le
  have h0 := (C.mem_radicalFiltration P).mp ((C.mem_standardRadical_iff P y).mp hy) w i j
    (by omega)
  rw [C.sub_one_apply, Matrix.one_apply_ne (ne_of_gt hij), sub_zero] at h0
  rw [h0, map_zero]
  exact zero_lt_one

namespace PositiveElementaryParameter

variable {C} {π : Sˣ} (p : C.PositiveElementaryParameter π)

/-- The diagonal entries `π ^ τ_w(i)` of the parameter in the coefficient factor `w`. -/
def entry (w : C.unitary.W) (i : Fin n) : (C.unitary.B w)ˣ := C.scalarFactorUnit π w ^ p.weight w i

/-- In each coefficient factor the parameter is the diagonal matrix of its entries. -/
private theorem component_t (w : C.unitary.W) :
    C.component w p.t.val = GeneralLinear.Iwasawa.diagonalUnits (p.entry w) := by
  apply Units.ext
  ext i j
  rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
  split_ifs with hij
  · subst hij
    change C.linearMatrix p.t.val i i w = _
    rw [p.diagonal, entry, scalarFactorUnit, ← map_zpow]
    rfl
  · exact congrFun ((C.mem_T_iff p.t.val).mp p.t.property hij) w

theorem entry_zpow_apply (w : C.unitary.W) (z : ℤ) (i : Fin n) :
    (p.entry w ^ z) i = C.scalarFactorUnit π w ^ (p.weight w i * z) :=
  (zpow_mul _ _ _).symm

private theorem component_conj (z : ℤ) (g : C.G) (w : C.unitary.W) :
    C.component w (p.t.val ^ z * g * (p.t.val ^ z)⁻¹) =
      GeneralLinear.Iwasawa.diagonalUnits (p.entry w ^ z) * C.component w g *
        (GeneralLinear.Iwasawa.diagonalUnits (p.entry w ^ z))⁻¹ := by
  rw [map_mul, map_mul, map_inv, map_zpow, p.component_t, map_zpow]

/-- Entries of a conjugate by a power of the parameter. -/
theorem conj_apply (z : ℤ) (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    (C.matrixUnit (p.t.val ^ z * g * (p.t.val ^ z)⁻¹)).val w i j =
      ((p.entry w ^ z) i : C.unitary.B w) * (C.matrixUnit g).val w i j *
        (((p.entry w ^ z) j)⁻¹ : (C.unitary.B w)ˣ) := by
  rw [← C.component_apply, p.component_conj, Jacquet.diagonalUnits_conj_apply]
  rfl

/-- The deviation from the identity of a conjugate by a power of the parameter. -/
theorem conj_sub_one_apply (z : ℤ) (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    ((C.matrixUnit (p.t.val ^ z * g * (p.t.val ^ z)⁻¹) : C.unitary.R) - 1) w i j =
      (((p.entry w ^ z) i : C.unitary.B w) * (((p.entry w ^ z) j)⁻¹ : (C.unitary.B w)ˣ)) *
        (((C.matrixUnit g : C.unitary.R) - 1) w i j) := by
  rw [C.sub_one_apply, C.sub_one_apply, ← C.component_apply, ← C.component_apply,
    p.component_conj]
  exact Jacquet.diagonalUnits_conj_sub_one _ _ _ _

theorem conj_inv (z : ℤ) (g : C.G) :
    (p.t.val ^ z * g * (p.t.val ^ z)⁻¹)⁻¹ = p.t.val ^ z * g⁻¹ * (p.t.val ^ z)⁻¹ := by
  group

/-- Valuations of the entries of a conjugate by a power of the parameter. -/
theorem valuation_conj (z : ℤ) (g : C.G) (w : C.unitary.W) (i j : Fin n) :
    ValuativeRel.valuation (C.unitary.B w)
        ((C.matrixUnit (p.t.val ^ z * g * (p.t.val ^ z)⁻¹)).val w i j) =
      ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) ^
          (z * (p.weight w i - p.weight w j)) *
        ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g).val w i j) := by
  have h0 : ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) ≠ 0 :=
    (Valuation.ne_zero_iff _).2 (C.scalarFactorUnit π w).ne_zero
  rw [p.conj_apply, map_mul, map_mul, p.entry_zpow_apply, p.entry_zpow_apply, ← zpow_neg,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀, scalarFactorUnit_val,
    mul_right_comm, ← zpow_add₀ h0]
  congr 2
  ring

/-- Conjugation by `t ^ z` does not increase the valuation of an entry whose exponent
`z (τ_w(i) - τ_w(j))` is nonnegative. -/
theorem valuation_conj_le {z : ℤ} {g : C.G} {w : C.unitary.W} {i j : Fin n}
    (hπ : ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
    (h : (C.matrixUnit g).val w i j ≠ 0 → 0 ≤ z * (p.weight w i - p.weight w j)) :
    ValuativeRel.valuation (C.unitary.B w)
        ((C.matrixUnit (p.t.val ^ z * g * (p.t.val ^ z)⁻¹)).val w i j) ≤
      ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g).val w i j) := by
  rw [p.valuation_conj]
  by_cases hg : (C.matrixUnit g).val w i j = 0
  · rw [hg, map_zero, mul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (h hg)
    rw [hm, zpow_natCast]
    exact mul_le_of_le_one_left' (pow_le_one' hπ.le m)

/-- A nonzero off-identity entry of an element of the radical sits where the weight drops
strictly. -/
theorem weight_lt_of_mem_standardRadical {u : C.G} (hu : u ∈ C.standardRadical p.shape)
    {w : C.unitary.W} {i j : Fin n} (h : ((C.matrixUnit u : C.unitary.R) - 1) w i j ≠ 0) :
    p.weight w j < p.weight w i := by
  have hb : ((p.shape.blocks w).coordinateBlock i : ℕ) < (p.shape.blocks w).coordinateBlock j := by
    by_contra hb
    exact h ((C.mem_radicalFiltration p.shape).mp
      ((C.mem_standardRadical_iff p.shape u).mp hu) w i j (by omega))
  have hij : i < j := by
    by_contra hij
    exact absurd ((p.shape.blocks w).coordinateBlock_mono (not_lt.mp hij)) (not_le.mpr hb)
  refine lt_of_le_of_ne (p.positive w hij.le) fun he => ?_
  have hc := (p.weight_eq_iff w j i).mp he
  rw [hc] at hb
  exact lt_irrefl _ hb

/-- A nonzero off-identity entry of an element of the opposite radical sits where the weight
rises strictly. -/
theorem weight_lt_of_mem_standardOppositeRadical {l : C.G}
    (hl : l ∈ C.standardOppositeRadical p.shape) {w : C.unitary.W} {i j : Fin n}
    (h : ((C.matrixUnit l : C.unitary.R) - 1) w i j ≠ 0) : p.weight w i < p.weight w j := by
  have hb : ((p.shape.blocks w).coordinateBlock j : ℕ) < (p.shape.blocks w).coordinateBlock i := by
    by_contra hb
    exact h ((C.mem_oppositeRadicalFiltration p.shape).mp
      ((C.mem_standardOppositeRadical_iff p.shape l).mp hl) w i j (by omega))
  have hij : j < i := by
    by_contra hij
    exact absurd ((p.shape.blocks w).coordinateBlock_mono (not_lt.mp hij)) (not_le.mpr hb)
  refine lt_of_le_of_ne (p.positive w hij.le) fun he => ?_
  have hc := (p.weight_eq_iff w i j).mp he
  rw [hc] at hb
  exact lt_irrefl _ hb

theorem weight_le_of_mem_standardRadical {u : C.G} (hu : u ∈ C.standardRadical p.shape)
    {w : C.unitary.W} {i j : Fin n} (h : (C.matrixUnit u).val w i j ≠ 0) :
    p.weight w j ≤ p.weight w i := by
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · refine (p.weight_lt_of_mem_standardRadical hu ?_).le
    rwa [C.sub_one_apply, Matrix.one_apply_ne hij, sub_zero]

theorem weight_le_of_mem_standardOppositeRadical {l : C.G}
    (hl : l ∈ C.standardOppositeRadical p.shape) {w : C.unitary.W} {i j : Fin n}
    (h : (C.matrixUnit l).val w i j ≠ 0) : p.weight w i ≤ p.weight w j := by
  rcases eq_or_ne i j with rfl | hij
  · exact le_rfl
  · refine (p.weight_lt_of_mem_standardOppositeRadical hl ?_).le
    rwa [C.sub_one_apply, Matrix.one_apply_ne hij, sub_zero]

/-- Conjugation by a power of the parameter preserves the radical. -/
theorem conj_mem_standardRadical (z : ℤ) {u : C.G} (hu : u ∈ C.standardRadical p.shape) :
    p.t.val ^ z * u * (p.t.val ^ z)⁻¹ ∈ C.standardRadical p.shape := by
  refine (C.mem_standardRadical_iff p.shape _).mpr
    ((C.mem_radicalFiltration p.shape).mpr fun w i j h => ?_)
  rw [p.conj_sub_one_apply, (C.mem_radicalFiltration p.shape).mp
    ((C.mem_standardRadical_iff p.shape u).mp hu) w i j h, mul_zero]

/-- Conjugation by a power of the parameter preserves the opposite radical. -/
theorem conj_mem_standardOppositeRadical (z : ℤ) {l : C.G}
    (hl : l ∈ C.standardOppositeRadical p.shape) :
    p.t.val ^ z * l * (p.t.val ^ z)⁻¹ ∈ C.standardOppositeRadical p.shape := by
  refine (C.mem_standardOppositeRadical_iff p.shape _).mpr
    ((C.mem_oppositeRadicalFiltration p.shape).mpr fun w i j h => ?_)
  rw [p.conj_sub_one_apply, (C.mem_oppositeRadicalFiltration p.shape).mp
    ((C.mem_standardOppositeRadical_iff p.shape l).mp hl) w i j h, mul_zero]

/-- Large powers of the parameter conjugate each entry of an element of the radical into the
integers. -/
theorem eventually_valuation_conj_le_one
    (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1) {y : C.G}
    (hy : y ∈ C.standardRadical p.shape)
    (w : C.unitary.W) (i j : Fin n) :
    ∀ᶠ r : ℕ in atTop, ValuativeRel.valuation (C.unitary.B w)
      ((C.matrixUnit (p.t.val ^ (r : ℤ) * y * (p.t.val ^ (r : ℤ))⁻¹)).val w i j) ≤ 1 := by
  by_cases h0 : ((C.matrixUnit y : C.unitary.R) - 1) w i j = 0
  · refine Eventually.of_forall fun r => ?_
    have h1 := p.conj_sub_one_apply (r : ℤ) y w i j
    rw [h0, mul_zero, C.sub_one_apply, sub_eq_zero] at h1
    rw [h1]
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hij, map_zero]
      exact zero_le
  · have hlt := p.weight_lt_of_mem_standardRadical hy h0
    obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement (C.unitary.B w)
    have hρ := (Conductor.SphericalCyclicity.val_lt_one_iff_le_uniformizer hϖ _).1 (hπ w)
    have hq0 : 0 < ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) :=
      (Valuation.pos_iff _).2 (C.scalarFactorUnit π w).ne_zero
    filter_upwards [Jacquet.eventually_pow_mul_le hϖ hρ ((C.matrixUnit y).val w i j) 0] with r hr
    rw [p.valuation_conj]
    refine le_trans (mul_le_mul_left ?_ _) (hr.trans (pow_zero _).le)
    rw [← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hq0 (hπ w).le
      (le_mul_of_one_le_right (Int.natCast_nonneg r) (by omega))

end PositiveElementaryParameter

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- The standard Iwahori subgroup is open. -/
theorem isOpen_iwahori : IsOpen (C.iwahori : Set C.G) := by
  have he : (C.iwahori : Set C.G) = (C.K.openSubgroup : Set C.G) ∩
      ⋂ w, ⋂ i, ⋂ j, {g : C.G | j < i →
        ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g).val w i j) < 1} := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe]
    exact C.mem_iwahori_iff g
  rw [he]
  refine C.K.openSubgroup.isOpen.inter (isOpen_iInter_of_finite fun w =>
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_)
  by_cases hji : j < i
  · simp only [hji, true_implies]
    exact (isOpen_valuation_lt_one _).preimage (C.continuous_matrixEntry w i j)
  · simp only [hji, false_implies, Set.ofPred_true, isOpen_univ]

/-- The standard Iwahori subgroup as an open subgroup. -/
def iwahoriOpen : OpenSubgroup C.G := ⟨C.iwahori, C.isOpen_iwahori⟩

@[simp] theorem iwahoriOpen_toSubgroup : C.iwahoriOpen.toSubgroup = C.iwahori := rfl

/-- The standard Iwahori subgroup is compact. -/
theorem isCompact_iwahori : IsCompact (C.iwahori : Set C.G) :=
  C.K.isCompact.of_isClosed_subset C.iwahoriOpen.isClosed fun _ h => C.iwahori_le_K h

/-- The standard Iwahori subgroup as a compact open level. -/
def iwahoriLevel : Shimura.CompactOpenLevel C.G := ⟨C.iwahoriOpen, C.isCompact_iwahori⟩

/-- An element of the standard Iwahori subgroup bounds, entrywise in valuation, every element
whose matrix and inverse matrix entries have at most the same valuations; such an element
lies in the standard Iwahori subgroup. -/
theorem mem_iwahori_of_valuation_le {g h : C.G} (hg : g ∈ C.iwahori)
    (h₁ : ∀ w i j, ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit h).val w i j) ≤
      ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g).val w i j))
    (h₂ : ∀ w i j, ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit h⁻¹).val w i j) ≤
      ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit g⁻¹).val w i j)) :
    h ∈ C.iwahori := by
  obtain ⟨hgK, hgI⟩ := (C.mem_iwahori_iff g).mp hg
  obtain ⟨hg₁, hg₂⟩ := (C.mem_K_iff_integral g).mp hgK
  refine (C.mem_iwahori_iff h).mpr ⟨(C.mem_K_iff_integral h).mpr
    ⟨fun w i j => ?_, fun w i j => ?_⟩, fun w i j hij => (h₁ w i j).trans_lt (hgI w i j hij)⟩
  · exact (Valuation.mem_integer_iff _ _).2
      ((h₁ w i j).trans ((Valuation.mem_integer_iff _ _).1 (hg₁ w i j)))
  · have h₂' := h₂ w i j
    rw [map_inv, map_inv] at h₂'
    exact (Valuation.mem_integer_iff _ _).2
      (h₂'.trans ((Valuation.mem_integer_iff _ _).1 (hg₂ w i j)))

namespace PositiveElementaryParameter

variable {C} {π : Sˣ} (p : C.PositiveElementaryParameter π)

variable (hπ : ∀ w, ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) < 1)
include hπ

/-- Nonnegative powers of the parameter conjugate `I ∩ N` into itself. -/
theorem conj_mem_iwahori_inf_standardRadical {z : ℤ} (hz : 0 ≤ z) {u : C.G}
    (hu : u ∈ C.iwahori ⊓ C.standardRadical p.shape) :
    p.t.val ^ z * u * (p.t.val ^ z)⁻¹ ∈ C.iwahori ⊓ C.standardRadical p.shape := by
  obtain ⟨hu₁, hu₂⟩ := Subgroup.mem_inf.mp hu
  refine Subgroup.mem_inf.mpr ⟨C.mem_iwahori_of_valuation_le hu₁ (fun w i j =>
    p.valuation_conj_le (hπ w) fun h => ?_) (fun w i j => ?_), p.conj_mem_standardRadical z hu₂⟩
  · exact mul_nonneg hz (sub_nonneg.2 (p.weight_le_of_mem_standardRadical hu₂ h))
  · rw [p.conj_inv]
    exact p.valuation_conj_le (hπ w) fun h =>
      mul_nonneg hz (sub_nonneg.2 (p.weight_le_of_mem_standardRadical (inv_mem hu₂) h))

/-- Nonpositive powers of the parameter conjugate `I ∩ N̄` into itself. -/
theorem conj_mem_iwahori_inf_standardOppositeRadical {z : ℤ} (hz : z ≤ 0) {l : C.G}
    (hl : l ∈ C.iwahori ⊓ C.standardOppositeRadical p.shape) :
    p.t.val ^ z * l * (p.t.val ^ z)⁻¹ ∈ C.iwahori ⊓ C.standardOppositeRadical p.shape := by
  obtain ⟨hl₁, hl₂⟩ := Subgroup.mem_inf.mp hl
  refine Subgroup.mem_inf.mpr ⟨C.mem_iwahori_of_valuation_le hl₁ (fun w i j =>
    p.valuation_conj_le (hπ w) fun h => ?_) (fun w i j => ?_),
    p.conj_mem_standardOppositeRadical z hl₂⟩
  · exact mul_nonneg_of_nonpos_of_nonpos hz
      (sub_nonpos.2 (p.weight_le_of_mem_standardOppositeRadical hl₂ h))
  · rw [p.conj_inv]
    exact p.valuation_conj_le (hπ w) fun h => mul_nonneg_of_nonpos_of_nonpos hz
      (sub_nonpos.2 (p.weight_le_of_mem_standardOppositeRadical (inv_mem hl₂) h))

/-- A positive elementary parameter whose scalar has valuation less than one in every
coefficient factor is an Iwahori contraction for the standard Iwahori subgroup, the radical,
the standard Levi and the opposite radical of its shape. -/
theorem isIwahoriContraction :
    Jacquet.IsIwahoriContraction C.iwahoriOpen (C.standardRadical p.shape)
      (C.standardLevi p.shape) (C.standardOppositeRadical p.shape) p.t.val where
  mem_levi := p.centralLevi.val.property
  factor := fun _ hk => C.iwahori_factor p.shape hk
  upper := fun u hu => by
    have h := p.conj_mem_iwahori_inf_standardRadical hπ zero_le_one hu
    rwa [zpow_one] at h
  levi := fun m hm => by
    have hc := congrArg Subtype.val
      (Subgroup.mem_center_iff.mp p.centralLevi.property ⟨m, (Subgroup.mem_inf.mp hm).2⟩)
    change m * p.t.val = p.t.val * m at hc
    rwa [mul_assoc, hc, inv_mul_cancel_left]
  lower := fun l hl => by
    have h := p.conj_mem_iwahori_inf_standardOppositeRadical hπ (by norm_num : (-1 : ℤ) ≤ 0) hl
    rwa [zpow_neg_one, inv_inv] at h
  exhaust := fun x hx => by
    have hev : ∀ᶠ r : ℕ in atTop, ∀ w i j,
        ValuativeRel.valuation (C.unitary.B w)
          ((C.matrixUnit (p.t.val ^ (r : ℤ) * x * (p.t.val ^ (r : ℤ))⁻¹)).val w i j) ≤ 1 ∧
        ValuativeRel.valuation (C.unitary.B w)
          ((C.matrixUnit (p.t.val ^ (r : ℤ) * x⁻¹ * (p.t.val ^ (r : ℤ))⁻¹)).val w i j) ≤ 1 := by
      refine eventually_all.2 fun w => eventually_all.2 fun i => eventually_all.2 fun j => ?_
      exact (p.eventually_valuation_conj_le_one hπ hx w i j).and
        (p.eventually_valuation_conj_le_one hπ (inv_mem hx) w i j)
    obtain ⟨r, hr⟩ := hev.exists
    refine ⟨r, ?_⟩
    show p.t.val ^ r * x * (p.t.val ^ r)⁻¹ ∈ C.iwahori
    rw [← zpow_natCast]
    refine (C.mem_iwahori_iff _).mpr ⟨(C.mem_K_iff_integral _).mpr ⟨fun w i j =>
      (Valuation.mem_integer_iff _ _).2 (hr w i j).1, fun w i j => ?_⟩,
      C.isLowerIwahori_of_mem_standardRadical p.shape (p.conj_mem_standardRadical _ hx)⟩
    rw [← map_inv, p.conj_inv]
    exact (Valuation.mem_integer_iff _ _).2 (hr w i j).2
  contract := fun L => by
    let A : Set C.G := (C.iwahori : Set C.G) ∩ (C.standardOppositeRadical p.shape : Set C.G)
    have hAc : IsClosed A :=
      C.iwahoriOpen.isClosed.inter (C.isClosed_standardOppositeRadical p.shape)
    have hA : IsCompact A :=
      C.isCompact_iwahori.inter_right (C.isClosed_standardOppositeRadical p.shape)
    have hmemA : ∀ z : ℤ, z ≤ 0 → ∀ l ∈ A, p.t.val ^ z * l * (p.t.val ^ z)⁻¹ ∈ A :=
      fun z hz l hl => Subgroup.mem_inf.mp
        (p.conj_mem_iwahori_inf_standardOppositeRadical hπ hz (Subgroup.mem_inf.mpr hl))
    let Z : ℕ → Set C.G := fun s =>
      A ∩ (fun y => p.t.val ^ (s : ℤ) * y * (p.t.val ^ (s : ℤ))⁻¹) ⁻¹' A
    have hZc : ∀ s, IsClosed (Z s) := fun s =>
      hAc.inter (hAc.preimage ((continuous_const.mul continuous_id).mul continuous_const))
    have hZ : Antitone Z := antitone_nat_of_succ_le fun s => show Z (s + 1) ⊆ Z s from
      fun y hy => by
        refine ⟨hy.1, ?_⟩
        have h := hmemA (-1) (by norm_num)
          (p.t.val ^ ((s + 1 : ℕ) : ℤ) * y * (p.t.val ^ ((s + 1 : ℕ) : ℤ))⁻¹) hy.2
        have e : p.t.val ^ (-1 : ℤ) * (p.t.val ^ ((s + 1 : ℕ) : ℤ) * y *
            (p.t.val ^ ((s + 1 : ℕ) : ℤ))⁻¹) * (p.t.val ^ (-1 : ℤ))⁻¹ =
            p.t.val ^ (s : ℤ) * y * (p.t.val ^ (s : ℤ))⁻¹ := by
          push_cast
          group
        rw [e] at h
        exact h
    have hZ1 : (⋂ s, Z s) ⊆ {1} := by
      intro y hy
      rw [Set.mem_iInter] at hy
      have hyA : y ∈ C.standardOppositeRadical p.shape := (hy 0).1.2
      have hyK : ∀ s : ℕ, p.t.val ^ (s : ℤ) * y * (p.t.val ^ (s : ℤ))⁻¹ ∈ C.iwahori :=
        fun s => (hy s).2.1
      rw [Set.mem_singleton_iff]
      apply C.matrixUnit_injective
      rw [map_one]
      apply Units.ext
      rw [Units.val_one, ← sub_eq_zero]
      funext w i j
      change ((C.matrixUnit y : C.unitary.R) - 1) w i j = 0
      by_contra hne
      have hlt := p.weight_lt_of_mem_standardOppositeRadical hyA hne
      have hij : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hlt
      have hy0 : (C.matrixUnit y).val w i j ≠ 0 := by
        rwa [C.sub_one_apply, Matrix.one_apply_ne hij, sub_zero] at hne
      have hq0 : ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) ≠ 0 :=
        (Valuation.ne_zero_iff _).2 (C.scalarFactorUnit π w).ne_zero
      have key : ∀ s : ℕ, ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit y).val w i j) ≤
          ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) ^ s := by
        intro s
        have h1 : ValuativeRel.valuation (C.unitary.B w) (C.scalar (π : S) w) ^
            ((s : ℤ) * (p.weight w i - p.weight w j)) *
            ValuativeRel.valuation (C.unitary.B w) ((C.matrixUnit y).val w i j) ≤ 1 := by
          rw [← p.valuation_conj]
          exact (Valuation.mem_integer_iff _ _).1
            (((C.mem_K_iff_integral _).1 (C.iwahori_le_K (hyK s))).1 w i j)
        have h2 := mul_le_mul_right h1 (ValuativeRel.valuation (C.unitary.B w)
          (C.scalar (π : S) w) ^ ((s : ℤ) * (p.weight w j - p.weight w i)))
        rw [← mul_assoc, ← zpow_add₀ hq0, mul_one,
          show (s : ℤ) * (p.weight w j - p.weight w i) + (s : ℤ) * (p.weight w i - p.weight w j)
            = 0 by ring, zpow_zero, one_mul] at h2
        rw [← zpow_natCast]
        exact h2.trans (zpow_le_zpow_right_of_le_one₀ ((Valuation.pos_iff _).2
          (C.scalarFactorUnit π w).ne_zero) (hπ w).le
          (le_mul_of_one_le_right (Int.natCast_nonneg s) (by omega)))
      obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement (C.unitary.B w)
      have hρ := (Conductor.SphericalCyclicity.val_lt_one_iff_le_uniformizer hϖ _).1 (hπ w)
      obtain ⟨s, hs⟩ :=
        (Jacquet.eventually_pow_mul_le hϖ hρ ((C.matrixUnit y).val w i j)⁻¹ 1).exists
      have h3 := (mul_le_mul_left (key s) (ValuativeRel.valuation (C.unitary.B w)
        ((C.matrixUnit y).val w i j)⁻¹)).trans hs
      rw [← map_mul, mul_inv_cancel₀ hy0, map_one, pow_one] at h3
      exact absurd hϖ.1 (not_lt.2 h3)
    have hdisj : Disjoint (A \ (L : Set C.G)) (⋂ s, Z s) := by
      rw [Set.disjoint_left]
      intro y hy hyZ
      have h1 : y = 1 := Set.mem_singleton_iff.mp (hZ1 hyZ)
      exact hy.2 (by rw [h1]; exact L.one_mem)
    obtain ⟨s, hs⟩ :=
      (hA.diff L.isOpen).elim_directed_family_closed Z hZc hdisj hZ.directed_ge
    refine ⟨s, fun l hl => ?_⟩
    have hl' : (p.t.val ^ s)⁻¹ * l * p.t.val ^ s =
        p.t.val ^ (-(s : ℤ)) * l * (p.t.val ^ (-(s : ℤ)))⁻¹ := by
      rw [zpow_neg, inv_inv, zpow_natCast]
    have hlA : l ∈ A := Subgroup.mem_inf.mp hl
    have hy : (p.t.val ^ s)⁻¹ * l * p.t.val ^ s ∈ Z s := by
      refine ⟨hl' ▸ hmemA _ (by omega) l hlA, ?_⟩
      show p.t.val ^ (s : ℤ) * ((p.t.val ^ s)⁻¹ * l * p.t.val ^ s) * (p.t.val ^ (s : ℤ))⁻¹ ∈ A
      rw [zpow_natCast]
      simpa [mul_assoc] using hlA
    by_contra hL
    exact Set.disjoint_left.mp hs ⟨hy.1, hL⟩ hy

/-- **Jacquet's lemma for the standard Iwahori subgroup.** Let `ρ` be admissible. If the
Jacquet module along the radical of the shape of `p` has a nonzero vector fixed by a subgroup
of the Levi that contains a Levi conjugate of the standard Iwahori subgroup of the Levi, then
`ρ` has a nonzero vector fixed by the standard Iwahori subgroup. -/
theorem fixedVectors_iwahori_ne_bot {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ C.G V) (hρ : IsAdmissible ρ) (K : Subgroup (C.standardLevi p.shape))
    (hK : ∃ m : C.standardLevi p.shape,
      (C.leviIwahori p.shape).map (MulAut.conj m).toMonoidHom ≤ K)
    (hne : fixedVectors (Jacquet.action ρ (C.standardRadical p.shape) (C.standardLevi p.shape)
      (C.standardLevi_le_normalizer p.shape)) K ≠ ⊥) :
    fixedVectors ρ C.iwahori ≠ ⊥ := by
  obtain ⟨m, hm⟩ := hK
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp
    (fixedVectors_ne_bot_of_map_conj_le _ m hm hne)
  obtain ⟨v, hv⟩ := Jacquet.fixedJacquetMap_surjective_of_iwahoriContraction ρ hρ.1
    C.isCompact_iwahori (p.isIwahoriContraction hπ) (C.standardLevi_le_normalizer p.shape)
    (hρ.2 C.iwahoriOpen) ⟨y, hy⟩
  rw [Submodule.ne_bot_iff]
  refine ⟨v.val, v.property, fun hv0 => hy0 ?_⟩
  have hv' : v = 0 := Subtype.ext hv0
  rw [hv', map_zero] at hv
  exact (congrArg Subtype.val hv).symm

end PositiveElementaryParameter

end SimilitudeModel

open Filter _root_.Topology

namespace UnramifiedUnitaryDatum

/-- In a coefficient field, an element whose powers tend to zero has valuation less than
one. -/
theorem valuation_lt_one_of_tendsto_pow {n : ℕ} (D : UnramifiedUnitaryDatum n)
    {y : D.Coefficients} (hy : Tendsto (fun k : ℕ => y ^ k) atTop (𝓝 0)) (w : D.W) :
    ValuativeRel.valuation (D.B w) (y w) < 1 := by
  rw [← GaloisCohomology.Local.tendsto_pow_atTop_nhds_zero_iff]
  have h := ((continuous_apply w).tendsto 0).comp hy
  simpa [Function.comp_def] using h

end UnramifiedUnitaryDatum

namespace SimilitudeElementaryParameter

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  (p : SimilitudeElementaryParameter D)

/-- An element of order one has valuation less than one. -/
theorem valuation_uniformizer_lt_one : ValuativeRel.valuation F (p.uniformizer : F) < 1 := by
  have hord := p.ord_uniformizer
  by_contra hx
  have h1 : (1 : WithZero (Multiplicative ℤ)) ≤
      IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F (p.uniformizer : F)) := by
    rw [← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)]
    exact (map_le_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F)).2
      (not_lt.mp hx)
  have h2 : 0 ≤ WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
      (ValuativeRel.valuation F (p.uniformizer : F))) := by
    rw [← WithZero.exp_le_exp, WithZero.exp_log (lt_of_lt_of_le zero_lt_one h1).ne',
      WithZero.exp_zero]
    exact h1
  have h3 : (LocalFieldData.ofInstances F).ord (p.uniformizer : F) =
      -WithZero.log (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F
        (ValuativeRel.valuation F (p.uniformizer : F))) := rfl
  omega

theorem tendsto_base_scalar_pow :
    Tendsto (fun k : ℕ => D.base.scalar (p.uniformizer : F) ^ k) atTop (𝓝 0) := by
  have h := (D.base.scalar_closedEmbedding.continuous.tendsto 0).comp
    ((GaloisCohomology.Local.tendsto_pow_atTop_nhds_zero_iff _).2 p.valuation_uniformizer_lt_one)
  simpa [Function.comp_def] using h

/-- The uniformizer has valuation less than one in every coefficient field of the base. -/
theorem valuation_base_scalar_lt_one (w : D.base.unitary.W) :
    ValuativeRel.valuation (D.base.unitary.B w) (D.base.scalar (p.uniformizer : F) w) < 1 :=
  D.base.unitary.valuation_lt_one_of_tendsto_pow p.tendsto_base_scalar_pow w

/-- The image of the uniformizer has valuation less than one in every coefficient field of
the upper model. -/
theorem valuation_upper_scalar_lt_one (w : D.upper.unitary.W) :
    ValuativeRel.valuation (D.upper.unitary.B w)
      (D.upper.scalar ((Units.map (algebraMap F D.extension.L) p.uniformizer :
        D.extension.Lˣ) : D.extension.L) w) < 1 := by
  refine D.upper.unitary.valuation_lt_one_of_tendsto_pow ?_ w
  have h := (D.coefficientExtend_closed.continuous.tendsto 0).comp p.tendsto_base_scalar_pow
  simpa [Function.comp_def, D.coefficientExtend_scalar] using h

/-- The base parameter is an Iwahori contraction for the standard Iwahori subgroup. -/
theorem base_isIwahoriContraction :
    Jacquet.IsIwahoriContraction D.base.iwahoriOpen (D.base.standardRadical p.base.shape)
      (D.base.standardLevi p.base.shape) (D.base.standardOppositeRadical p.base.shape)
      p.base.t.val :=
  p.base.isIwahoriContraction p.valuation_base_scalar_lt_one

/-- The upper parameter is an Iwahori contraction for the standard Iwahori subgroup. -/
theorem upper_isIwahoriContraction :
    Jacquet.IsIwahoriContraction D.upper.iwahoriOpen (D.upper.standardRadical p.upper.shape)
      (D.upper.standardLevi p.upper.shape) (D.upper.standardOppositeRadical p.upper.shape)
      p.upper.t.val :=
  p.upper.isIwahoriContraction p.valuation_upper_scalar_lt_one

end SimilitudeElementaryParameter

end Langlands.BaseChange.Unitary
