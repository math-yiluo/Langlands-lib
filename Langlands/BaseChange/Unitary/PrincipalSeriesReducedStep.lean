import Langlands.BaseChange.Unitary.PrincipalSeriesRankOneReduced

/-!
# Reduced simple steps of the spherical intertwining integral

Let `B` be Borel data with the Iwasawa decomposition and `s` a Weyl representative whose
intertwining radical `U_s` is parametrized by a nonarchimedean local field `L`:
`e : L ≃ₜ U_s` with `e(a + b) = e(a) e(b)` and `e(a) ∈ K ↔ a ∈ O_L`.

*Coroot.* Let `h : Lˣ → M` be a homomorphism with `h(x) e(a) h(x)⁻¹ = e(x² a)` and
`s⁻¹ h(x) s = h(x)⁻¹`, sending units into `K`. Then the Haar modulus of `h(x)` on `U_s` is
`|x|²` (`radicalModulus_coroot`), and under the modulus identity
`δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)` one has `δ_B^{1/2}(h(x)) = |x|`
(`halfModulus_coroot`). If moreover `s⁻¹ e(a) ∈ U h(a⁻¹) K` for `ord a < 0`, the spherical
function satisfies the shell condition of `rankOneReduced_integral` with `z = χ(h(ϖ))`
(`iwasawaFunction_coroot_shell`), whence
`HasSphericalIntegral s χ ((1 - q_L⁻¹ z) / (1 - z))` (`hasSphericalIntegral_coroot`).

*Coordinate.* Let `κ : G → L` be continuous with `κ(e(a)) = a`, additive on `U`, with
`κ(u) = 0 ↔ s⁻¹ u s ∈ U` for `u ∈ U`, and `κ(U ∩ K) ⊆ O_L`. Then `U = N U_s` with
`N = U ∩ s U s⁻¹` and `s⁻¹ (x N x⁻¹) s ⊆ U` for `x ∈ U_s` (`exists_stepComplement_mul`,
`conj_mem_of_stepComplement`), the hypotheses of `hasSphericalIntegral_of_covariant`. And for
`n = s n'` with `U_s ⊆ U_n` and `s U_{n'} s⁻¹ ⊆ U`, the map `(y, c) ↦ s y s⁻¹ c` is a
homeomorphism `U_{n'} × U_s ≃ U_n` compatible with `K` (`stepProductEquiv`), the hypothesis
of `hasSphericalIntegral_mul`.

These are the rank-one reductions of Casselman, *The unramified principal series of p-adic
groups I. The spherical function*, Compositio Math. 40 (1980), §3.
-/

noncomputable section

open MeasureTheory
open scoped NNReal ENNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Group.RelativeWeyl
open Langlands.ClosedSemidirect

universe u v

namespace PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

namespace BorelData

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G}

section Coordinate

variable {L : Type v} [AddCommGroup L] [TopologicalSpace L]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- An additive-to-multiplicative parametrization sends `0` to `1`. -/
theorem param_zero {H : Subgroup G} (e : L ≃ₜ H) (he : ∀ a b, e (a + b) = e a * e b) :
    e 0 = 1 := by
  have h := he 0 0
  rw [add_zero] at h
  exact (mul_eq_left.mp h.symm)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem param_neg {H : Subgroup G} (e : L ≃ₜ H) (he : ∀ a b, e (a + b) = e a * e b) (a : L) :
    e (-a) = (e a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← he, neg_add_cancel, param_zero e he]

/-- The subgroup `U ∩ s U s⁻¹`. -/
def stepComplement (s : B.WeylRepresentative) : Subgroup G :=
  B.borel.U ⊓ B.borel.U.comap (MulAut.conj (s.element : G)⁻¹).toMonoidHom

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
theorem mem_stepComplement (s : B.WeylRepresentative) (g : G) :
    g ∈ B.stepComplement s ↔ g ∈ B.borel.U ∧ (s.element : G)⁻¹ * g * s.element ∈ B.borel.U := by
  change g ∈ B.borel.U ∧ (MulAut.conj (s.element : G)⁻¹) g ∈ B.borel.U ↔ _
  rw [MulAut.conj_apply, inv_inv]

variable (s : B.WeylRepresentative) (e : L ≃ₜ B.intertwiningRadical s)
  (he : ∀ a b, e (a + b) = e a * e b) (κ : G → L)
  (hκe : ∀ a, κ (e a) = a)
  (hκmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, κ (u * v) = κ u + κ v)
  (hκker : ∀ u ∈ B.borel.U, κ u = 0 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)

include hκmul in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [TopologicalSpace L] in
theorem coordinate_one : κ 1 = 0 := by
  have h := hκmul 1 B.borel.U.one_mem 1 B.borel.U.one_mem
  rw [mul_one] at h
  exact (add_eq_left.mp h.symm)

include hκmul in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [TopologicalSpace L] in
theorem coordinate_inv {u : G} (hu : u ∈ B.borel.U) : κ u⁻¹ = -κ u := by
  have h := hκmul u hu u⁻¹ (B.borel.U.inv_mem hu)
  rw [mul_inv_cancel, coordinate_one κ hκmul] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

include hκe hκmul hκker in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- `u e(κ u)⁻¹` lies in `U ∩ s U s⁻¹`. -/
theorem mul_param_inv_mem_stepComplement {u : G} (hu : u ∈ B.borel.U) :
    u * ((e (κ u) : G))⁻¹ ∈ B.stepComplement s := by
  have heU : ((e (κ u) : G))⁻¹ ∈ B.borel.U :=
    B.borel.U.inv_mem (e (κ u)).2.1
  rw [mem_stepComplement]
  refine ⟨B.borel.U.mul_mem hu heU, ?_⟩
  rw [← hκker _ (B.borel.U.mul_mem hu heU), hκmul u hu _ heU,
    coordinate_inv κ hκmul (e (κ u)).2.1, hκe, add_neg_cancel]

include hκe hκmul hκker in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- **`U = N U_s`.** -/
theorem exists_stepComplement_mul :
    ∀ u ∈ B.borel.U, ∃ v ∈ B.stepComplement s, ∃ c ∈ B.intertwiningRadical s, u = v * c := by
  intro u hu
  refine ⟨u * ((e (κ u) : G))⁻¹,
    mul_param_inv_mem_stepComplement s e κ hκe hκmul hκker hu, e (κ u), (e (κ u)).2, ?_⟩
  rw [inv_mul_cancel_right]

include hκmul hκker in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [TopologicalSpace L] in
/-- **`s⁻¹ (x N x⁻¹) s ⊆ U`.** -/
theorem conj_mem_of_stepComplement :
    ∀ x ∈ B.intertwiningRadical s, ∀ v ∈ B.stepComplement s,
      (s.element : G)⁻¹ * (x * v * x⁻¹) * s.element ∈ B.borel.U := by
  intro x hx v hv
  rw [mem_stepComplement] at hv
  have hxU : x ∈ B.borel.U := hx.1
  have hvU := hv.1
  have hxv : x * v ∈ B.borel.U := B.borel.U.mul_mem hxU hvU
  have hmem : x * v * x⁻¹ ∈ B.borel.U := B.borel.U.mul_mem hxv (B.borel.U.inv_mem hxU)
  rw [← hκker _ hmem, hκmul _ hxv _ (B.borel.U.inv_mem hxU), hκmul _ hxU _ hvU,
    (hκker v hvU).mpr hv.2, coordinate_inv κ hκmul hxU, add_zero, add_neg_cancel]

include e hκe hκmul hκker in
/-- **The product decomposition of an intertwining radical along a simple step.** For
`n = s n'` with `U_s ⊆ U_n` and `s U_{n'} s⁻¹ ⊆ U`, the map `(y, c) ↦ s y s⁻¹ c` is a
homeomorphism `U_{n'} × U_s ≃ U_n`; its inverse is `x ↦ (s⁻¹ x e(κ x)⁻¹ s, e(κ x))`. -/
def stepProductEquiv (hκc : Continuous κ) {n n' : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U) :
    B.intertwiningRadical n' × B.intertwiningRadical s ≃ₜ B.intertwiningRadical n := by
  have hnG : (n.element : G) = s.element * n'.element := congrArg Subtype.val hn
  have hrad : ∀ {m : B.WeylRepresentative} {x : G},
      x ∈ B.intertwiningRadical m ↔
        x ∈ B.borel.U ∧ ((m.element : G))⁻¹ * x * m.element ∈ B.opposite := by
    intro m x
    change x ∈ B.borel.U ∧ (MulAut.conj (m.element : G)⁻¹) x ∈ B.opposite ↔ _
    rw [MulAut.conj_apply, inv_inv]
  have hfwd : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 ∈ B.intertwiningRadical n := by
    intro p
    rw [hrad]
    refine ⟨B.borel.U.mul_mem (hsub' _ p.1.2) p.2.2.1, ?_⟩
    have h1 := (hrad.mp p.1.2).2
    have h2 := hsub _ p.2.2
    have : ((n.element : G))⁻¹ * ((s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2) *
        n.element = (((n'.element : G))⁻¹ * p.1 * n'.element) *
          (((n.element : G))⁻¹ * p.2 * n.element) := by
      rw [hnG]; group
    rw [this]
    exact B.opposite.mul_mem h1 h2
  have hbwd1 : ∀ x : B.intertwiningRadical n,
      ((s.element : G))⁻¹ * ((x : G) * ((e (κ x) : G))⁻¹) * s.element ∈
        B.intertwiningRadical n' := by
    intro x
    have hxU : (x : G) ∈ B.borel.U := (hrad.mp x.2).1
    have hc := (mem_stepComplement s _).mp
      (mul_param_inv_mem_stepComplement s e κ hκe hκmul hκker hxU)
    rw [hrad]
    refine ⟨hc.2, ?_⟩
    have h1 := (hrad.mp x.2).2
    have h2 := hsub _ ((B.intertwiningRadical s).inv_mem (e (κ x)).2)
    have : ((n'.element : G))⁻¹ *
        (((s.element : G))⁻¹ * ((x : G) * ((e (κ x) : G))⁻¹) * s.element) * n'.element =
        (((n.element : G))⁻¹ * x * n.element) *
          (((n.element : G))⁻¹ * ((e (κ x) : G))⁻¹ * n.element) := by
      rw [hnG]; group
    rw [this]
    exact B.opposite.mul_mem h1 h2
  have hκfwd : ∀ p : B.intertwiningRadical n' × B.intertwiningRadical s,
      κ ((s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2) = e.symm p.2 := by
    intro p
    have hA := hsub' _ p.1.2
    rw [hκmul _ hA _ p.2.2.1, (hκker _ hA).mpr (by
      have : ((s.element : G))⁻¹ * ((s.element : G) * p.1 * ((s.element : G))⁻¹) *
          s.element = p.1 := by group
      rw [this]; exact p.1.2.1), zero_add]
    conv_lhs => rw [← e.apply_symm_apply p.2]
    exact hκe _
  exact
    { toFun := fun p => ⟨(s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2, hfwd p⟩
      invFun := fun x => (⟨((s.element : G))⁻¹ * ((x : G) * ((e (κ x) : G))⁻¹) * s.element,
        hbwd1 x⟩, e (κ x))
      left_inv := by
        intro p
        have hk := hκfwd p
        ext
        · simp only [hk, Homeomorph.apply_symm_apply]
          group
        · simp only [hk, Homeomorph.apply_symm_apply]
      right_inv := by
        intro x
        apply Subtype.ext
        simp only
        group
      continuous_toFun := by
        apply Continuous.subtype_mk
        fun_prop
      continuous_invFun := by
        have hκx : Continuous fun x : B.intertwiningRadical n => κ x :=
          hκc.comp continuous_subtype_val
        have hex : Continuous fun x : B.intertwiningRadical n => ((e (κ x) : G)) :=
          continuous_subtype_val.comp (e.continuous.comp hκx)
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (e.continuous.comp hκx)
        exact (continuous_const.mul (continuous_subtype_val.mul hex.inv)).mul continuous_const }

omit [LocallyCompactSpace G] in
theorem stepProductEquiv_apply (hκc : Continuous κ) {n n' : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (p : B.intertwiningRadical n' × B.intertwiningRadical s) :
    (stepProductEquiv s e κ hκe hκmul hκker hκc hn hsub hsub' p : G) =
      (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 := rfl

include hκmul hκker in
omit [LocallyCompactSpace G] [NonarchimedeanGroup G] [TopologicalSpace L] in
theorem coordinate_conj_mul {y c : G} (hA : (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (hy : y ∈ B.borel.U) (hc : c ∈ B.borel.U) :
    κ ((s.element : G) * y * ((s.element : G))⁻¹ * c) = κ c := by
  rw [hκmul _ hA _ hc, (hκker _ hA).mpr (by
    have : ((s.element : G))⁻¹ * ((s.element : G) * y * ((s.element : G))⁻¹) *
        s.element = y := by group
    rw [this]; exact hy), zero_add]

omit [LocallyCompactSpace G] in
/-- **Compatibility of the step decomposition with `K`.** -/
theorem stepProductEquiv_mem_level {O : Set L}
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ O)
    (hκK : ∀ u ∈ B.borel.U, u ∈ B.level.subgroup → κ u ∈ O)
    (hκc : Continuous κ) {n n' : B.WeylRepresentative}
    (hn : n.element = s.element * n'.element)
    (hsub : ∀ c ∈ B.intertwiningRadical s,
      ((n.element : G))⁻¹ * c * n.element ∈ B.opposite)
    (hsub' : ∀ y ∈ B.intertwiningRadical n',
      (s.element : G) * y * ((s.element : G))⁻¹ ∈ B.borel.U)
    (p : B.intertwiningRadical n' × B.intertwiningRadical s) :
    (stepProductEquiv s e κ hκe hκmul hκker hκc hn hsub hsub' p : G) ∈ B.level.subgroup ↔
      ((p.1 : G) ∈ B.level.subgroup ∧ (p.2 : G) ∈ B.level.subgroup) := by
  rw [stepProductEquiv_apply]
  have hsK : (s.element : G) ∈ B.level.subgroup := s.mem_level
  have hA := hsub' _ p.1.2
  constructor
  · intro hx
    have hxU : (s.element : G) * p.1 * ((s.element : G))⁻¹ * p.2 ∈ B.borel.U :=
      B.borel.U.mul_mem hA p.2.2.1
    have hκx := hκK _ hxU hx
    rw [coordinate_conj_mul s κ hκmul hκker hA p.1.2.1 p.2.2.1] at hκx
    have hc : (p.2 : G) ∈ B.level.subgroup := by
      have h := (heK (κ p.2)).mpr hκx
      have hp : e (κ p.2) = p.2 := by
        conv_lhs => rw [← e.apply_symm_apply p.2, hκe]
        exact e.apply_symm_apply p.2
      rwa [hp] at h
    refine ⟨?_, hc⟩
    have hA' : (s.element : G) * p.1 * ((s.element : G))⁻¹ ∈ B.level.subgroup := by
      have := B.level.subgroup.mul_mem hx (B.level.subgroup.inv_mem hc)
      rwa [mul_inv_cancel_right] at this
    have := B.level.subgroup.mul_mem (B.level.subgroup.mul_mem
      (B.level.subgroup.inv_mem hsK) hA') hsK
    have heq : ((s.element : G))⁻¹ * ((s.element : G) * p.1 * ((s.element : G))⁻¹) *
        s.element = p.1 := by group
    rwa [heq] at this
  · rintro ⟨h1, h2⟩
    exact B.level.subgroup.mul_mem (B.level.subgroup.mul_mem
      (B.level.subgroup.mul_mem hsK h1) (B.level.subgroup.inv_mem hsK)) h2

end Coordinate

/-- An intertwining radical parametrized by an additive group is commutative, hence
unimodular. -/
theorem isUnimodularModulus_of_param {L : Type v} [AddCommGroup L] [TopologicalSpace L]
    (s : B.WeylRepresentative) (e : L ≃ₜ B.intertwiningRadical s)
    (he : ∀ a b, e (a + b) = e a * e b) :
    Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical s) := by
  intro u
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical s)
  rw [HaarModulus.closedNormalizerCharacter_eq]
  apply Units.ext
  rw [HaarModulus.normalizerCharacter_apply, Units.val_one]
  have hid : HaarModulus.normalizerConj (B.intertwiningRadical s)
      ⟨(u : G), Subgroup.le_normalizer u.2⟩ = ContinuousMulEquiv.refl _ := by
    ext y
    change (u : G) * y * (u : G)⁻¹ = y
    have hcomm : (u : B.intertwiningRadical s) * y = y * u := by
      rw [← e.apply_symm_apply u, ← e.apply_symm_apply y, ← he, ← he, add_comm]
    have := congrArg Subtype.val hcomm
    simp only [Subgroup.coe_mul] at this
    rw [this, mul_inv_cancel_right]
  rw [hid]
  exact mulEquivHaarChar_refl

section Coroot

variable {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- **The Haar modulus of a coroot on its root group.** If `h(x) e(a) h(x)⁻¹ = e(x² a)`, then
conjugation by `h(x)` scales the Haar measure of `U_s` by `|x|²`. -/
theorem radicalModulus_coroot (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (e : L ≃ₜ B.intertwiningRadical s)
    (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : L), ((h x : B.borel.M) : G) * e a * ((h x : B.borel.M) : G)⁻¹ =
      e ((x : L) ^ 2 * a))
    (x : Lˣ) :
    (B.radicalModulus hMop s (h x) : ℝ≥0) =
      BaseChange.residueAbsoluteNNReal L ((x : L) ^ 2) := by
  let _ : MeasurableSpace L := _root_.borel L
  have : BorelSpace L := ⟨rfl⟩
  have hHs := B.isClosed_intertwiningRadical s
  have := locallyCompactSpace_of_isClosed hHs
  have hν : ((radicalHaar s).map e.symm).IsAddHaarMeasure :=
    isAddHaarMeasure_map_symm (radicalHaar s) e he
  set ν := (radicalHaar s).map e.symm with hνdef
  set O : Set L := ((ValuativeRel.valuation L).integer : Set L) with hOdef
  have hOmeas : MeasurableSet O :=
    (Valuation.isOpen_integer (v := ValuativeRel.valuation L)).measurableSet
  have hνO : ν O = 1 := by
    rw [hνdef, Measure.map_apply e.symm.measurable hOmeas]
    have hpre : e.symm ⁻¹' O =
        {y : B.intertwiningRadical s | (y : G) ∈ B.level.subgroup} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, hOdef, SetLike.mem_coe]
      rw [← heK, Homeomorph.apply_symm_apply]
    rw [hpre]
    exact levelHaarOn_level B.level hHs
  set g : Subgroup.normalizer ((B.intertwiningRadical s : Set G)) :=
    ⟨((h x : B.borel.M) : G), le_normalizer_intertwiningRadical hMop s (h x).2⟩ with hg
  have hrad : (B.radicalModulus hMop s (h x) : ℝ≥0) =
      (HaarModulus.normalizerCharacter (B.intertwiningRadical s) g : ℝ≥0) := rfl
  have key := HaarModulus.normalizerCharacter_smul_map (B.intertwiningRadical s) g
    (radicalHaar s)
  have hcomp : (e.symm ∘ HaarModulus.normalizerConj (B.intertwiningRadical s) g) =
      (fun a => (x : L) ^ 2 * a) ∘ e.symm := by
    funext u
    simp only [Function.comp_apply]
    rw [Homeomorph.symm_apply_eq]
    apply Subtype.ext
    change ((h x : B.borel.M) : G) * u * ((h x : B.borel.M) : G)⁻¹ = _
    rw [← hconj, Homeomorph.apply_symm_apply]
  have hx2 : (x : L) ^ 2 ≠ 0 := pow_ne_zero _ x.ne_zero
  have key2 := congrArg (fun μ => μ.map e.symm) key
  rw [Measure.map_smul, Measure.map_map e.symm.measurable
    (map_continuous (HaarModulus.normalizerConj (B.intertwiningRadical s) g)).measurable, hcomp,
    ← Measure.map_map (measurable_const_mul _) e.symm.measurable, ← hνdef,
    BaseChange.map_mul_residueAbsolute L ν _ hx2, smul_smul] at key2
  have key3 := congrArg (fun μ : Measure L => μ O) key2
  simp only [Measure.smul_apply, hνO, ENNReal.smul_def, smul_eq_mul, mul_one] at key3
  have hne : BaseChange.residueAbsoluteNNReal L ((x : L) ^ 2) ≠ 0 :=
    (map_ne_zero _).mpr hx2
  rw [hrad, ← mul_inv_eq_one₀ hne]
  exact_mod_cast key3
  exact e.symm.measurable.aemeasurable

/-- **The half modulus of a coroot.** If `s⁻¹ h(x) s = h(x)⁻¹` and
`δ_B^{1/2}(s⁻¹ m s) δ_{U_s}(m) = δ_B^{1/2}(m)`, then `δ_B^{1/2}(h(x)) = |x|`. -/
theorem halfModulus_coroot (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (e : L ≃ₜ B.intertwiningRadical s)
    (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : L), ((h x : B.borel.M) : G) * e a * ((h x : B.borel.M) : G)⁻¹ =
      e ((x : L) ^ 2 * a))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (x : Lˣ) :
    (B.borel.halfModulus (h x) : ℂ) =
      ((BaseChange.residueAbsoluteNNReal L (x : L) : ℝ) : ℂ) := by
  have h1 := hδ (h x)
  rw [hsconj, map_inv, Units.val_inv_eq_inv_val,
    radicalModulus_coroot hMop s e he heK h hconj x, map_pow] at h1
  rw [Triple.halfModulus_apply] at h1 ⊢
  set r := NNReal.sqrt (B.borel.modulus (h x) : ℝ≥0) with hr
  set t := BaseChange.residueAbsoluteNNReal L (x : L) with ht
  have hr0 : ((r : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, hr, Ne, NNReal.sqrt_eq_zero]
    exact Units.ne_zero _
  rw [inv_mul_eq_iff_eq_mul₀ hr0] at h1
  have h2 : ((t ^ 2 : ℝ≥0) : ℝ) = (r : ℝ) * r := by exact_mod_cast h1
  have h3 : t ^ 2 = r ^ 2 := by
    rw [sq r]; exact_mod_cast h2
  have h4 : r = t := ((pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h3).symm
  rw [h4]

end Coroot

namespace IsIwasawa

variable (hB : B.IsIwasawa)
include hB

/-- **The spherical function on the shells of a reduced root group.** If moreover `h` sends
units into `K` and `s⁻¹ e(a) ∈ U h(a⁻¹) K` for `ord a < 0`, then on `ord a = -k`
the spherical function is `φ_χ(s⁻¹ e(a)) = (q_L⁻¹ z)^k` with `z = χ(h(ϖ))`. -/
theorem iwasawaFunction_coroot_shell {L : Type v} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : L), ((h x : B.borel.M) : G) * e a * ((h x : B.borel.M) : G)⁻¹ =
      e ((x : L) ^ 2 * a))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (a : L) (ha : a ≠ 0), FML.ord L a < 0 →
      ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
        (s.element : G)⁻¹ * e a = u * ((h (Units.mk0 a ha)⁻¹ : B.borel.M) : G) * k)
    (a : L) (k : ℕ) (ha : FML.ord L a = ((-((k + 1 : ℕ) : ℤ) : ℤ) : WithTop ℤ)) :
    hB.iwasawaFunction (sphericalCharacter χ) ((s.element : G)⁻¹ * e a) =
      ((LocalField.residueCardinality L : ℂ) ^ (k + 1))⁻¹ *
        (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
          (LocalField.uniformizer_ne_zero L))) : ℂ) ^ (k + 1) := by
  have ha0 : a ≠ 0 := (FML.ord_ne_top_iff L).mp (by rw [ha]; exact WithTop.coe_ne_top)
  have hneg : FML.ord L a < 0 := by
    rw [ha]
    exact_mod_cast (by omega : -((k + 1 : ℕ) : ℤ) < 0)
  obtain ⟨u, hu, k', hk', heq⟩ := hiw a ha0 hneg
  set ϖ : Lˣ := Units.mk0 (LocalField.uniformizer L) (LocalField.uniformizer_ne_zero L)
    with hϖ
  have hw : FML.ord L ((Units.mk0 a ha0 * ϖ ^ (k + 1) : Lˣ) : L) = 0 := by
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_mk0, FML.ord_mul, ha, hϖ,
      Units.val_mk0, (FML.ord L).map_pow, LocalField.ord_uniformizer]
    rw [nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, neg_add_cancel, WithTop.coe_zero]
  have hinv : (Units.mk0 a ha0)⁻¹ = ϖ ^ (k + 1) * (Units.mk0 a ha0 * ϖ ^ (k + 1))⁻¹ := by
    rw [mul_inv, mul_left_comm, mul_inv_cancel, mul_one]
  have hval := hB.iwasawaFunction_eq (sphericalCharacter χ)
    (fun _ hm => sphericalCharacter_eq_one χ hm)
    (B.borel.combine ⟨u, hu⟩ (h (Units.mk0 a ha0)⁻¹)) hk'
  rw [B.borel.combine_val, B.borel.projection_combine] at hval
  rw [heq, hval, hinv, map_mul, map_pow, map_inv, map_mul, map_pow, map_inv,
    sphericalCharacter_eq_one χ (hunit _ hw), inv_one, mul_one, Units.val_pow_eq_pow_val]
  have hϖv : (sphericalCharacter χ (h ϖ) : ℂ) =
      (LocalField.residueCardinality L : ℂ)⁻¹ * (χ.toMonoidHom (h ϖ) : ℂ) := by
    change ((B.borel.halfModulus (h ϖ) * χ.toMonoidHom (h ϖ) : ℂˣ) : ℂ) = _
    rw [Units.val_mul, halfModulus_coroot hMop s e he heK h hconj hsconj hδ ϖ]
    congr 1
    change ((LocalField.residueNormalizedAbsoluteValue L (LocalField.uniformizer L) : ℝ) : ℂ) = _
    rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
    push_cast
    rfl
  rw [hϖv, mul_pow, inv_pow]

/-- **The reduced rank-one c-factor from a coroot.** Under the coordinate and coroot
hypotheses, `∫_{U_s} φ_χ(s⁻¹ x g) dx = (1 - q_L⁻¹ z)/(1 - z) φ_{sχ}(g)` with
`z = χ(h(ϖ))`, `‖z‖ < 1`, and absolute convergence. -/
theorem hasSphericalIntegral_coroot {L : Type v} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    (κ : G → L) (hκe : ∀ a, κ (e a) = a)
    (hκmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, κ (u * v) = κ u + κ v)
    (hκker : ∀ u ∈ B.borel.U, κ u = 0 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : L), ((h x : B.borel.M) : G) * e a * ((h x : B.borel.M) : G)⁻¹ =
      e ((x : L) ^ 2 * a))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (a : L) (ha : a ≠ 0), FML.ord L a < 0 →
      ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
        (s.element : G)⁻¹ * e a = u * ((h (Units.mk0 a ha)⁻¹ : B.borel.M) : G) * k)
    (hz : ‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
      (LocalField.uniformizer_ne_zero L))) : ℂ)‖ < 1) :
    hB.HasSphericalIntegral s χ
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ *
          (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)) /
        (1 - (χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ))) :=
  hB.hasSphericalIntegral_rankOneReduced hMop s χ hδ (B.stepComplement s)
    (exists_stepComplement_mul s e κ hκe hκmul hκker)
    (conj_mem_of_stepComplement s κ hκmul hκker)
    (isUnimodularModulus_of_param s e he) e he heK hz
    (hB.iwasawaFunction_coroot_shell hMop s χ hδ e he heK h hconj hsconj hunit hiw)

/-- The `|χ|` companion of `hasSphericalIntegral_coroot`, with `‖z‖` in place of `z`. -/
theorem hasSphericalIntegral_coroot_abs {L : Type v} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (s : B.WeylRepresentative) (χ : B.UnramifiedCharacter)
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (((B.radicalModulus hMop s m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)
    (e : L ≃ₜ B.intertwiningRadical s) (he : ∀ a b, e (a + b) = e a * e b)
    (heK : ∀ a, (e a : G) ∈ B.level.subgroup ↔ a ∈ (ValuativeRel.valuation L).integer)
    (κ : G → L) (hκe : ∀ a, κ (e a) = a)
    (hκmul : ∀ u ∈ B.borel.U, ∀ v ∈ B.borel.U, κ (u * v) = κ u + κ v)
    (hκker : ∀ u ∈ B.borel.U, κ u = 0 ↔ (s.element : G)⁻¹ * u * s.element ∈ B.borel.U)
    (h : Lˣ →* B.borel.M)
    (hconj : ∀ (x : Lˣ) (a : L), ((h x : B.borel.M) : G) * e a * ((h x : B.borel.M) : G)⁻¹ =
      e ((x : L) ^ 2 * a))
    (hsconj : ∀ x : Lˣ, B.leviConj s.element (h x) = (h x)⁻¹)
    (hunit : ∀ v : Lˣ, FML.ord L (v : L) = 0 → ((h v : B.borel.M) : G) ∈ B.level.subgroup)
    (hiw : ∀ (a : L) (ha : a ≠ 0), FML.ord L a < 0 →
      ∃ u ∈ B.borel.U, ∃ k ∈ B.level.subgroup,
        (s.element : G)⁻¹ * e a = u * ((h (Units.mk0 a ha)⁻¹ : B.borel.M) : G) * k)
    (hz : ‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
      (LocalField.uniformizer_ne_zero L))) : ℂ)‖ < 1) :
    hB.HasSphericalIntegral s χ.abs
      ((1 - (LocalField.residueCardinality L : ℂ)⁻¹ *
          ((‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)‖ : ℝ) : ℂ)) /
        (1 - ((‖(χ.toMonoidHom (h (Units.mk0 (LocalField.uniformizer L)
            (LocalField.uniformizer_ne_zero L))) : ℂ)‖ : ℝ) : ℂ))) :=
  hB.hasSphericalIntegral_rankOneReduced_abs hMop s χ hδ (B.stepComplement s)
    (exists_stepComplement_mul s e κ hκe hκmul hκker)
    (conj_mem_of_stepComplement s κ hκmul hκker)
    (isUnimodularModulus_of_param s e he) e he heK hz
    (hB.iwasawaFunction_coroot_shell hMop s χ hδ e he heK h hconj hsconj hunit hiw)

end IsIwasawa

end BorelData

end PrincipalSeries

end Langlands.BaseChange.Unitary
