import Langlands.Endoscopy.Tempered.OuterJacquetTestStatement
import Langlands.Representation.Aubert.General.ConjugateParabolic

/-! # The conjugate parabolic and the conjugate Jacquet cell

Let `g` be an element of `G`. Conjugation by `g` carries a parabolic decomposition `D` of `G`
to the decomposition `D.conj g` of the conjugate subgroups, and `D.conjugator g` is the
`Conjugator` from `D` to `D.conj g` with representative `g`. A Jacquet cell `C` for `U` goes to
the cell `C.conj g h` with the conjugate opposite radical and domain, the representative
`g * C.long * g⁻¹`, and the image of the Haar measure of `C` under conjugation. Here `h` says
that conjugation by `g` carries the domain of `C` into `U`.

The sections of `D.conj g` are those of `D` composed with conjugation by `g⁻¹`; this is the
left translation `Conjugator.left` after right translation by `g`. If `g` preserves `U` and the
character `χ`, the Jacquet integrand of the conjugate cell at a conjugate section, composed with
conjugation, is the Jacquet integrand of `C`. Hence continuation of the Jacquet integral, and so
`Tempered.JacquetValue`, passes to the conjugate cell and parabolic, with the functional
`D.conjFunctional g hg Λ` that takes the value `Λ f` at the conjugate section of `f`. -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.Outer

universe w

variable {G : Type w} [Group G]

/-- If `g` preserves `U` and `χ`, then `g * n * g⁻¹` lies in `U` for every `n` in `U`. -/
theorem Preserves.conj_mem {g : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves g U χ)
    {n : G} (hn : n ∈ U) : g * n * g⁻¹ ∈ U := by
  obtain ⟨v, hv, -⟩ := h ⟨n, hn⟩
  have e : g * n * g⁻¹ = v := by
    rw [hv, mul_inv_cancel_right]
  rw [e]
  exact v.property

/-- If `g` preserves `U` and `χ`, then `χ (g * n * g⁻¹) = χ n` for every `n` in `U`. -/
theorem Preserves.conj_character {g : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves g U χ)
    {n : G} (hn : n ∈ U) : χ ⟨g * n * g⁻¹, h.conj_mem hn⟩ = χ ⟨n, hn⟩ := by
  obtain ⟨v, hv, hχ⟩ := h ⟨n, hn⟩
  have e : (⟨g * n * g⁻¹, h.conj_mem hn⟩ : U) = v := by
    apply Subtype.ext
    change g * n * g⁻¹ = v.val
    rw [hv, mul_inv_cancel_right]
  rw [e, hχ]

/-- An involution that preserves `U` and `χ` has an inverse that preserves them. -/
theorem Preserves.inv_of_sq {g : G} {U : Subgroup G} {χ : U →* ℂˣ} (h : Preserves g U χ)
    (hg : g ^ 2 = 1) : Preserves g⁻¹ U χ := by
  have e : g⁻¹ = g := inv_eq_of_mul_eq_one_right (by rw [← pow_two, hg])
  rw [e]
  exact h

end Langlands.Endoscopy.Outer

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Aubert.General.GroupTransport

universe u v

section Conjugate

variable {G : Type u} [Group G]

/-- `g * x * g⁻¹` lies in the conjugate `g H g⁻¹` exactly when `x` lies in `H`. -/
theorem conj_mem_conjugateSubgroup (g : G) (H : Subgroup G) (x : G) :
    g * x * g⁻¹ ∈ conjugateSubgroup g H ↔ x ∈ H := by
  rw [mem_conjugateSubgroup]
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one]

/-- The conjugate `g H g⁻¹` is the image of `H` under conjugation by `g`. -/
theorem coe_conjugateSubgroup (g : G) (H : Subgroup G) :
    (conjugateSubgroup g H : Set G) = (fun x => g * x * g⁻¹) '' (H : Set G) := by
  ext x
  constructor
  · intro hx
    refine ⟨g⁻¹ * x * g, (mem_conjugateSubgroup g H x).mp hx, ?_⟩
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one]
  · rintro ⟨y, hy, rfl⟩
    exact (conj_mem_conjugateSubgroup g H y).mpr hy

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The conjugate of a compact subgroup is compact. -/
theorem conjugateSubgroup_isCompact (g : G) {H : Subgroup G} (hH : IsCompact (H : Set G)) :
    IsCompact (conjugateSubgroup g H : Set G) := by
  rw [coe_conjugateSubgroup]
  exact hH.image (by fun_prop)

/-- The conjugate of an open subgroup is open. -/
theorem conjugateSubgroup_isOpen (g : G) {H : Subgroup G} (hH : IsOpen (H : Set G)) :
    IsOpen (conjugateSubgroup g H : Set G) := by
  have e : (conjugateSubgroup g H : Set G) = (fun x : G => g⁻¹ * x * g) ⁻¹' (H : Set G) := by
    ext x
    exact mem_conjugateSubgroup g H x
  rw [e]
  exact hH.preimage (by fun_prop)

/-- The conjugate parabolic decomposition: the conjugates by `g` of the parabolic, its Levi
and its unipotent radical. -/
def Parabolic.conj (D : Parabolic G) (g : G) : Parabolic G where
  P := conjugateSubgroup g D.P
  M := conjugateSubgroup g D.M
  N := conjugateSubgroup g D.N
  split := D.split.conjugate g
  closed := isClosed_conjugateSubgroup g D.closed

/-- Conjugation by `g` carries the whole decomposition `D` to `D.conj g`. -/
def Parabolic.conjugator (D : Parabolic G) (g : G) : Conjugator D (D.conj g) where
  rep := g
  carries x := (conj_mem_conjugateSubgroup g D.M x).symm
  parabolic x := (conj_mem_conjugateSubgroup g D.P x).symm
  radical x := (conj_mem_conjugateSubgroup g D.N x).symm

@[simp] theorem Parabolic.conjugator_rep (D : Parabolic G) (g : G) :
    (D.conjugator g).rep = g :=
  rfl

end Conjugate

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

namespace Parabolic

variable (D : Parabolic G) (g : G)

/-- Right translation in the induced representation is multiplicative. -/
theorem ind_ind (π : Representation ℂ D.M V) (a b : G) (f : D.sections π) :
    D.ind π a (D.ind π b f) = D.ind π (a * b) f := by
  rw [map_mul, Module.End.mul_apply]

/-- The section of `D.conj g` obtained from a section `f` of `D`: the left translate by `g` of the
right translate of `f` by `g`, that is, `x ↦ f (g⁻¹ * x * g)`. -/
def conjSection (π : Representation ℂ D.M V) (f : D.sections π) :
    (D.conj g).sections ((D.conjugator g).toLift.act π) :=
  (D.conjugator g).left π (D.ind π g f)

/-- The inverse of `conjSection`. -/
def conjSectionInv (π : Representation ℂ D.M V)
    (f : (D.conj g).sections ((D.conjugator g).toLift.act π)) : D.sections π :=
  D.ind π g⁻¹ (((D.conjugator g).left π).symm f)

theorem conjSection_eval (π : Representation ℂ D.M V) (f : D.sections π) (x : G) :
    (D.conj g).eval ((D.conjugator g).toLift.act π) (D.conjSection g π f) x =
      D.eval π f (g⁻¹ * x * g) :=
  rfl

@[simp] theorem conjSection_conjSectionInv (π : Representation ℂ D.M V)
    (f : (D.conj g).sections ((D.conjugator g).toLift.act π)) :
    D.conjSection g π (D.conjSectionInv g π f) = f := by
  unfold conjSection conjSectionInv
  rw [ind_ind, mul_inv_cancel, map_one, Module.End.one_apply,
    Representation.Equiv.apply_symm_apply]

@[simp] theorem conjSectionInv_conjSection (π : Representation ℂ D.M V) (f : D.sections π) :
    D.conjSectionInv g π (D.conjSection g π f) = f := by
  unfold conjSection conjSectionInv
  rw [Representation.Equiv.symm_apply_apply, ind_ind, inv_mul_cancel, map_one,
    Module.End.one_apply]

theorem conjSectionInv_eval (π : Representation ℂ D.M V)
    (f : (D.conj g).sections ((D.conjugator g).toLift.act π)) (x : G) :
    D.eval π (D.conjSectionInv g π f) x =
      (D.conj g).eval ((D.conjugator g).toLift.act π) f (g * x * g⁻¹) := by
  conv_rhs => rw [← D.conjSection_conjSectionInv g π f]
  rw [conjSection_eval]
  congr 1
  group

/-- The functional on the sections of `D.conj g` that takes the value `Λ f` at
`D.conjSection g π f`. It is a Whittaker functional for `U` and `χ` when `g⁻¹` preserves them. -/
def conjFunctional {U : Subgroup G} {χ : U →* ℂˣ} (hg : Outer.Preserves g⁻¹ U χ)
    {π : Representation ℂ D.M V} (Λ : Whittaker.functionals U χ (D.ind π)) :
    Whittaker.functionals U χ ((D.conj g).ind ((D.conjugator g).toLift.act π)) :=
  ⟨Λ.val ∘ₗ (D.ind π g⁻¹ ∘ₗ ((D.conjugator g).left π).symm.toLinearMap), by
    intro n v
    obtain ⟨m, hm, hχ⟩ := hg n
    change Λ.val (D.ind π g⁻¹ (((D.conjugator g).left π).symm
        ((D.conj g).ind ((D.conjugator g).toLift.act π) n v))) =
      (χ n : ℂ) * Λ.val (D.ind π g⁻¹ (((D.conjugator g).left π).symm v))
    have hi : ((D.conjugator g).left π).symm
        ((D.conj g).ind ((D.conjugator g).toLift.act π) n v) =
          D.ind π n (((D.conjugator g).left π).symm v) :=
      Representation.IntertwiningMap.isIntertwining _ _
        ((D.conjugator g).left π).symm.toIntertwiningMap (n : G) v
    rw [hi, ind_ind, hm, ← ind_ind, Λ.property m, hχ]⟩

@[simp] theorem conjFunctional_conjSection {U : Subgroup G} {χ : U →* ℂˣ}
    (hg : Outer.Preserves g⁻¹ U χ) {π : Representation ℂ D.M V}
    (Λ : Whittaker.functionals U χ (D.ind π)) (f : D.sections π) :
    (D.conjFunctional g hg Λ).val (D.conjSection g π f) = Λ.val f := by
  change Λ.val (D.conjSectionInv g π (D.conjSection g π f)) = Λ.val f
  rw [conjSectionInv_conjSection]

end Parabolic

section Cell

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G}

namespace JacquetCell

/-- Conjugation by `g` from the domain of `C` to its conjugate. -/
def domainConj (C : JacquetCell U) (g : G) : C.domain ≃ₜ* conjugateSubgroup g C.domain :=
  subgroupEquiv (Continuous.innerConjugationEquiv g)
    (fun x => (conj_mem_conjugateSubgroup g C.domain x).symm)

/-- The conjugate Jacquet cell: the conjugates by `g` of the opposite radical and of the domain,
the representative `g * C.long * g⁻¹`, and the image of the Haar measure of `C`. -/
def conj (C : JacquetCell U) (g : G) (h : ∀ n ∈ C.domain, g * n * g⁻¹ ∈ U) :
    JacquetCell U where
  opp := conjugateSubgroup g C.opp
  long := g * C.long * g⁻¹
  domain := conjugateSubgroup g C.domain
  mem_domain n := by
    simp only [mem_conjugateSubgroup]
    rw [C.mem_domain]
    have e : g⁻¹ * ((g * C.long * g⁻¹)⁻¹ * n * (g * C.long * g⁻¹)) * g =
        C.long⁻¹ * (g⁻¹ * n * g) * C.long := by
      group
    rw [e]
  le n hn := by
    have hU := h _ ((mem_conjugateSubgroup g C.domain n).mp hn)
    simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hU
  μ := C.μ.map (C.domainConj g)
  haar := by
    have := C.haar
    infer_instance

variable (C : JacquetCell U) (g : G) (h : ∀ n ∈ C.domain, g * n * g⁻¹ ∈ U)

/-- Conjugation by `g` from the domain of `C` to the domain of `C.conj g h`. -/
def conjEquiv : C.domain ≃ₜ* (C.conj g h).domain :=
  C.domainConj g

omit [LocallyCompactSpace G] in
@[simp] theorem conjEquiv_apply (n : C.domain) :
    (C.conjEquiv g h n : G) = g * n * g⁻¹ :=
  rfl

omit [LocallyCompactSpace G] in
@[simp] theorem conj_long : (C.conj g h).long = g * C.long * g⁻¹ :=
  rfl

omit [LocallyCompactSpace G] in
theorem measurePreserving_conjEquiv :
    MeasurePreserving (C.conjEquiv g h) C.μ (C.conj g h).μ :=
  (C.domainConj g).continuous.measurable.measurePreserving C.μ

omit [LocallyCompactSpace G] in
/-- The geometric data of the conjugate cell, in the form of the corresponding hypotheses of
`Tempered.OuterJacquetTestStatement` and conditions of `Tempered.OuterEquationData`: the
representative is `g * C.long * g⁻¹`, `conjEquiv` is conjugation by `g`, and it carries the Haar
measure of `C` to that of the conjugate cell. -/
theorem conj_data :
    (C.conj g h).long = g * C.long * g⁻¹ ∧
      (∀ n : C.domain, (C.conjEquiv g h n : G) = g * (n : G) * g⁻¹) ∧
      MeasurePreserving (C.conjEquiv g h) C.μ (C.conj g h).μ :=
  ⟨rfl, fun _ => rfl, C.measurePreserving_conjEquiv g h⟩

/-- At a conjugate section, the Jacquet integrand of the conjugate cell composed with conjugation
is the Jacquet integrand of `C`, if conjugation by `g` preserves `χ` on the domain of `C`. -/
theorem conj_integrand (χ : U →* ℂˣ)
    (hχ : ∀ (n : G) (hn : n ∈ C.domain), χ ⟨g * n * g⁻¹, h n hn⟩ = χ ⟨n, C.le hn⟩)
    (D : Parabolic G) (π : Representation ℂ D.M V) (ω : Module.Dual ℂ V) (f : D.sections π)
    (n : C.domain) :
    (C.conj g h).integrand χ (D.conj g) ((D.conjugator g).toLift.act π) ω
        (D.conjSection g π f) (C.conjEquiv g h n) = C.integrand χ D π ω f n := by
  unfold integrand
  have e1 : (D.conj g).eval ((D.conjugator g).toLift.act π) (D.conjSection g π f)
      ((C.conj g h).long⁻¹ * (C.conjEquiv g h n : G)) = D.eval π f (C.long⁻¹ * n) := by
    rw [Parabolic.conjSection_eval, conj_long, conjEquiv_apply]
    congr 1
    group
  have e2 : χ (Subgroup.inclusion (C.conj g h).le (C.conjEquiv g h n)) =
      χ (Subgroup.inclusion C.le n) :=
    hχ n n.property
  rw [e1, e2]

variable {C g h} {χ : U →* ℂˣ} {D : Parabolic G} {K : Subgroup G}
  {π : ℂ → Representation ℂ D.M V} {ω : Module.Dual ℂ V}
  {Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))} {S A : Set ℂ}

/-- Continuation of the Jacquet integral passes to the conjugate cell and parabolic, on the line
`z ↦ (D.conjugator g).act (π z)`, for the conjugate compact open subgroup and the conjugate
functionals. -/
theorem Continues.conj
    (hχ : ∀ (n : G) (hn : n ∈ C.domain), χ ⟨g * n * g⁻¹, h n hn⟩ = χ ⟨n, C.le hn⟩)
    (hg : Outer.Preserves g⁻¹ U χ) (hc : C.Continues χ D K π ω Ω S A) :
    (C.conj g h).Continues χ (D.conj g) (conjugateSubgroup g K)
      (fun z => (D.conjugator g).toLift.act (π z)) ω
      (fun z => D.conjFunctional g hg (Ω z)) S A where
  compact := conjugateSubgroup_isCompact g hc.compact
  isOpen := conjugateSubgroup_isOpen g hc.isOpen
  iwasawa x := by
    obtain ⟨p, k, hpk⟩ := hc.iwasawa (g⁻¹ * x * g)
    refine ⟨⟨g * p * g⁻¹, (conj_mem_conjugateSubgroup g D.P p).mpr p.property⟩,
      ⟨g * k * g⁻¹, (conj_mem_conjugateSubgroup g K k).mpr k.property⟩, ?_⟩
    change x = g * p * g⁻¹ * (g * k * g⁻¹)
    rw [show x = g * (g⁻¹ * x * g) * g⁻¹ by group, hpk]
    group
  lifts f₀ := by
    obtain ⟨f, hf, hf0⟩ := hc.lifts (D.conjSectionInv g (π 0) f₀)
    refine ⟨fun z => D.conjSection g (π z) (f z), ?_, ?_⟩
    · intro z k hk
      rw [Parabolic.conjSection_eval, Parabolic.conjSection_eval]
      exact hf z _ ((mem_conjugateSubgroup g K k).mp hk)
    · change D.conjSection g (π 0) (f 0) = f₀
      rw [hf0, Parabolic.conjSection_conjSectionInv]
  zero := hc.zero
  connected := hc.connected
  openSet := hc.openSet
  region := hc.region
  openRegion := hc.openRegion
  nonempty := hc.nonempty
  integral z hz f' := by
    have hi := hc.integral z hz (D.conjSectionInv g (π z) f')
    have key : ∀ n : C.domain,
        (C.conj g h).integrand χ (D.conj g) ((D.conjugator g).toLift.act (π z)) ω f'
          (C.conjEquiv g h n) = C.integrand χ D (π z) ω (D.conjSectionInv g (π z) f') n := by
      intro n
      have e := C.conj_integrand g h χ hχ D (π z) ω (D.conjSectionInv g (π z) f') n
      rw [Parabolic.conjSection_conjSectionInv] at e
      exact e
    have hq := C.measurePreserving_conjEquiv g h
    have hemb : MeasurableEmbedding (C.conjEquiv g h) :=
      (C.conjEquiv g h).toHomeomorph.measurableEmbedding
    refine ⟨(hq.integrable_comp_emb hemb).mp ?_, ?_⟩
    · rw [show (C.conj g h).integrand χ (D.conj g) ((D.conjugator g).toLift.act (π z)) ω f' ∘
          (C.conjEquiv g h) = C.integrand χ D (π z) ω (D.conjSectionInv g (π z) f') from
        funext key]
      exact hi.1
    · rw [← hq.integral_comp hemb]
      simp only [key]
      exact hi.2
  analytic f' hf' := by
    have hflat : Flat D K π (fun z => D.conjSectionInv g (π z) (f' z)) := by
      intro z k hk
      rw [Parabolic.conjSectionInv_eval, Parabolic.conjSectionInv_eval]
      exact hf' z _ ((conj_mem_conjugateSubgroup g K k).mpr hk)
    exact hc.analytic _ hflat

end JacquetCell

end Cell

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining Aubert.General

universe u x

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
  {X : Type x} [AddCommGroup X] [Module ℂ X]

/-- A value at zero of a continued Jacquet integral passes to the conjugate cell and parabolic,
if `g` and `g⁻¹` preserve `U` and `χ`. The conjugate value takes the value `Λ f` at the conjugate
section `(D.conjugator g).left τ (D.ind τ g f)` of every section `f`. -/
theorem JacquetValue.conj {U : Subgroup G} {C : JacquetCell U} {χ : U →* ℂˣ} {D : Parabolic G}
    {τ : Representation ℂ D.M X} {ω : Module.Dual ℂ X} {Λ : Whittaker.functionals U χ (D.ind τ)}
    (g : G) (hU : Outer.Preserves g U χ) (hU' : Outer.Preserves g⁻¹ U χ)
    (hΛ : JacquetValue C χ D τ ω Λ) :
    JacquetValue (C.conj g fun _ hn => hU.conj_mem (C.le hn)) χ (D.conj g)
      ((D.conjugator g).toLift.act τ) ω (D.conjFunctional g hU' Λ) := by
  obtain ⟨L, π, Ω, S, A, hL, hc, hπ, hΩ⟩ := hΛ
  subst hπ
  have hΩ' : Ω 0 = Λ := eq_of_heq hΩ
  subst hΩ'
  refine ⟨conjugateSubgroup g L, fun z => (D.conjugator g).toLift.act (π z),
    fun z => D.conjFunctional g hU' (Ω z), S, A,
    (conj_mem_conjugateSubgroup g L C.long).mpr hL, ?_, rfl, HEq.rfl⟩
  exact hc.conj (fun _ hn => hU.conj_character (C.le hn)) hU'

end Langlands.Endoscopy.Tempered
