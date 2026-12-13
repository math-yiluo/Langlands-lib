import Langlands.BaseChange.Unitary.UnramifiedCompactSections
import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining

/-! # Finite Laurent rows from compact restrictions -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- A finite sum of evaluations of unramified characters at actual torus points. -/
def Laurent (P : B.UnramifiedCharacter → ℂ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → B.borel.M),
    ∀ χ, P χ = ∑ j, a j * (χ.toMonoidHom (t j) : ℂ)

namespace Laurent

variable {P Q : B.UnramifiedCharacter → ℂ}

theorem of_sum {ι : Type*} [Fintype ι] (a : ι → ℂ) (t : ι → B.borel.M) :
    Laurent fun χ : B.UnramifiedCharacter => ∑ j, a j * (χ.toMonoidHom (t j) : ℂ) := by
  let e := Fintype.equivFin ι
  refine ⟨_, a ∘ e.symm, t ∘ e.symm, fun χ => ?_⟩
  exact Fintype.sum_equiv e _ _ fun j => by simp

theorem mono (a : ℂ) (t : B.borel.M) : Laurent fun χ : B.UnramifiedCharacter =>
    a * (χ.toMonoidHom t : ℂ) := by
  exact ⟨1, fun _ => a, fun _ => t, fun χ => by simp⟩

theorem const (a : ℂ) : Laurent fun _ : B.UnramifiedCharacter => a := by
  simpa using mono (B := B) a 1

theorem character (t : B.borel.M) : Laurent fun χ : B.UnramifiedCharacter =>
    (χ.toMonoidHom t : ℂ) := by
  simpa using mono (B := B) 1 t

theorem add (h : Laurent P) (h' : Laurent Q) : Laurent fun χ => P χ + Q χ := by
  obtain ⟨m, a, t, hp⟩ := h
  obtain ⟨n, b, s, hq⟩ := h'
  have he : (fun χ => P χ + Q χ) = fun χ => ∑ j : Fin m ⊕ Fin n,
      Sum.elim a b j * (χ.toMonoidHom (Sum.elim t s j) : ℂ) := by
    funext χ; rw [hp, hq, Fintype.sum_sum_type]; rfl
  rw [he]
  exact of_sum _ _

theorem mul (h : Laurent P) (h' : Laurent Q) : Laurent fun χ => P χ * Q χ := by
  obtain ⟨m, a, t, hp⟩ := h
  obtain ⟨n, b, s, hq⟩ := h'
  have he : (fun χ => P χ * Q χ) = fun χ => ∑ j : Fin m × Fin n,
      a j.1 * b j.2 * (χ.toMonoidHom (t j.1 * s j.2) : ℂ) := by
    funext χ
    rw [hp, hq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, Units.val_mul]; ring
  rw [he]
  exact of_sum (fun j : Fin m × Fin n => a j.1 * b j.2) (fun j => t j.1 * s j.2)

theorem sub (h : Laurent P) (h' : Laurent Q) : Laurent fun χ => P χ - Q χ := by
  simpa only [neg_one_mul, sub_eq_add_neg] using h.add ((const (-1)).mul h')

theorem sum {ι : Type*} (s : Finset ι) {p : ι → B.UnramifiedCharacter → ℂ}
    (h : ∀ i, Laurent (p i)) : Laurent fun χ => ∑ i ∈ s, p i χ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (B := B) 0
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

end Laurent

variable [IsTopologicalGroup G] [LocallyCompactSpace G]

namespace LaurentRows

/-- Linear evaluation in the compact picture. -/
def ev (χ : B.UnramifiedCharacter) (x : B.level.subgroup) : B.principalSeries χ →ₗ[ℂ] ℂ where
  toFun f := B.eval χ f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

abbrev Forms (B : BorelData G) := ∀ χ : B.UnramifiedCharacter, B.principalSeries χ →ₗ[ℂ] ℂ

/-- Laurent variation on all sections constant in the compact picture. -/
def FlatLaurent (L : Forms B) : Prop :=
  ∀ F : B.level.subgroup → ℂ, ∀ f : ∀ χ, B.principalSeries χ,
    (∀ χ x, ev χ x (f χ) = F x) → Laurent fun χ => L χ (f χ)

/-- On the compact picture the values are constant on the right cosets of the given level. -/
def Invariant (J : OpenSubgroup G) (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) : Prop :=
  ∀ x y : B.level.subgroup, (x : G)⁻¹ * y ∈ J → ev χ x f = ev χ y f

/-- A uniform row on sections invariant on the compact picture. -/
def HasRow (J : OpenSubgroup G) (L : Forms B) : Prop :=
  ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → B.borel.M) (x : Fin m → B.level.subgroup),
    ∀ χ f, Invariant J χ f → L χ f = ∑ j, a j * (χ.toMonoidHom (t j) : ℂ) * ev χ (x j) f

variable {J : OpenSubgroup G} {L L' : Forms B}

theorem HasRow.add (h : HasRow J L) (h' : HasRow J L') : HasRow J (fun χ => L χ + L' χ) := by
  obtain ⟨m, a, t, x, hl⟩ := h
  obtain ⟨n, b, s, y, hr⟩ := h'
  let e := (Fintype.equivFin (Fin m ⊕ Fin n)).symm
  refine ⟨_, Sum.elim a b ∘ e, Sum.elim t s ∘ e, Sum.elim x y ∘ e, fun χ f hf => ?_⟩
  rw [LinearMap.add_apply, hl χ f hf, hr χ f hf]
  symm
  refine (Fintype.sum_equiv e _ (fun j => Sum.elim a b j *
    (χ.toMonoidHom (Sum.elim t s j) : ℂ) * ev χ (Sum.elim x y j) f) (fun _ => rfl)).trans ?_
  rw [Fintype.sum_sum_type]; rfl

theorem HasRow.single (x : B.level.subgroup) {p : B.UnramifiedCharacter → ℂ}
    (hp : Laurent p) : HasRow J (fun χ => p χ • ev χ x) := by
  obtain ⟨m, a, t, h⟩ := hp
  refine ⟨m, a, t, fun _ => x, fun χ f _ => ?_⟩
  rw [LinearMap.smul_apply, smul_eq_mul, h, Finset.sum_mul]

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {M : RationalBorelModel k B}

/-- Eliminate one sample at a time. If the last sample contributes independently,
a section supported at it on the finite sample set gives the pivot at every character. -/
private theorem of_samples (M : RationalBorelModel k B) (hB : B.IsIwasawa)
    (S : Finset B.level.subgroup) (h : FlatLaurent L)
    (hs : ∀ χ f, Invariant J χ f → (∀ y ∈ S, ev χ y f = 0) → L χ f = 0) :
    HasRow J L := by
  classical
  induction S using Finset.induction_on generalizing L with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun χ f hf => ?_⟩
    rw [hs χ f hf (by simp)]; simp
  | @insert x S hx ih =>
    by_cases h0 : ∀ χ f, Invariant J χ f → (∀ y ∈ S, ev χ y f = 0) → ev χ x f = 0
    · exact ih h fun χ f hf hz => hs χ f hf (by
        simp only [Finset.forall_mem_insert]; exact ⟨h0 χ f hf hz, hz⟩)
    push Not at h0
    obtain ⟨ψ, g, hg, hz, hne⟩ := h0
    choose u hu using CompactSections.extend M hB g
    let F (y : B.level.subgroup) := ev ψ y g
    have he (χ : B.UnramifiedCharacter) (y : B.level.subgroup) : ev χ y (u χ) = F y := hu χ y
    let p (χ : B.UnramifiedCharacter) := (F x)⁻¹ * L χ (u χ)
    have hp : Laurent p := (Laurent.const _).mul (h F u he)
    let L₀ : Forms B := fun χ => L χ - p χ • ev χ x
    have hp₀ : FlatLaurent L₀ := by
      intro A f hf
      simp only [L₀, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hf]
      exact (h A f hf).sub (hp.mul (Laurent.const _))
    have hrow : HasRow J L₀ := by
      apply ih hp₀
      intro χ f hf hfz
      let a := ev χ x f * (F x)⁻¹
      have he' (y : B.level.subgroup) : ev χ y (f - a • u χ) = ev χ y f - a * F y := by
        rw [map_sub, map_smul, smul_eq_mul, he]
      have hi : Invariant J χ (f - a • u χ) := by
        intro y z hyz
        rw [he', he', hf y z hyz, show F y = F z from hg y z hyz]
      have hvan : L χ (f - a • u χ) = 0 := by
        apply hs χ _ hi
        rw [Finset.forall_mem_insert]
        constructor
        · rw [he', show a * F x = ev χ x f from inv_mul_cancel_right₀ (show F x ≠ 0 from hne) _]
          exact sub_self _
        · intro y hy
          rw [he', hfz y hy, show F y = 0 from hz y hy, mul_zero, sub_zero]
      rw [map_sub, map_smul, smul_eq_mul] at hvan
      simp only [L₀, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, p]
      rw [sub_eq_zero.mp hvan]
      unfold a; ring
    have hrec : L = (fun χ => L₀ χ + p χ • ev χ x) := by
      funext χ; exact (sub_add_cancel _ _).symm
    rw [hrec]
    exact hrow.add (HasRow.single x hp)

/-- Uniform finite rows follow from Laurent variation on constant compact restrictions. -/
theorem FlatLaurent.row (h : FlatLaurent L) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hB : B.IsIwasawa) (J : OpenSubgroup G) : HasRow J L := by
  let C := fun x : B.level.subgroup => {y : G | (x : G)⁻¹ * y ∈ J}
  have ho : ∀ x, IsOpen (C x) := fun x =>
    J.isOpen.preimage (continuous_const.mul continuous_id)
  have hc : (B.level.subgroup : Set G) ⊆ ⋃ x, C x := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, show y⁻¹ * y ∈ J by simp⟩
  obtain ⟨S, hS⟩ := B.level.isCompact.elim_finite_subcover C ho hc
  apply of_samples M hB S h
  intro χ f hf hz
  have hzero : f = 0 := by
    apply principalSeries_eq_of_eval_level hI
    intro y
    obtain ⟨x, hx, hy⟩ := Set.mem_iUnion₂.mp (hS y.property)
    exact (hf x y hy).symm.trans (hz x hx)
  rw [hzero, map_zero]

theorem invariant_of_fixed {χ : B.UnramifiedCharacter} {f : B.principalSeries χ}
    (hf : f ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup) :
    Invariant J χ f := by
  intro x y hxy
  have he := congrArg (ev χ x) (hf ⟨(x : G)⁻¹ * y, hxy⟩)
  change B.eval χ f ((x : G) * ((x : G)⁻¹ * y)) = ev χ x f at he
  rw [mul_inv_cancel_left] at he
  exact he.symm

/-- Apply a row to a section with a common level and Laurent values. -/
theorem HasRow.apply (h : HasRow J L) (f : ∀ χ, B.principalSeries χ)
    (hf : ∀ χ, Invariant J χ (f χ)) (hp : ∀ x, Laurent fun χ => ev χ x (f χ)) :
    Laurent fun χ => L χ (f χ) := by
  obtain ⟨m, a, t, x, he⟩ := h
  simp_rw [fun χ => he χ _ (hf χ)]
  exact Laurent.sum Finset.univ (p := fun j χ => a j * (χ.toMonoidHom (t j) : ℂ) *
    ev χ (x j) (f χ)) fun j => (Laurent.mono _ _).mul (hp _)

/-- Left covariance expressed using the scalar spherical character. -/
theorem eval_left (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (p : B.borel.P) (g : G) : B.eval χ f ((p : G) * g) =
      (B.borel.halfModulus (B.borel.projection p) : ℂ) *
        (χ.toMonoidHom (B.borel.projection p) : ℂ) * B.eval χ f g := by
  have h := B.trivialRadical.normalizedInductionFunctor_covariant_P
    χ.smoothCharacter.toSmoothRep f p g
  refine h.trans ?_
  change (1 * (B.borel.halfModulus (B.borel.projection p) : ℂ)) *
    ((χ.toMonoidHom (B.borel.projection p) : ℂ) * B.eval χ f g) = _
  rw [one_mul, mul_assoc]

/-- Right translation of the input preserves Laurent variation. -/
theorem FlatLaurent.translate (h : FlatLaurent L) (hI : UnramifiedBorelIwasawaDecomposition M)
    (hB : B.IsIwasawa) (g : G) :
    FlatLaurent (fun χ => (L χ).comp ((B.principalSeries χ).representation g)) := by
  intro F f hf
  let ψ : B.UnramifiedCharacter := ⟨1, fun _ _ => rfl⟩
  obtain ⟨J, hJ⟩ := CompactSections.commonLevel hI (f ψ)
  let J' := J.comap (MulAut.conj g⁻¹).toMonoidHom (by
    change Continuous fun x => g⁻¹ * x * g⁻¹⁻¹; fun_prop)
  apply (h.row hI hB J').apply (fun χ => (B.principalSeries χ).representation g (f χ))
  · intro χ x y hxy
    have hj : (↑x * g)⁻¹ * (↑y * g) ∈ J := by
      change g⁻¹ * ((x : G)⁻¹ * y) * g⁻¹⁻¹ ∈ J at hxy
      simpa only [mul_inv_rev, inv_inv, mul_assoc] using hxy
    have he := hJ χ (f χ) (fun κ => (hf χ κ).trans (hf ψ κ).symm)
    exact invariant_eval he hj
  · intro x
    change Laurent (fun χ => B.eval χ (f χ) ((x : G) * g))
    obtain ⟨p, hp, y, hy, he⟩ := hI ((x : G) * g)
    have he' (χ) : B.eval χ (f χ) ((x : G) * g) =
        (B.borel.halfModulus (B.borel.projection ⟨p, hp⟩) : ℂ) *
          (χ.toMonoidHom (B.borel.projection ⟨p, hp⟩) : ℂ) * F ⟨y, hy⟩ := by
      rw [← he]
      exact (eval_left χ (f χ) ⟨p, hp⟩ y).trans
        (congrArg (fun z => _ * z) (hf χ ⟨y, hy⟩))
    simp_rw [he']
    exact (Laurent.mono _ _).mul (Laurent.const _)
where
  invariant_eval {χ : B.UnramifiedCharacter} {v : B.principalSeries χ} {J : OpenSubgroup G}
      (hv : v ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup)
      {x y : G} (hxy : x⁻¹ * y ∈ J) : B.eval χ v x = B.eval χ v y := by
    have he := congrArg (fun f => B.eval χ f x) (hv ⟨x⁻¹ * y, hxy⟩)
    change B.eval χ v (x * (x⁻¹ * y)) = _ at he
    rw [mul_inv_cancel_left] at he
    exact he.symm

end LaurentRows

namespace Laurent

open Filter _root_.Topology

omit [IsTopologicalGroup G] [LocallyCompactSpace G]

variable {T : TorusCoordinates B} {P Q : B.UnramifiedCharacter → ℂ}

private theorem analytic (h : Laurent P) (χ : B.UnramifiedCharacter) (ν : T.Lattice →+ ℝ) :
    AnalyticOnNhd ℝ (fun r => P (T.radialTwist χ ν r)) Set.univ := by
  obtain ⟨m, a, t, hp⟩ := h
  intro r _
  simp_rw [hp]
  rw [show (fun s => ∑ i, a i * ((T.radialTwist χ ν s).toMonoidHom (t i) : ℂ)) =
    ∑ i, fun s => a i * ((T.radialTwist χ ν s).toMonoidHom (t i) : ℂ) by ext; simp]
  apply Finset.analyticAt_sum
  intro i _
  let b := ν (T.valuation (t i)).toAdd
  have hlin : AnalyticAt ℝ (fun s : ℝ => -s * b) r := by fun_prop
  change AnalyticAt ℝ (fun s => a i * ((χ.toMonoidHom (t i) : ℂ) *
    (Real.exp (-s * b) : ℂ))) r
  exact analyticAt_const.mul (analyticAt_const.mul ((Complex.ofRealCLM.analyticAt _).comp
    (analyticAt_rexp.comp hlin)))

private theorem twist_zero (h : Laurent P) (χ : B.UnramifiedCharacter) (ν : T.Lattice →+ ℝ) :
    P (T.radialTwist χ ν 0) = P χ := by
  obtain ⟨m, a, t, hp⟩ := h
  rw [hp, hp χ]
  refine Finset.sum_congr rfl fun i _ => ?_
  change a i * ((χ.toMonoidHom (t i) : ℂ) * (Real.exp (-0 * ν (T.valuation (t i)).toAdd) : ℂ)) = _
  simp

/-- A Laurent identity on the simple convergence cone holds on every character. -/
theorem extend {R : RootData T} (i : Fin R.count) (h : Laurent P) (h' : Laurent Q)
    (he : ∀ χ, ‖R.z χ i‖ < 1 → P χ = Q χ) (χ : B.UnramifiedCharacter) : P χ = Q χ := by
  let ν : T.Lattice →+ ℝ := (Int.castAddHom ℝ).comp (R.root i)
  have hν : ν (R.coroot i) = 2 := by simp [ν, R.coroot_pairing]
  let c := Real.log ‖R.z χ i‖ / 2
  have hp : 0 < ‖R.z χ i‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hev : (fun r => P (T.radialTwist χ ν r)) =ᶠ[𝓝 (c + 1)]
      (fun r => Q (T.radialTwist χ ν r)) := by
    filter_upwards [lt_mem_nhds (show c < c + 1 by linarith)] with r hr
    apply he
    change ‖R.z χ i * (Real.exp (-r * ν (T.valuation (T.atUniformizer (R.coroot i))).toAdd) : ℂ)‖ < 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
      TorusCoordinates.atUniformizer, T.valuation_uniformizer, toAdd_ofAdd, hν,
      neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), ← Real.log_lt_iff_lt_exp hp]
    unfold c at hr; linarith
  have e := congrFun ((h.analytic χ ν).eq_of_eventuallyEq (h'.analytic χ ν) hev) 0
  exact (h.twist_zero χ ν).symm.trans (e.trans (h'.twist_zero χ ν))

end Laurent

end Langlands.BaseChange.Unitary.PrincipalSeries
