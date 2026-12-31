import Langlands.Stabilization.Descent.DescentRatio

/-! # From the perturbed quotient to the transfer sum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open DescentParameters DescentRatio Filter _root_.Topology

universe u

private theorem imp_limit {X Q : Type u} [CommGroup Q] [TopologicalSpace Q]
    {l : Filter X} {c : Q →ₜ* ℂˣ} (d : Imp l c) (q : Q) :
    Tendsto (d.value q) l (𝓝 (c q)⁻¹) := by
  have h : Tendsto (fun x => d.character (d.perturb x)) l (𝓝 1) := by
    have hc : Continuous (fun y => d.character y) := d.character.continuous
    simpa only [Function.comp_def, map_one] using (hc.tendsto 1).comp d.small
  unfold Imp.value
  simpa only [map_mul, d.evaluates, d.compatible, one_mul] using
    (h.mul (tendsto_const_nhds (x := c q))).inv

private theorem quotient_limit (hroot : DescentRootsStatement.{u})
    {Q : Type u} [CommGroup Q] [TopologicalSpace Q] {q : Q} {c c' : Q →ₜ* ℂˣ}
    {δ δ' : ℂˣ} (D : Comparison q c c' δ δ') : δ' / δ = (c' q)⁻¹ / (c q)⁻¹ := by
  have : D.l.NeBot := D.nontrivial
  have ha := tendsto_finsetProd (a := fun _ : D.V => (1 : ℂˣ))
      (f := fun v x => D.normalized v x / D.normalized' v x) D.outside (by
        intro v hv
        apply tendsto_const_nhds.congr'
        filter_upwards [D.match_outside v hv] with x hx
        rw [hx, div_self'])
  have hr := ((hroot D.l).2 D.roots).2
  have ht := (hr.mul ((imp_limit D.d' q).div' (imp_limit D.d q))).mul ha
  rw [Finset.prod_const_one, one_mul, mul_one] at ht
  exact tendsto_nhds_unique D.limit (ht.congr' (D.factors.mono fun _ hx => hx.symm))

private theorem fibre_translate {P S A W : Type u} [CommGroup P] [CommGroup S] [CommGroup A]
    {p₁ : P →* S} {p₂ : P →* A} {X : W → Type u} [∀ w, CommGroup (X w)]
    {r : ∀ w, P →* X w} {Z : ∀ w, Subgroup (X w)} {s : S} {a : A}
    (z : ↥(fibre p₁ p₂ r Z s a)) :
    ∃ E : homogeneous p₁ p₂ r Z ≃ ↥(fibre p₁ p₂ r Z s a), ∀ p, (E p).val = p.val * z.val := by
  have hom (p : P) : p ∈ homogeneous p₁ p₂ r Z ↔
      (p₁ p = 1 ∧ p₂ p = 1) ∧ ∀ w, r w p ∈ Z w := by
    simp only [homogeneous, Subgroup.mem_inf, MonoidHom.mem_ker, Subgroup.mem_iInf,
      Subgroup.mem_comap]
  obtain ⟨hz₁, hz₂, hz⟩ := z.property
  refine ⟨{ toFun := fun p => ⟨p.val * z.val, ?_⟩
            invFun := fun y => ⟨y.val / z.val, ?_⟩
            left_inv := fun p => Subtype.ext (mul_div_cancel_right _ _)
            right_inv := fun y => Subtype.ext (div_mul_cancel _ _) }, fun _ => rfl⟩
  · obtain ⟨⟨h₁, h₂⟩, hp⟩ := (hom _).mp p.property
    exact ⟨by rw [map_mul, h₁, one_mul, hz₁], by rw [map_mul, h₂, one_mul, hz₂],
      fun w => by rw [map_mul]; exact (Z w).mul_mem (hp w) (hz w)⟩
  · obtain ⟨hy₁, hy₂, hy⟩ := y.property
    exact (hom _).mpr ⟨⟨by rw [map_div, hy₁, hz₁, div_self'],
      by rw [map_div, hy₂, hz₂, div_self']⟩,
      fun w => by rw [map_div]; exact (Z w).div_mem (hy w) (hz w)⟩

/-- A nonzero sum of inverse values forces the character to be trivial. -/
private theorem sum_detects {H : Type u} [CommGroup H] [Fintype H] (χ : H →* ℂˣ)
    (h : ∑ x, (↑((χ x)⁻¹) : ℂ) ≠ 0) (y : H) : χ y = 1 := by
  apply inv_eq_one.mp
  apply Units.ext
  apply mul_right_cancel₀ h
  rw [Units.val_one, one_mul, Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft y)
  intro x
  change _ = (↑((χ (y * x))⁻¹) : ℂ)
  rw [map_mul, mul_inv, Units.val_mul]

/-- MW VII.6.9 up to the rational realization problem in (7). -/
theorem descentRatio : DescentRatioStatement.{u} := by
  intro hroot P S A W Q J _ _ _ _ _ _ p₁ p₂ X _ r Z s a e _ dual Q₀ q δ hQ hD P₀ Δ
  let χ : P₀ →* ℂˣ :=
    { toFun := fun p => dual p.val q
      map_one' := by change dual 1 q = 1; rw [map_one]; rfl
      map_mul' := fun x y => by change dual (x.val * y.val) q = _; rw [map_mul]; rfl }
  have he (j : J) : ∃ E : P₀ ≃ J, ∀ p, (e (E p)).val = p.val * (e j).val ∧
      δ (E p) / δ j = (χ p)⁻¹ := by
    obtain ⟨T, hT⟩ := fibre_translate (e j)
    let E := T.trans e.symm
    refine ⟨E, fun p => ?_⟩
    have h : (e (E p)).val = p.val * (e j).val := by
      simpa only [E, Equiv.trans_apply, Equiv.apply_symm_apply] using hT p
    refine ⟨h, ?_⟩
    obtain ⟨D⟩ := hD j (E p)
    rw [quotient_limit hroot D, h, map_mul]
    change (χ p * dual (e j).val q)⁻¹ / (dual (e j).val q)⁻¹ = _
    rw [mul_inv, mul_div_cancel_right]
  have hs (j : J) : Δ = (δ j : ℂ) * ∑ p, (↑((χ p)⁻¹) : ℂ) := by
    obtain ⟨E, h⟩ := he j
    unfold Δ
    rw [← E.sum_comp (fun k => (δ k : ℂ)), mul_comm, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro p _
    rw [div_eq_iff_eq_mul.mp (h p).2, Units.val_mul]
  have hc (j : J) (hq : q ∈ Q₀) : Δ = (δ j : ℂ) * Nat.card P₀ := by
    have h (p : P₀) : χ p = 1 := (hQ q).mp hq p.val p.property
    rw [hs j]
    simp [h, Nat.card_eq_fintype_card]
  refine ⟨fun j => ⟨he j, hs j, hc j⟩, ?_⟩
  constructor
  · intro hn
    rcases isEmpty_or_nonempty J with hj | hj
    · exact False.elim (hn (by simp [Δ]))
    obtain ⟨j⟩ := hj
    refine ⟨⟨j⟩, (hQ q).mpr (fun p hp => sum_detects χ ?_ ⟨p, hp⟩)⟩
    intro h
    exact hn (by rw [hs j, h, mul_zero])
  · rintro ⟨⟨j⟩, hq⟩
    rw [hc j hq]
    exact mul_ne_zero (δ j).ne_zero (by exact_mod_cast (Nat.card_pos (α := P₀)).ne')

end Langlands.Stabilization.Descent
