import Langlands.Endoscopy.TransferFactor.GlobalTwistedStatement

/-! # Proof of the twisted product formula -/

noncomputable section
open Langlands.Global
namespace Langlands.Endoscopy.TransferFactor.Global.Twisted
open Principal TwistedTransferFactor

universe u w

section FiniteProducts
variable {ι : Type*} {f g : ι → ℂˣ} {a b : ℂˣ}

private theorem mul_prod (hf : HasFiniteProduct f a) (hg : HasFiniteProduct g b) :
    HasFiniteProduct (fun i => f i * g i) (a * b) :=
  ⟨hf.1.mul hg.1, (finprod_mul_distrib hf.1 hg.1).trans (congrArg₂ (· * ·) hf.2 hg.2)⟩

private theorem div_prod (hf : HasFiniteProduct f a) (hg : HasFiniteProduct g b) :
    HasFiniteProduct (fun i => f i / g i) (a / b) :=
  ⟨hf.1.div hg.1, (finprod_div_distrib hf.1 hg.1).trans (congrArg₂ (· / ·) hf.2 hg.2)⟩

private theorem inv_prod (hf : HasFiniteProduct f a) :
    HasFiniteProduct (fun i => (f i)⁻¹) a⁻¹ :=
  ⟨hf.1.fun_inv, (finprod_inv_distrib f).trans (congrArg Inv.inv hf.2)⟩

private theorem prod_one {J : Type} (f : J → ι → ℂˣ) (hf : ∀ j, HasFiniteProduct (f j) 1)
    (s : Finset J) : HasFiniteProduct (fun i => ∏ j ∈ s, f j i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HasFiniteProduct, Function.HasFiniteMulSupport]
  | @insert j s hj ih => simpa only [Finset.prod_insert hj, one_mul] using mul_prod (hf j) ih

end FiniteProducts

section Pairing
variable {F : Type} [Field F] [NumberField F] {Γ W : Type} [Group Γ] [Group W]

private theorem local_pairings {c : Classes Γ W} {f : Places F → ℂˣ} (l : Lift c f)
    (h : l.loc.Compatible) : HasFiniteProduct f c.value := by
  have hp := h l.z c.k l.hz c.hk
  rw [l.projects, ← funext l.components] at hp
  exact hp

private theorem trivial_pairing (a : Classes Γ W) (h : a.z = 1) : a.value = 1 := by
  have hz : a.z * a.z = a.z := by rw [h, mul_one]
  have e := a.P.pairing.mul_left a.z a.z a.k a.hz a.hz (hz.symm ▸ a.hz) a.hk
  rw [hz] at e
  exact mul_left_cancel (e.symm.trans (mul_one _).symm)

private theorem pull_pairing {P : Duality Γ W} (a : Classes Γ W) (i : Adjoint a.P P)
    (k : (W → P.C) × P.D) (hk : P.dual.IsCycle k)
    (h : ∃ u, i.alg.push k = a.k * a.P.dual.boundary u) :
    P.pairing.pair (i.geo.push a.z) k = a.value := by
  obtain ⟨u, hu⟩ := h
  rw [← i.natural _ _ a.hz hk, hu]
  exact a.P.pairing.change_right _ _ _ a.hz a.hk (hu ▸ i.alg.cycle hk)

private theorem comparison_value {a b c : Classes Γ W} (r : Comparison a b c) :
    c.value = a.value / b.value := by
  let k := r.quotient.alg.push c.k
  have hk := r.quotient.alg.cycle c.hk
  have ha := pull_pairing a r.left k hk r.dualLeft
  have hb := pull_pairing b r.right k hk r.dualRight
  have hm := r.middle.pairing.mul_left _ _ _ r.cycle (r.right.geo.cycle b.hz)
    (by rw [div_mul_cancel]; exact r.left.geo.cycle a.hz) hk
  rw [div_mul_cancel, ha, hb] at hm
  obtain ⟨u, hu⟩ := r.geometric
  unfold Classes.value
  rw [hu, c.P.pairing.change_left _ _ u (r.quotient.geo.cycle r.cycle) c.hk (hu ▸ c.hz),
    ← r.quotient.natural _ _ r.cycle c.hk]
  exact eq_div_iff_mul_eq'.mpr hm.symm

end Pairing

variable {F : Type} [Field F] [NumberField F] {X : Type u} {W : Type} [Group W]
  {L : Family.{u,w} F X}

private theorem splitting_product (a : Reference L W) (h : a.splitLift.loc.Compatible) :
    HasFiniteProduct (fun v => (L.values v).I a.x) 1 := by
  rw [← trivial_pairing a.splitting a.trivial]
  exact local_pairings a.splitLift h

private theorem root_product (a : Reference L W) :
    HasFiniteProduct (fun v => (L.values v).II a.x) 1 := by
  rw [funext a.roots]
  apply prod_one (fun i => (a.orbit i).value)
  intro i
  have e := (a.orbit i).decomposition (diagonalUnits _ (a.orbit i).argument)
  rw [ideleClassMap_diagonalUnits, map_one] at e
  exact e

private theorem third_product (a b : Reference L W) (r : Relative L a b) (h : r.lift.loc.Compatible) :
    HasFiniteProduct (fun v => (L.values v).III a.x b.x) (a.obs.value / b.obs.value) := by
  rw [← comparison_value r.comparison]
  exact local_pairings r.lift h

private theorem det_product (d : Fˣ) : HasFiniteProduct (detAbs d) 1 := by
  classical
  let e : FinitePlace F ≃ NumberField.FinitePlace F :=
    NumberField.FinitePlace.equivHeightOneSpectrum.symm
  have hfin : (fun v : FinitePlace F => e v (d : F)).HasFiniteMulSupport :=
    (NumberField.FinitePlace.hasFiniteMulSupport d.ne_zero).preimage e.injective.injOn
  let S := (Finset.univ : Finset (InfinitePlace F)).disjSum hfin.toFinset
  have hs : Function.mulSupport (detAbs d) ⊆ (S : Set (Places F)) := by
    rintro (v|v) hv
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (hfin.mem_toFinset.mpr hv)
  refine ⟨S.finite_toSet.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_disjSum]
  change (∏ v : InfinitePlace F, v (d : F) ^ v.mult) *
    (∏ v ∈ hfin.toFinset, e v (d : F)) = 1
  rw [← finprod_eq_prod _ hfin, finprod_comp_equiv e (f := fun v => v (d : F))]
  exact NumberField.prod_abs_eq_one d.ne_zero

private theorem disc_product (a : Reference L W) :
    HasFiniteProduct (fun v => (L.values v).IV a.x) 1 := by
  classical
  have hd := det_product a.det
  have hs : Function.mulSupport (fun v => (L.values v).IV a.x) ⊆ hd.1.toFinset := by
    intro v hv
    apply hd.1.mem_toFinset.mpr
    intro h
    apply hv
    apply Units.ext
    rw [a.disc, h, Real.sqrt_one, Complex.ofReal_one, Units.val_one]
  refine ⟨hd.1.toFinset.finite_toSet.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  apply Units.ext
  change (Units.coeHom ℂ) _ = (1 : ℂ)
  rw [map_prod]
  simp only [Units.coeHom_apply, a.disc, ← Complex.ofReal_prod]
  have hn : ∀ v ∈ hd.1.toFinset, 0 ≤ detAbs a.det v := by
    rintro (v|v) _
    · exact pow_nonneg (apply_nonneg v _) _
    · exact apply_nonneg _ _
  rw [← Real.sqrt_prod _ hn, ← finprod_eq_prod _ hd.1, hd.2, Real.sqrt_one, Complex.ofReal_one]

private theorem prime_at (L : Family F X) (x y : X) (v : Places F) :
    L.ratio .prime x y v =
      ((L.values v).I x / (L.values v).I y * (L.values v).III x y)⁻¹ *
        ((L.values v).II x / (L.values v).II y) * ((L.values v).IV x / (L.values v).IV y) := by
  cases v <;> rfl

private theorem renormalized_at (L : Family F X) (x y : X) (v : Places F) :
    L.ratio .renormalized x y v =
      (L.values v).I x / (L.values v).I y * ((L.values v).II x / (L.values v).II y)⁻¹ *
        (L.values v).III x y * ((L.values v).IV x / (L.values v).IV y) := by
  cases v <;> rfl

private theorem conventions (L : Family F X) (v : Places F) (x y : X) :
    L.ratio .prime x y v * L.ratio .renormalized x y v =
      ((L.values v).IV x / (L.values v).IV y) ^ 2 := by
  have e (i ii iii : ℂˣ) : (i * iii)⁻¹ * ii = (i * ii⁻¹ * iii)⁻¹ := by
    rw [mul_right_comm i, mul_inv (i * iii), inv_inv]
  rw [prime_at, renormalized_at, e, mul_mul_mul_comm, inv_mul_cancel, one_mul, pow_two]

private theorem ratio_product (a b : Reference L W) (r : Relative L a b)
    (ha : a.splitLift.loc.Compatible) (hb : b.splitLift.loc.Compatible)
    (hr : r.lift.loc.Compatible) (n : Convention) :
    HasFiniteProduct (L.ratio n a.x b.x) (a.weight L n / b.weight L n) := by
  have hi := div_prod (splitting_product a ha) (splitting_product b hb)
  have hii := div_prod (root_product a) (root_product b)
  have hiii := third_product a b r hr
  have hiv := div_prod (disc_product a) (disc_product b)
  cases n with
  | prime =>
    rw [funext (prime_at L a.x b.x)]
    simpa only [Reference.weight, div_one, one_mul, mul_one, inv_div'] using
      mul_prod (mul_prod (inv_prod (mul_prod hi hiii)) hii) hiv
  | renormalized =>
    rw [funext (renormalized_at L a.x b.x)]
    simpa only [Reference.weight, div_one, one_mul, mul_one, inv_one] using
      mul_prod (mul_prod (mul_prod hi (inv_prod hii)) hiii) hiv

section Normalization

variable {n : Convention} {Δ : Places F → X → ℂˣ}

private theorem independent (a b : Reference L W) (hΔ : L.Absolute n Δ)
    (h : HasFiniteProduct (L.ratio n a.x b.x) (a.weight L n / b.weight L n))
    (x : X) (hx : (L.ratio n x a.x).HasFiniteMulSupport) :
    (L.ratio n x b.x).HasFiniteMulSupport ∧ deltaA L n a x = deltaA L n b x := by
  have eq : L.ratio n x b.x = fun v => L.ratio n x a.x v * L.ratio n a.x b.x v := by
    funext v
    rw [← hΔ, ← hΔ, ← hΔ, div_mul_div_cancel]
  unfold deltaA
  rw [eq, finprod_mul_distrib hx h.1, h.2, mul_assoc, div_mul_cancel]
  exact ⟨hx.mul h.1, rfl⟩

private theorem normalize (b : Reference L W) (hΔ : L.Absolute n Δ) (v₀ : Places F) :
    ∃ Φ, L.Absolute n Φ ∧ (∀ v, v ≠ v₀ → Φ v b.x = 1) ∧
      HasFiniteProduct (fun v => Φ v b.x) (b.weight L n) := by
  classical
  let f : Places F → ℂˣ := fun v => if v = v₀ then b.weight L n else 1
  let Φ : Places F → X → ℂˣ := fun v x => Δ v x / Δ v b.x * f v
  have e : (fun v => Φ v b.x) = f := by
    funext v
    simp [Φ]
  have haway : ∀ v, v ≠ v₀ → f v = 1 := fun v hv => ite_eq_right hv
  refine ⟨Φ, ?_, ?_, ?_⟩
  · intro v x y
    dsimp only [Φ]
    rw [mul_div_mul_right_eq_div, div_div_div_cancel_right, hΔ]
  · intro v hv
    exact (congrFun e v).trans (haway v hv)
  · rw [e]
    refine ⟨(Set.finite_singleton v₀).subset ?_, (finprod_eq_single _ _ haway).trans (ite_eq_left rfl)⟩
    intro v hv
    exact by_contra fun h => hv (haway v h)

private theorem absolute_product (b : Reference L W) (hΔ : L.Absolute n Δ)
    (hb : HasFiniteProduct (fun v => Δ v b.x) (b.weight L n))
    (x : X) (hx : (L.ratio n x b.x).HasFiniteMulSupport) :
    HasFiniteProduct (fun v => Δ v x) (deltaA L n b x) := by
  have e : (fun v => Δ v x) = fun v => L.ratio n x b.x v * Δ v b.x := by
    funext v
    rw [← hΔ, div_mul_cancel]
  rw [e]
  exact mul_prod ⟨hx, rfl⟩ hb

end Normalization

/-- The raw twisted product formula in the renormalized and classical conventions. -/
theorem productFormula : ProductStatement.{u,w} := by
  intro F _ _ W _ X L a b r ha hb hr
  refine ⟨splitting_product a ha, root_product a, disc_product a, third_product a b r hr,
    conventions L, ?_⟩
  intro n
  have h := ratio_product a b r ha hb hr n
  have e : deltaA L n b a.x = a.weight L n := by
    rw [deltaA, h.2, div_mul_cancel]
  refine ⟨h, e, ?_⟩
  intro Δ hΔ
  refine ⟨independent a b hΔ h, normalize b hΔ, ?_⟩
  intro hbase
  refine ⟨?_, absolute_product b hΔ hbase⟩
  rw [← e]
  exact absolute_product b hΔ hbase a.x h.1

end Langlands.Endoscopy.TransferFactor.Global.Twisted
