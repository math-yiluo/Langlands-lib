import Langlands.Endoscopy.Cover.TitsLift

/-! # The torus factor set of the relative Tits section -/

noncomputable section

namespace Langlands.Endoscopy.Cover

open Parameter TransferFactor Multiplicative

namespace TitsLift

variable {W Y : Type*} [Group W] [AddCommGroup Y] {n : ℕ}
    {A B : Subgroup (ComplexGL n × W)} {j : DualPoints Y →* ComplexGL n}

private lemma pair_mul {a b : ComplexGL n} {σ τ : W}
    (ha : (a, σ) ∈ A) (hb : (b, τ) ∈ A) : (a * b, σ * τ) ∈ A :=
  A.mul_mem ha hb

private lemma compare {σ : W} {a g : ComplexGL n} {f : DualPoints Y → DualPoints Y}
    (hinj : Function.Injective j)
    (hz : ∀ u, (u, (1 : W)) ∈ A → (∀ t, u * j t = j t * u) → u ∈ j.range)
    (ha : (a, σ) ∈ A) (hg : (g, σ) ∈ A)
    (ea : ∀ t, a * j t * a⁻¹ = j (f t)) (eg : ∀ t, g * j t * g⁻¹ = j (f t)) :
    ∃! t, a = j t * g := by
  have hm : (g⁻¹ * a, (1 : W)) ∈ A := by
    simpa only [inv_mul_cancel] using pair_mul (a := g⁻¹) (σ := σ⁻¹) (A.inv_mem hg) ha
  have he (t) : g⁻¹ * a * j t = j t * (g⁻¹ * a) := by
    rw [mul_assoc, mul_inv_eq_iff_eq_mul.mp (ea t), ← mul_assoc, ← eg t]
    simp only [← mul_assoc, inv_mul_cancel, one_mul]
  obtain ⟨t, ht⟩ := hz _ hm he
  have heq : a = j (f t) * g := by
    rw [← eg, ht]
    group
  exact ⟨f t, heq, fun t' ht' => hinj (mul_right_cancel (ht'.symm.trans heq))⟩

variable {I X : Type*} [AddCommGroup X] {P : RootPairing I ℤ X Y} {b : P.Base}
    {x : I → Multiplicative ℂ →* ComplexGL n} {s : W → ComplexGL n}

private lemma lift_fixed (hs : IsDualSplitting A P b j x s) {σ : W} {ω : P.weylGroup}
    {a : ComplexGL n} (ha : IsDualTitsElement A P b j x ω a)
    (C : A →* ComplexGL n) (hsC : ∀ w h, C ⟨(s w, w), h⟩ = s w)
    (hxC : ∀ i ∈ b.support, ∀ u, IsDualSimpleTitsElement A P j x i u →
      ∀ h, C ⟨(u, 1), h⟩ = u) :
    ∃ h, C ⟨(a * s σ, σ), h⟩ = a * s σ := by
  obtain ⟨l, ms, hw, hlen, hl, rfl⟩ := ha
  clear hw hlen
  have hms : ∃ h, C ⟨(ms.prod, 1), h⟩ = ms.prod := by
    change List.Forall₂ (fun i u => IsDualSimpleTitsElement A P j x i u)
      (l.flatMap (pure ∘ Subtype.val)) ms at hl
    rw [List.flatMap_pure_eq_map, List.forall₂_map_left_iff] at hl
    induction hl with
    | nil => exact ⟨A.one_mem, C.map_one⟩
    | @cons i u l ms h hu ih =>
      have hmem : (u, (1 : W)) ∈ A := by
        obtain ⟨v, hv, e, _⟩ := h
        have hi := (hs.root_hom i i.property).1 (ofAdd 1)
        rw [e]
        simpa only [one_mul] using pair_mul (pair_mul hi (hv.1 (ofAdd (-1)))) hi
      obtain ⟨ht, et⟩ := ih
      refine ⟨by simpa only [List.prod_cons, one_mul] using pair_mul hmem ht, ?_⟩
      have he := map_mul C ⟨(u, 1), hmem⟩ ⟨(ms.prod, 1), ht⟩
      rw [hxC i i.property u h, et] at he
      refine Eq.trans ?_ he
      apply congrArg C
      exact Subtype.ext (Prod.ext rfl (one_mul (1 : W)).symm)
  obtain ⟨hm, em⟩ := hms
  refine ⟨by simpa only [one_mul] using pair_mul hm (hs.section_mem σ), ?_⟩
  have he := map_mul C ⟨(ms.prod, 1), hm⟩ ⟨(s σ, σ), hs.section_mem σ⟩
  rw [em, hsC] at he
  refine Eq.trans ?_ he
  apply congrArg C
  exact Subtype.ext (Prod.ext rfl (one_mul σ).symm)

variable [TopologicalSpace W] [ContinuousMul W]
    {ρ : Representation ℤ W Y} {m : W → ComplexGL n}

private lemma factor_mem (hj : Function.Injective j)
    (hact : ∀ σ t, m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t))
    (h1 : m 1 = 1) (hl : IsLocallyConstant m) (z : W × W → DualPoints Y)
    (hz : ∀ σ τ, m σ * m τ = j (z (σ, τ)) * m (σ * τ)) :
    z ∈ cocycleSubgroup ρ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hloc := ((hl.comp_continuous continuous_fst).mul
      (hl.comp_continuous continuous_snd)).mul (hl.comp_continuous continuous_mul).inv
    have e : j ∘ z = (m ∘ Prod.fst) * (m ∘ Prod.snd) * (m ∘ fun p : W × W => p.1 * p.2)⁻¹ := by
      funext p
      exact eq_mul_inv_iff_mul_eq.mpr (hz p.1 p.2).symm
    rw [← e] at hloc
    have hinv := hj.hasLeftInverse
    obtain ⟨g, hg⟩ := hinv
    simpa only [← Function.comp_assoc, hg.id, Function.id_comp] using hloc.comp g
  · intro σ
    apply hj
    exact mul_right_cancel (b := m σ) (by simpa [h1] using (hz 1 σ).symm)
  · intro σ
    apply hj
    exact mul_right_cancel (b := m σ) (by simpa [h1] using (hz σ 1).symm)
  · intro σ τ r y
    have e : z (σ, τ) * z (σ * τ, r) = dualAct ρ σ (z (τ, r)) * z (σ, τ * r) := by
      apply hj
      apply mul_right_cancel (b := m (σ * τ * r))
      rw [map_mul, map_mul, mul_assoc, ← hz, ← mul_assoc, ← hz, mul_assoc σ,
        mul_assoc (j (dualAct _ _ _)), ← hz, ← hact]
      rw [mul_assoc, hz τ r]
      group
    exact DFunLike.congr_fun e (ofAdd y)

omit [TopologicalSpace W] [ContinuousMul W] in
private lemma square_one (hj : Function.Injective j)
    (ht : ∀ t, (j t, (1 : W)) ∈ A) (z : W × W → DualPoints Y)
    (hz : ∀ σ τ, m σ * m τ = j (z (σ, τ)) * m (σ * τ))
    (C : A →* ComplexGL n) (hC : ∀ t h, C ⟨(j t, 1), h⟩ = j t⁻¹)
    (hm : ∀ σ, ∃ h, C ⟨(m σ, σ), h⟩ = m σ) : z ^ 2 = 1 := by
  funext p
  obtain ⟨σ, τ⟩ := p
  obtain ⟨hσ, eσ⟩ := hm σ
  obtain ⟨hτ, eτ⟩ := hm τ
  obtain ⟨hστ, eστ⟩ := hm (σ * τ)
  have eq : (⟨(m σ, σ), hσ⟩ : A) * ⟨(m τ, τ), hτ⟩ =
      ⟨(j (z (σ, τ)), 1), ht _⟩ * ⟨(m (σ * τ), σ * τ), hστ⟩ :=
    Subtype.ext (Prod.ext (hz σ τ) (one_mul _).symm)
  have he := congrArg C eq
  rw [map_mul, map_mul, eσ, eτ, eστ, hC, hz] at he
  have e : z (σ, τ) = (z (σ, τ))⁻¹ := hj (mul_right_cancel he)
  change z (σ, τ) ^ 2 = 1
  rw [pow_two]
  exact mul_eq_one_iff_eq_inv.mpr e

private lemma law (hinj : Function.Injective j)
    (hc : ∀ u, (u, (1 : W)) ∈ A → (∀ t, u * j t = j t * u) → u ∈ j.range)
    (hBA : B ≤ A) (ht : ∀ t, (j t, (1 : W)) ∈ B)
    (hg : ∀ σ, ∃ g, (g, σ) ∈ B ∧ ∀ t, g * j t * g⁻¹ = j (dualAct ρ σ t))
    (hm : ∀ σ, (m σ, σ) ∈ A)
    (hact : ∀ σ t, m σ * j t * (m σ)⁻¹ = j (dualAct ρ σ t))
    (h1 : m 1 = 1) (hl : IsLocallyConstant m) (inv : Prop)
    (hif : inv → ∃ C : A →* ComplexGL n, (∀ t h, C ⟨(j t, 1), h⟩ = j t⁻¹) ∧
      ∀ σ, ∃ h, C ⟨(m σ, σ), h⟩ = m σ) :
    TitsLiftLaw A B ρ j m inv := by
  refine ⟨?_, fun σ g hg' eg => compare hinj hc (hm σ) hg' (hact σ) eg, ?_⟩
  · intro σ
    obtain ⟨g, h, eg⟩ := hg σ
    obtain ⟨t, e, _⟩ := compare hinj hc (hm σ) (hBA h) (hact σ) eg
    rw [e]
    simpa only [one_mul] using pair_mul (ht t) h
  have hprod (p : W × W) : ∃! t, m p.1 * m p.2 = j t * m (p.1 * p.2) := by
    refine compare hinj hc (pair_mul (hm p.1) (hm p.2)) (hm _) ?_ (hact _)
    intro t
    have e : dualAct ρ (p.1 * p.2) t = dualAct ρ p.1 (dualAct ρ p.2 t) := by
      unfold dualAct
      rw [mul_inv_rev, map_mul]
      rfl
    rw [e, ← hact, ← hact, mul_inv_rev]
    simp only [mul_assoc]
  choose z hz using fun p => (hprod p).exists
  have hz' (σ τ) := hz (σ, τ)
  refine ⟨(TwoCocycle.rep ρ).symm ⟨z, factor_mem hinj hact h1 hl z hz'⟩, hz', ?_, ?_⟩
  · intro z' hz''
    apply (TwoCocycle.rep ρ).injective
    apply Subtype.ext
    funext p
    exact (hprod p).unique (hz'' p.1 p.2) (hz p)
  · intro hi
    obtain ⟨C, hC, hmC⟩ := hif hi
    apply (TwoCocycle.rep ρ).injective
    rw [map_pow, map_one, MulEquiv.apply_symm_apply]
    apply Subtype.ext
    exact square_one hinj (fun t => hBA (ht t)) z hz' C hC hmC

end TitsLift

open TitsLift

theorem titsLift : TitsLiftStatement := by
  intro F K _ _ _ W _ _ _ n A B H _ _ d q I X _ P b j x y s a ρ m hBA hA hB hw h1 hl
  have hq (σ t) : dualAct (ρ.comp q) σ t = TransferFactor.dualAct q ρ σ t := by
    unfold dualAct TransferFactor.dualAct
    rw [MonoidHom.comp_apply, map_inv]
  refine law hA.injective hA.centralizer_le hBA hB.torus_mem ?_ ?_ ?_ h1 hl _ ?_
  · intro σ
    obtain ⟨g, hg, e, _⟩ := hB.galois σ
    exact ⟨g, hg, fun t => (e t).trans (congrArg j (hq σ t).symm)⟩
  · intro σ
    obtain ⟨ω, hw', _⟩ := hw σ
    exact (lift_fixed (σ := σ) hA hw' ((MonoidHom.fst _ _).comp A.subtype)
      (fun _ _ => rfl) (fun _ _ _ _ _ => rfl)).choose
  · intro σ t
    obtain ⟨ω, _, e⟩ := hw σ
    refine Eq.trans ?_ ((e t).trans (congrArg j (hq σ t).symm))
    dsimp only [m]
    rw [mul_inv_rev]
    simp only [mul_assoc]
  · rintro ⟨C, hC, hsC, hxC⟩
    refine ⟨C, hC, fun σ => ?_⟩
    obtain ⟨ω, hw', _⟩ := hw σ
    exact lift_fixed hA hw' C hsC hxC

end Langlands.Endoscopy.Cover
