import Langlands.Stabilization.Descent.TamagawaCohomology

/-! # Exactness and lifting by correction of cocycles -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Tamagawa

universe u

namespace Tamagawa

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ)

private theorem two_cycle {L : CoeffComplex Γ} [Subsingleton L.A]
    (b : Γ → L.B) (c : L.C) (hl : IsLocallyConstant b)
    (hb : ∀ σ τ, L.β σ (b τ) * b σ = b (σ * τ))
    (hc : ∀ σ, L.γ σ c = L.g (b σ) * c) :
    L.IsCycle (1, b, c) := by
  refine ⟨IsLocallyConstant.one, hl, fun _ _ _ => Subsingleton.elim _ _, ?_, hc⟩
  intro σ τ
  change L.β σ (b τ) * b σ = L.f 1 * b (σ * τ)
  rw [map_one, one_mul, hb]

private theorem exact_middle :
    (qOne D).onH0.range = (inclusion D).onH0.ker := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientGroup.induction_on with
    | _ y =>
      change ((inclusion D).cycles ((qOne D).cycles y) : D.H0) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      change ∃ z, D.boundary z = (inclusion D).triples ((qOne D).triples y.val)
      let u : LocallyConstant Γ D.A := ⟨y.val.2.1, y.property.2.1⟩
      have hu : ∀ σ τ, D.α σ (u τ) * u σ = u (σ * τ) := by
        intro σ τ
        have h := y.property.2.2.2.1 σ τ
        change D.α σ (u τ) * u σ = 1 * u (σ * τ) at h
        rwa [one_mul] at h
      refine ⟨(u, 1), Prod.ext ?_ (Prod.ext ?_ ?_)⟩
      · funext p
        exact div_eq_one.mpr (hu p.1 p.2)
      · funext σ
        change D.f (u σ) * D.β σ 1 / 1 = D.f (u σ)
        rw [map_one, mul_one, div_one]
      · exact map_one D.g
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ y =>
      intro hy
      change ((inclusion D).cycles y : D.H0) = 1 at hy
      have h := (QuotientGroup.eq_one_iff _).mp hy
      change ∃ z, D.boundary z = (inclusion D).triples y.val at h
      obtain ⟨⟨u,t⟩, he⟩ := h
      have hu : ∀ σ τ, D.α σ (u τ) * u σ = u (σ * τ) :=
        fun σ τ => div_eq_one.mp (congrArg (fun z => z.1 (σ,τ)) he)
      let z : (first D).cycles :=
        ⟨(1,u,1), two_cycle (L := first D) u 1 u.isLocallyConstant hu
          (fun _ => Subsingleton.elim _ _)⟩
      refine ⟨(first D).classOf z, Eq.symm ?_⟩
      change (y : (lastTwo D).H0) = ((qOne D).cycles z : (lastTwo D).H0)
      apply QuotientGroup.eq_iff_div_mem.mpr
      change ∃ w, (lastTwo D).boundary w = y.val / (qOne D).triples z.val
      refine ⟨(1,t), Prod.ext (Subsingleton.elim _ _) (Prod.ext ?_ ?_)⟩
      · funext σ
        have hb := congrArg (fun a => a.2.1 σ) he
        change D.f (u σ) * D.β σ t / t = (show D.B from y.val.2.1 σ) at hb
        change (1 : D.B) * D.β σ t / t = (show D.B from y.val.2.1 σ) / D.f (u σ)
        rw [← hb, one_mul, div_right_comm, mul_div_cancel_left]
      · change D.g t = (show D.C from y.val.2.2) / 1
        rw [div_one]
        exact congrArg (fun a => a.2.2) he

private theorem strip_first (x : D.cycles) (ha : x.val.1 = 1) :
    ∃ y : (lastTwo D).cycles, (inclusion D).cycles y = x := by
  have hb : ∀ σ τ, D.β σ (x.val.2.1 τ) * x.val.2.1 σ = x.val.2.1 (σ * τ) := by
    intro σ τ
    have h := x.property.2.2.2.1 σ τ
    rwa [ha, Pi.one_apply, map_one, one_mul] at h
  refine ⟨⟨(1,x.val.2), two_cycle (L := lastTwo D) x.val.2.1 x.val.2.2
    x.property.2.1 hb x.property.2.2.2.2⟩, Subtype.ext (Prod.ext ?_ rfl)⟩
  exact ha.symm

private theorem onto_total [IsTopologicalGroup Γ] (hd : D.DiscreteAction)
    (h2 : VanishesTwo D) : Function.Surjective (inclusion D).onH0 := by
  intro z
  induction z using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨u, hu⟩ := h2 x.val.1 x.property.1 x.property.2.2.1
    let w := D.toCycles hd (u,1)
    have ha : (x / w).val.1 = 1 := by
      funext p
      exact div_eq_one.mpr (hu p.1 p.2).symm
    obtain ⟨y, hy⟩ := strip_first D (x / w) ha
    refine ⟨(lastTwo D).classOf y, ?_⟩
    change D.classOf ((inclusion D).cycles y) = D.classOf x
    have hw : D.classOf w = 1 := (QuotientGroup.eq_one_iff w).mpr ⟨(u,1), rfl⟩
    rw [hy, map_div, hw, div_one]

private theorem correct_lift {R : CoeffComplex Γ} (φ : R.Map (lastTwo D))
    (hd : R.DiscreteAction) (h1 : VanishesKernelOne D R φ)
    (b : Γ → R.B) (c : R.C) (hl : IsLocallyConstant b)
    (hb : ∀ σ τ, R.β σ (b τ) * b σ = b (σ * τ))
    (hc : ∀ σ, (lastTwo D).γ σ (φ.c c) = (lastTwo D).g (φ.b (b σ)) * φ.c c) :
    ∃ d : R.C, φ.c d = φ.c c ∧ ∀ σ, R.γ σ d = R.g (b σ) * d := by
  let a := fun σ => R.g (b σ) / (R.γ σ c / c)
  have ha : IsLocallyConstant a :=
    (hl.comp R.g).div ((hd.2.2 c).div (IsLocallyConstant.const c))
  have hak : ∀ σ, φ.c (a σ) = 1 := by
    intro σ
    unfold a
    rw [map_div, map_div, φ.squareG, φ.actC, hc, mul_div_cancel_right]
    exact div_eq_one.mpr rfl
  have hae : ∀ σ τ, R.γ σ (a τ) * a σ = a (σ * τ) := by
    intro σ τ
    have h : R.γ (σ * τ) c = R.γ σ (R.γ τ c) := by rw [map_mul]; rfl
    unfold a
    rw [map_div, map_div, div_mul_div_comm, ← R.naturalG, ← map_mul, hb,
      div_mul_div_cancel, h]
  obtain ⟨t, ht, ht'⟩ := h1 a ha hak hae
  refine ⟨t * c, by rw [map_mul, ht, one_mul], fun σ => ?_⟩
  have he : R.γ σ (t * c) / (t * c) = R.g (b σ) := by
    rw [map_mul, ← div_mul_div_comm, ht']
    exact div_mul_cancel _ _
  exact (div_eq_iff_eq_mul).mp he

private theorem onto_pair {R : CoeffComplex Γ} [Subsingleton R.A]
    (φ : R.Map (lastTwo D)) (hd : R.DiscreteAction)
    (hb : Function.Bijective φ.b) (hc : Function.Surjective φ.c)
    (h1 : VanishesKernelOne D R φ) : Function.Surjective φ.onH0 := by
  intro z
  induction z using QuotientGroup.induction_on with
  | _ x =>
    let e := Equiv.ofBijective φ.b hb
    let b := e.symm ∘ x.val.2.1
    have hb' : ∀ σ, φ.b (b σ) = x.val.2.1 σ := fun σ => e.apply_symm_apply _
    have he : ∀ σ τ, R.β σ (b τ) * b σ = b (σ * τ) := by
      intro σ τ
      apply hb.1
      rw [map_mul, φ.actB, hb', hb', hb']
      have h := x.property.2.2.2.1 σ τ
      rwa [Subsingleton.elim (x.val.1 (σ,τ)) 1, map_one, one_mul] at h
    obtain ⟨c, hcx⟩ := hc x.val.2.2
    have hl : IsLocallyConstant b := x.property.2.1.comp e.symm
    obtain ⟨d, hd', hdγ⟩ := correct_lift D φ hd h1 b c hl he (by
      intro σ
      rw [hcx, hb']
      exact x.property.2.2.2.2 σ)
    let y : R.cycles := ⟨(1,b,d), two_cycle b d hl he hdγ⟩
    have hy : φ.cycles y = x :=
      Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext hb') (hd'.trans hcx)))
    refine ⟨R.classOf y, ?_⟩
    exact congrArg (lastTwo D).classOf hy

end Tamagawa

/-- Exactness for the global complex and the two surjections at integral places. -/
theorem tamagawaCohomology : TamagawaCohomologyStatement.{u} := by
  intro Γ _ _ _ D hd h2
  have hs := onto_total D hd h2
  refine ⟨exact_middle D, hs, ?_⟩
  intro R _ φ hr hb hc h1
  have hp := onto_pair D φ hr hb hc h1
  exact ⟨hp, hs.comp hp⟩

end Langlands.Stabilization.Descent
