import Langlands.Stabilization.Descent.TamagawaRestriction

/-! # Computing the kernel by lifting a boundary -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Tamagawa

universe u

namespace Tamagawa

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ)

private def lastClass : D.cycles →* fixedQuotient D where
  toFun z := ⟨QuotientGroup.mk' D.g.range z.val.2.2, by
    intro σ
    change (↑(D.γ σ z.val.2.2) : D.C ⧸ D.g.range) = ↑z.val.2.2
    apply QuotientGroup.eq_iff_div_mem.mpr
    exact ⟨z.val.2.1 σ, by rw [z.property.2.2.2.2, mul_div_cancel_right]⟩⟩
  map_one' := Subtype.ext (map_one (QuotientGroup.mk' D.g.range))
  map_mul' _ _ := Subtype.ext (map_mul (QuotientGroup.mk' D.g.range) _ _)

private def projectClass : D.H0 →* fixedQuotient D :=
  QuotientGroup.lift D.boundaries (lastClass D) (by
    intro z hz
    change ∃ y, D.boundary y = z.val at hz
    obtain ⟨y, hy⟩ := hz
    apply Subtype.ext
    change (↑z.val.2.2 : D.C ⧸ D.g.range) = 1
    exact (QuotientGroup.eq_one_iff _).mpr ⟨y.2, congrArg (fun t => t.2.2) hy⟩)

variable [Subsingleton D.A]

private theorem project_injective (hg : Function.Injective D.g) :
    Function.Injective (projectClass D) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply eq_bot_iff.mpr
  intro q
  induction q using QuotientGroup.induction_on with
  | _ z =>
    intro h
    have he : (↑z.val.2.2 : D.C ⧸ D.g.range) = 1 :=
      congrArg Subtype.val (show projectClass D ↑z = 1 from h)
    obtain ⟨b, hb⟩ := (QuotientGroup.eq_one_iff _).mp he
    apply (QuotientGroup.eq_one_iff _).mpr
    change ∃ y, D.boundary y = z.val
    refine ⟨(1,b), Prod.ext (Subsingleton.elim _ _) (Prod.ext (funext fun σ => ?_) hb)⟩
    change D.f 1 * D.β σ b / b = z.val.2.1 σ
    rw [map_one, one_mul]
    apply hg
    rw [map_div, D.naturalG, hb, z.property.2.2.2.2, mul_div_cancel_right]

private theorem project_surjective (hd : D.DiscreteAction) (hg : Function.Injective D.g) :
    Function.Surjective (projectClass D) := by
  rintro ⟨q, hq⟩
  induction q using QuotientGroup.induction_on with
  | _ c =>
    have hl (σ : Γ) : ∃ b, D.g b = D.γ σ c / c :=
      QuotientGroup.eq_iff_div_mem.mp (show
        (↑(D.γ σ c) : D.C ⧸ D.g.range) = ↑c from hq σ)
    choose b hb using hl
    have hloc : IsLocallyConstant b := by
      have he : b = Function.invFun D.g ∘ (fun σ => D.γ σ c / c) := by
        ext σ
        rw [Function.comp_apply, ← hb, Function.leftInverse_invFun hg]
      rw [he]
      exact ((hd.2.2 c).div (IsLocallyConstant.const c)).comp _
    have hcyc : D.IsCycle (1,b,c) := by
      refine ⟨IsLocallyConstant.one, hloc, ?_, ?_, ?_⟩
      · intros
        exact Subsingleton.elim _ _
      · intro σ τ
        change D.β σ (b τ) * b σ = D.f 1 * b (σ * τ)
        rw [map_one, one_mul]
        apply hg
        rw [map_mul, D.naturalG, hb, hb, hb, map_div, div_mul_div_cancel, map_mul]
        rfl
      · intro σ
        exact (div_mul_cancel (D.γ σ c) c).symm.trans (by rw [hb])
    exact ⟨D.classOf ⟨(1,b,c),hcyc⟩, rfl⟩

variable {D} {R : CoeffComplex Γ} [Subsingleton R.A] (φ : D.Map R)

private theorem kernel_image (hb : Function.Bijective φ.b) :
    φ.onH0.ker.map (projectClass D) = (restrictFixed φ).range := by
  apply le_antisymm
  · rintro _ ⟨q, hq, rfl⟩
    induction q using QuotientGroup.induction_on with
    | _ z =>
      change (↑(φ.cycles z) : R.H0) = 1 at hq
      have h := (QuotientGroup.eq_one_iff _).mp hq
      change ∃ y, R.boundary y = φ.triples z.val at h
      obtain ⟨⟨u,t⟩, ht⟩ := h
      obtain ⟨b, rfl⟩ := hb.2 t
      have hlast : R.g (φ.b b) = φ.c z.val.2.2 := congrArg (fun w => w.2.2) ht
      have hmid (σ : Γ) : D.β σ b / b = z.val.2.1 σ := by
        have hu : R.f (u σ) * R.β σ (φ.b b) / φ.b b = φ.b (z.val.2.1 σ) :=
          congrArg (fun w => w.2.1 σ) ht
        rw [Subsingleton.elim (u σ) 1, map_one, one_mul] at hu
        apply hb.1
        rwa [map_div, φ.actB]
      have hinv (σ : Γ) : D.γ σ (z.val.2.2 / D.g b) = z.val.2.2 / D.g b := by
        rw [map_div, z.property.2.2.2.2, ← D.naturalG, ← hmid, map_div]
        rw [div_mul_eq_mul_div, mul_comm, div_right_comm, mul_div_cancel_right]
      have hker : φ.c (z.val.2.2 / D.g b) = 1 := by
        rw [map_div, φ.squareG, hlast]
        exact div_eq_one.mpr rfl
      refine ⟨⟨_, hker, hinv⟩, Subtype.ext ?_⟩
      change QuotientGroup.mk' D.g.range (z.val.2.2 / D.g b) =
        QuotientGroup.mk' D.g.range z.val.2.2
      have hg : QuotientGroup.mk' D.g.range (D.g b) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩
      rw [map_div, hg, div_one]
  · rintro _ ⟨z, rfl⟩
    let y : D.cycles := ⟨(1,1,z.val), by
      refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩
      · intros
        exact Subsingleton.elim _ _
      · simp
      · simpa using z.property.2⟩
    refine ⟨D.classOf y, ?_, rfl⟩
    have hy : φ.cycles y = 1 := by
      apply Subtype.ext
      change φ.triples (1,1,z.val) = 1
      ext <;> simp [CoeffComplex.Map.triples, z.property.1]
    change R.classOf (φ.cycles y) = 1
    rw [hy, map_one]

end Tamagawa

/-- The invariant quotient, the restriction kernel and the order of the target. -/
theorem tamagawaRestriction : TamagawaRestrictionStatement := by
  intro Γ _ _ D R _ _ φ hd hg hb
  let e := MulEquiv.ofBijective (projectClass D)
    ⟨project_injective D hg, project_surjective D hd hg⟩
  have hk : φ.onH0.ker.map e.toMonoidHom = (restrictFixed φ).range := kernel_image φ hb
  refine ⟨e, fun _ => rfl, hk, ?_⟩
  have hi : (φ.onH0.ker.map e.toMonoidHom).index = φ.onH0.ker.index :=
    φ.onH0.ker.index_map_equiv e
  rw [← hk, hi, Subgroup.index_ker, Subgroup.index_mul_card]

end Langlands.Stabilization.Descent
