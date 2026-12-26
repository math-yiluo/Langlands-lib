import Langlands.Endoscopy.Cover.AuxiliaryTorus

/-! # Passing the comparison to the auxiliary torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w s

section
variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N} (f : Representation.IntertwiningMap τ ρ)
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {S : Type w} {S₁ : Type s} [CommGroup S] [CommGroup S₁]
  [TopologicalSpace S] [TopologicalSpace S₁]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {J : ordinaryCocycles τ q →* (S₁ →ₜ* ℂˣ)}
  {d : S₁ →ₜ* S} {hL : IsOrdinaryTorusLLC ρ q L} {hJ : IsOrdinaryTorusLLC τ q J}
  {hn : IsNaturalTorusLLC f q L J d} {hd : BoundedCochainLifting ρ q}
  {hd₁ : BoundedCochainLifting τ q}

private theorem pull_value (hf : TorusFunctorAt f q L J d hL hJ hn hd hd₁)
    (t : TwoCocycle ρ) (c : ParameterCochain t q) (p : UniversalTorusCover τ q J hJ) (a : ℂˣ)
    (h : HasWeilValue (universalTorusMap f q L J d hL hJ hn p) t
      (fun w => AnalyticDual.character ρ (c.val w)) a) :
    HasWeilValue p (adjointCocycle f t)
      (fun w => AnalyticDual.character τ (analyticPull f (c.val w))) a := by
  obtain ⟨b, z, hb, hz, ha⟩ := h
  refine ⟨boundedPull f q b, ordinaryPull f q z, congrArg (adjointCocycle f) hb, ?_,
    ha.trans (hf.2.2.2 b z p)⟩
  intro w
  have he := (AnalyticDual.character ρ).injective (hz w)
  exact congrArg (AnalyticDual.character τ)
    ((congrArg (analyticPull f) he).trans (map_mul (analyticPull f) _ _))

private def correctionCocycle {t : TwoCocycle ρ} (a : ParameterCochain t q)
    (b : ParameterCochain (adjointCocycle f t) q) : ordinaryCocycles τ q :=
  ⟨⟨fun w => b.val w / analyticPull f (a.val w),
      b.val.continuous.div' ((analyticPull f).continuous.comp a.val.continuous)⟩, by
    intro w v
    change b.val (w*v) / analyticPull f (a.val (w*v)) =
      b.val w / analyticPull f (a.val w) * (q w • (b.val v / analyticPull f (a.val v)))
    rw [b.property, a.property, map_mul, map_mul, analyticPull_smul, smul_div']
    change _ / (_ * lCocycle (adjointCocycle f t) (q w, q v)) = _
    rw [mul_div_mul_right_eq_div, mul_div_mul_comm]⟩

private theorem corrected_value (heval : WeilEvaluationStatement.{u,v,s})
    (hd₁ : BoundedCochainLifting τ q) (p : UniversalTorusCover τ q J hJ)
    {t : TwoCocycle ρ} (a : ParameterCochain t q) (b : ParameterCochain (adjointCocycle f t) q)
    (v : ℂˣ) (hv : HasWeilValue p (adjointCocycle f t)
      (fun w => AnalyticDual.character τ (analyticPull f (a.val w))) v) :
    HasWeilValue p (adjointCocycle f t) (fun w => AnalyticDual.character τ (b.val w))
      (v * J (correctionCocycle f a b) p.val.1) := by
  obtain ⟨ord, _, prod⟩ := (heval τ q J hJ hd₁).2 p
  have hm := (prod _ _ _ _ _ _ hv (ord (correctionCocycle f a b))).1
  have he : (fun w => AnalyticDual.character τ (analyticPull f (a.val w))) *
      (fun w => AnalyticDual.character τ ((correctionCocycle f a b).val w)) =
      fun w => AnalyticDual.character τ (b.val w) := by
    funext w
    change analyticPull f (a.val w) * (b.val w / analyticPull f (a.val w)) = b.val w
    rw [mul_comm, div_mul_cancel]
  rw [mul_one, he] at hm
  exact hm

private theorem combined_cocycle {tr tx : TwoCocycle ρ}
    (r : ParameterCochain tr q) (u₀ : ParameterCochain tx q)
    (k : ParameterCochain (tr / tx) q) (u₁ : ParameterCochain (adjointCocycle f tx) q)
    (z₀ : ordinaryCocycles ρ q) (hz₀ : ∀ w, z₀.val w = k.val w * u₀.val w / r.val w) (w : W) :
    (ordinaryPull f q z₀ * correctionCocycle f u₀ u₁).val w =
      analyticPull f (k.val w) * u₁.val w / analyticPull f (r.val w) := by
  change analyticPull f (z₀.val w) * (u₁.val w / analyticPull f (u₀.val w)) = _
  rw [hz₀, map_div, map_mul, ← mul_div_mul_comm,
    mul_right_comm (analyticPull f (k.val w)), mul_div_mul_right_eq_div]

end

section
variable {E S S₁ : Type*} [Group E] [CommGroup S] [CommGroup S₁]
  [TopologicalSpace E] [TopologicalSpace S₁] {n : ℕ}
  (X : GroupExtension (rootsOfUnity n ℂ) E S) (d : S₁ →* S)

private def auxiliaryCharacter (ν : GenuineCharacter X.inl) (δ : S₁ →ₜ* ℂˣ) :
    GenuineCharacter (pullbackExtension X d).inl := by
  refine ⟨{ toFun := fun p => ν.val p.val.1 * δ p.val.2
            map_one' := ?_
            map_mul' := ?_
            continuous_toFun := ?_ }, ?_⟩
  · change ν.val 1 * δ 1 = 1
    rw [map_one, map_one, one_mul]
  · intro a b
    change ν.val (a.val.1 * b.val.1) * δ (a.val.2 * b.val.2) = _
    rw [map_mul, map_mul, mul_mul_mul_comm]
  · exact (ν.val.continuous.comp (continuous_fst.comp continuous_subtype_val)).mul
      (δ.continuous.comp (continuous_snd.comp continuous_subtype_val))
  · intro ε
    change ν.val (X.inl ε) * δ 1 = _
    rw [ν.property, map_one, mul_one]

private theorem character_unique {P : Type*} (g : P → Pullback X.rightHom d)
    (hg : Function.Surjective (fun p => (g p).val.2))
    (μ μ' : GenuineCharacter (pullbackExtension X d).inl)
    (h : ∀ p, μ.val (g p) = μ'.val (g p)) : μ = μ' := by
  let Y := pullbackExtension X d
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := hg a.val.2
  have he : Y.rightHom (g p) = Y.rightHom a := hp
  have hk : a / g p ∈ Y.inl.range := by
    rw [Y.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, he, div_self']
  obtain ⟨ε, hε⟩ := hk
  rw [div_eq_iff_eq_mul.mp hε.symm, map_mul, map_mul, μ.property, μ'.property, h]

end

/-- Transfer the character identity along the auxiliary torus morphism. -/
theorem auxiliaryTorus : AuxiliaryTorusStatement.{u,v,w,s} := by
  intro hfun hrel ev ev₁ Γ M N _ _ _ _ ρ τ f W _ _ q S S₁ _ _ _ _ L J d hL hJ hn hd hd₁ ht π
  have hf := hfun f q L J d hL hJ hn hd hd₁
  refine ⟨pull_value f hf, ?_⟩
  intro n _ x y tr tx hx hy U U₁ R X X₁ i g h g₁ u₁
  obtain ⟨_, hbase, _, compare⟩ := hrel ev ρ q L hL hd ht n x y tr tx hx hy
  obtain ⟨b, hb⟩ := hd tx
  have hex : Nonempty (ParameterCochain tx q) := by
    rw [← hb]
    exact ⟨(BoundedPairs.rep ρ q b).val.2, (BoundedPairs.rep ρ q b).property.2⟩
  obtain ⟨u₀⟩ := hex
  obtain ⟨ν, hν⟩ := (hbase u₀).exists
  let z₁ := correctionCocycle f u₀ u₁
  let μ := auxiliaryCharacter X d.toMonoidHom ν (J z₁)
  have hμ : HasFiniteParameter X₁ g₁ u₁ μ := by
    intro p
    exact corrected_value f ev₁ hd₁ p u₀ u₁ _ (pull_value f hf tx u₀ p _ (hν (π p)))
  have unique (μ' : GenuineCharacter X₁.inl) (hμ' : HasFiniteParameter X₁ g₁ u₁ μ') : μ' = μ := by
    apply character_unique X d.toMonoidHom g₁ U₁.rightHom_surjective
    intro p
    exact ((ev₁ τ q J hJ hd₁).2 p).2.1 _ _ _ _ (hμ' p) (hμ p)
  refine ⟨⟨μ, hμ, unique⟩, ?_⟩
  intro r k
  obtain ⟨z₀, hz₀, hcmp⟩ := compare r u₀ k
  let z := ordinaryPull f q z₀ * z₁
  have hJz (a : S₁) : J z a = L z₀ (d a) * J z₁ a := by
    unfold z
    rw [map_mul, ContinuousMonoidHom.mul_apply, hn z₀ (ordinaryPull f q z₀) (fun _ => rfl)]
  refine ⟨z, combined_cocycle f r u₀ k u₁ z₀ hz₀, ?_⟩
  intro μ' hμ'
  rw [unique μ' hμ']
  constructor
  · intro c
    change ν.val 1 * J z₁ c.val = J z c.val
    have hc : d c.val = 1 := c.property
    rw [hJz, hc, map_one, map_one]
  · intro χ I hχ hI p a hpa
    have hp : R.rightHom p.val.1 = d a.val.2 := by
      have hh : R.rightHom p.val.1 = X.rightHom p.val.2 := p.property
      rw [hh, hpa]
      exact a.property
    change _ = I p * (ν.val a.val.1 * J z₁ a.val.2)
    rw [hJz, ← hp, ← mul_assoc, hcmp χ ν I hχ hν hI, hpa, mul_assoc]

end Langlands.Endoscopy.Cover
