import Langlands.Endoscopy.Cover.RelativeCharacter

/-! # Character comparison for the Baer difference of finite torus covers -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v w y z

section
variable {S : Type w} [CommGroup S] [TopologicalSpace S]
  {E : Type y} [Group E] [TopologicalSpace E] {D : Type z} [Group D] [TopologicalSpace D]
  {n : ℕ} (R : GroupExtension (rootsOfUnity n ℂ) E S)
  (X : GroupExtension (rootsOfUnity n ℂ) D S)

omit [TopologicalSpace S] [TopologicalSpace E] in
private theorem lift_eq (a b : E) (h : R.rightHom a = R.rightHom b) :
    ∃ ε, a = R.inl ε * b := by
  have hmem : a / b ∈ R.inl.range := by
    rw [R.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_div, h, div_self']
  obtain ⟨ε, hε⟩ := hmem
  exact ⟨ε, div_eq_iff_eq_mul.mp hε.symm⟩

omit [TopologicalSpace S] in
private theorem same_fibre (I J : Pullback R.rightHom X.rightHom →ₜ* ℂˣ)
    (hi : IsComparingCharacter R X (rootsOfUnity n ℂ).subtype (rootsOfUnity n ℂ).subtype
      I.toMonoidHom)
    (hj : IsComparingCharacter R X (rootsOfUnity n ℂ).subtype (rootsOfUnity n ℂ).subtype
      J.toMonoidHom)
    (a b : Pullback R.rightHom X.rightHom) (h : R.rightHom a.val.1 = R.rightHom b.val.1)
    (he : I b = J b) : I a = J a := by
  obtain ⟨ε, hε⟩ := lift_eq R _ _ h
  have hx : X.rightHom a.val.2 = X.rightHom b.val.2 :=
    (show R.rightHom a.val.1 = X.rightHom a.val.2 from a.property).symm.trans (h.trans b.property)
  obtain ⟨δ, hδ⟩ := lift_eq X _ _ hx
  let e : Pullback R.rightHom X.rightHom :=
    ⟨(R.inl ε, 1), by change R.rightHom (R.inl ε) = X.rightHom 1; simp⟩
  let d : Pullback R.rightHom X.rightHom :=
    ⟨(1, X.inl δ), by change R.rightHom 1 = X.rightHom (X.inl δ); simp⟩
  have h1 : I e = J e := (hi.genuine ε).trans (hj.genuine ε).symm
  have h2 : I d = J d := (hi.auxiliary δ).trans (hj.auxiliary δ).symm
  have ha : a = e * d * b := by
    apply Subtype.ext
    apply Prod.ext
    · change a.val.1 = R.inl ε * 1 * b.val.1
      rw [mul_one, hε]
    · change a.val.2 = 1 * X.inl δ * b.val.2
      rw [one_mul, hδ]
  rw [ha, map_mul, map_mul, map_mul J, map_mul J, h1, h2, he]

private def comparisonCharacter (hc : Continuous R.rightHom) (χ : GenuineCharacter R.inl)
    (μ : GenuineCharacter X.inl) (ξ : S →ₜ* ℂˣ) : Pullback R.rightHom X.rightHom →ₜ* ℂˣ where
  toFun p := χ.val p.val.1 * ξ (R.rightHom p.val.1) / μ.val p.val.2
  map_one' := by
    change χ.val 1 * ξ (R.rightHom 1) / μ.val 1 = 1
    simp
  map_mul' p p' := by
    change χ.val (p.val.1 * p'.val.1) * ξ (R.rightHom (p.val.1 * p'.val.1)) /
      μ.val (p.val.2 * p'.val.2) = _
    rw [map_mul, map_mul R.rightHom, map_mul ξ, map_mul μ.val, mul_mul_mul_comm, mul_div_mul_comm]
  continuous_toFun :=
    ((χ.val.continuous.comp (continuous_fst.comp continuous_subtype_val)).mul
      (ξ.continuous.comp (hc.comp (continuous_fst.comp continuous_subtype_val)))).div'
        (μ.val.continuous.comp (continuous_snd.comp continuous_subtype_val))

private theorem comparison_kernels (hc : Continuous R.rightHom) (χ : GenuineCharacter R.inl)
    (μ : GenuineCharacter X.inl) (ξ : S →ₜ* ℂˣ) :
    IsComparingCharacter R X (rootsOfUnity n ℂ).subtype (rootsOfUnity n ℂ).subtype
      (comparisonCharacter R X hc χ μ ξ).toMonoidHom := by
  constructor
  · intro ε
    change χ.val (R.inl ε) * ξ (R.rightHom (R.inl ε)) / μ.val 1 = _
    rw [χ.property, R.rightHom_inl, map_one, map_one, mul_one, div_one]
  · intro ε
    change χ.val 1 * ξ (R.rightHom 1) / μ.val (X.inl ε) = _
    rw [μ.property, map_one, map_one, map_one, one_mul, one_div]

end

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W] {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
  {S : Type w} [CommGroup S] [TopologicalSpace S]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}
  {tr tx : TwoCocycle ρ}

private theorem cancel_labels {A : Type*} [CommGroup A] (a b c d e f s t : A) :
    a * b * (s / t) * (c * d * t) / (e * f * s) = a * c / e * (b * d / f) := by
  rw [mul_mul_mul_comm (a * b), div_mul_cancel, mul_div_mul_right_eq_div,
    mul_mul_mul_comm a, mul_div_mul_comm]

private def classicalCocycle (r : ParameterCochain tr q) (u₁ : ParameterCochain tx q)
    (k : ParameterCochain (tr / tx) q) : ordinaryCocycles ρ q :=
  ⟨k.val * u₁.val / r.val, by
    intro a b
    simp only [ContinuousMap.div_apply, ContinuousMap.mul_apply, k.property, u₁.property,
      r.property, smul_div', smul_mul']
    exact cancel_labels _ _ _ _ _ _ (lCocycle tr (q a, q b)) (lCocycle tx (q a, q b))⟩

private theorem has_cochain (hd : BoundedCochainLifting ρ q) (t : TwoCocycle ρ) :
    Nonempty (ParameterCochain t q) := by
  obtain ⟨b, rfl⟩ := hd t
  exact ⟨(BoundedPairs.rep ρ q b).val.2, (BoundedPairs.rep ρ q b).property.2⟩

private theorem finite_character (heval : WeilEvaluationStatement.{u,v,w})
    (hd : BoundedCochainLifting ρ q) {n : ℕ}
    (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (ht : TorusCorrespondenceAt ρ q L hL hd x tr) (r : ParameterCochain tr q) :
    let U := universalTorusExtension ρ q L hL hd
    let R := torusExtension ρ q L hL hd x
    let f := toFinitePushout U (universalTorusCentral ρ q L hL hd) x
    ∃! χ, HasFiniteParameter R f r χ := by
  intro U R f
  obtain ⟨e, h, _⟩ := ht
  obtain ⟨b, hb⟩ := hd tr
  obtain ⟨z, hz, he⟩ := h r b hb
  let χ : GenuineCharacter R.inl := e (Quot.mk _ r)
  have hχ : HasFiniteParameter R f r χ := fun p =>
    ⟨b, z, hb, fun w => congrArg (AnalyticDual.character ρ) (hz w), he p⟩
  refine ⟨χ, hχ, ?_⟩
  intro χ' hχ'
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro a
  obtain ⟨p, hp⟩ := U.rightHom_surjective (R.rightHom a)
  obtain ⟨ε, hε⟩ := lift_eq R a (f p) hp.symm
  have hh : χ'.val (f p) = χ.val (f p) :=
    ((heval ρ q L hL hd).2 p).2.1 _ _ _ _ (hχ' p) (hχ p)
  rw [hε, map_mul, map_mul, χ'.property, χ.property, hh]

private theorem value_ratio (heval : WeilEvaluationStatement.{u,v,w})
    (hd : BoundedCochainLifting ρ q) (p : UniversalTorusCover ρ q L hL)
    (r : ParameterCochain tr q) (u₁ : ParameterCochain tx q) (k : ParameterCochain (tr / tx) q)
    (a b : ℂˣ) (ha : HasWeilValue p tr (fun w => AnalyticDual.character ρ (r.val w)) a)
    (hb : HasWeilValue p tx (fun w => AnalyticDual.character ρ (u₁.val w)) b) :
    HasWeilValue p (tr / tx) (fun w => AnalyticDual.character ρ (k.val w))
      (a * L (classicalCocycle r u₁ k) p.val.1 / b) := by
  let z := classicalCocycle r u₁ k
  obtain ⟨ord, _, prod⟩ := (heval ρ q L hL hd).2 p
  have hm := (prod _ _ _ _ _ _ ha (ord z)).1
  rw [mul_one] at hm
  have hv := (prod _ _ _ _ _ _ hm hb).2
  have he : (fun w => AnalyticDual.character ρ (r.val w)) *
      (fun w => AnalyticDual.character ρ (z.val w)) /
      (fun w => AnalyticDual.character ρ (u₁.val w)) =
      fun w => AnalyticDual.character ρ (k.val w) := by
    funext w
    change r.val w * (k.val w * u₁.val w / r.val w) / u₁.val w = k.val w
    rw [mul_comm (r.val w), div_mul_cancel, mul_div_cancel_right]
  rw [he] at hv
  exact hv

end

/-- Comparison on the entire fibre product, with the relative character specified by `k`. -/
theorem relativeCharacter : RelativeCharacterStatement.{u,v,w} := by
  intro heval Γ M _ _ _ W _ _ ρ q S _ _ L hL hd ht n _ x y tr tx hx hy U R X f g h
  obtain ⟨hR, _, _, hr⟩ := ht.2.2.2.2 n x
  have hc : Continuous R.rightHom := hR.isOpenQuotientMap.continuous
  have hχ := finite_character heval hd x (hr tr hx).2
  have hμ := finite_character heval hd y (((ht.2.2.2.2 n y).2.2.2 tx hy).2)
  have unique (k : ParameterCochain (tr / tx) q) (I J)
      (hi : HasRelativeParameter R X h k I) (hj : HasRelativeParameter R X h k J) : I = J := by
    apply ContinuousMonoidHom.ext
    intro a
    obtain ⟨p, hp⟩ := U.rightHom_surjective (R.rightHom a.val.1)
    apply same_fibre R X I J hi.1 hj.1 a (h p) hp.symm
    exact ((heval ρ q L hL hd).2 p).2.1 _ _ _ _ (hi.2 p) (hj.2 p)
  have make (r : ParameterCochain tr q) (u₁ : ParameterCochain tx q)
      (k : ParameterCochain (tr / tx) q) (χ μ)
      (hχ' : HasFiniteParameter R f r χ) (hμ' : HasFiniteParameter X g u₁ μ) :
      HasRelativeParameter R X h k
        (comparisonCharacter R X hc χ μ (L (classicalCocycle r u₁ k))) := by
    refine ⟨comparison_kernels _ _ _ _ _ _, ?_⟩
    intro p
    exact value_ratio heval hd p r u₁ k _ _ (hχ' p) (hμ' p)
  refine ⟨hχ, hμ, ?_, ?_⟩
  · intro k
    obtain ⟨r⟩ := has_cochain hd tr
    obtain ⟨u₁⟩ := has_cochain hd tx
    obtain ⟨χ, hχ'⟩ := (hχ r).exists
    obtain ⟨μ, hμ'⟩ := (hμ u₁).exists
    have hi := make r u₁ k χ μ hχ' hμ'
    exact ⟨_, hi, fun J hj => unique k J _ hj hi⟩
  · intro r u₁ k
    refine ⟨classicalCocycle r u₁ k, fun _ => rfl, ?_⟩
    intro χ μ I hχ' hμ' hi p
    rw [unique k I _ hi (make r u₁ k χ μ hχ' hμ')]
    exact (div_mul_cancel _ _).symm

end Langlands.Endoscopy.Cover
