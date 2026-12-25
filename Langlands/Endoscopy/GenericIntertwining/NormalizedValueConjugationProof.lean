import Langlands.Endoscopy.GenericIntertwining.NormalizedValueConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.NormalizedValueUniqueProof

/-! # Proof of the conjugation of normalized values

Normalized values transport along any family of equivalences
`Φ_s : I_Q(π_s) ≃ I_{Q₁}(π'_s)` that preserve flat families in both directions and carry
`J_s` to `J'_s` and `r_s` to `r'_s` (`SameLeviFamily.IsNormalizedValue.transport`). Left
translation by `x̃ ∈ K` is such a family, and so is its inverse. The values of `J` and `J'`
therefore exist together, and when they exist the uniqueness of normalized values on `S`
(`SameLeviFamily.IsNormalizedValue.eq_of_isNormalizedValue`) identifies the chosen value of
`J` with the transport back of the chosen value of `J'`.
-/

noncomputable section

open Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]

/-- Normalized values transport along a family of equivalences
`Φ_s : I_Q(π_s) ≃ I_{Q₁}(π'_s)`, indexed by a relation `T Q Q₁` that is injective in `Q`
and reaches every `Q₁ ∈ S'` from `S`, preserving flat families in both directions and
carrying `J_s` to `J'_s` and `r_s` to `r'_s` on `S`. -/
theorem SameLeviFamily.IsNormalizedValue.transport {M M' : Subgroup G} {K : Subgroup G}
    {S : Set (LeviParabolic M)} {S' : Set (LeviParabolic M')}
    {π : Λ → Representation ℂ M V} {π' : Λ → Representation ℂ M' V}
    {J : ∀ s, SameLeviFamily M (π s)} {J' : ∀ s, SameLeviFamily M' (π' s)}
    {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}
    {r' : Λ → LeviParabolic M' → LeviParabolic M' → ℂ} {s₀ : Λ}
    (T : LeviParabolic M → LeviParabolic M' → Prop)
    (Φ : ∀ s Q Q₁, T Q Q₁ → (Q.toParabolic.ind (π s)).Equiv (Q₁.toParabolic.ind (π' s)))
    (hinj : ∀ Q Q' Q₁, T Q Q₁ → T Q' Q₁ → Q = Q')
    (hpre : ∀ Q₁ ∈ S', ∃ Q ∈ S, T Q Q₁)
    (hflat : ∀ Q Q₁ (h : T Q Q₁) (f : ∀ s, Q.toParabolic.sections (π s)),
      Q.Flat K π f → Q₁.Flat K π' (fun s => Φ s Q Q₁ h (f s)))
    (hflat' : ∀ Q Q₁ (h : T Q Q₁) (f : ∀ s, Q₁.toParabolic.sections (π' s)),
      Q₁.Flat K π' f → Q.Flat K π (fun s => (Φ s Q Q₁ h).symm (f s)))
    (hJ : ∀ s, ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q₁ Q₁' (h : T Q Q₁) (h' : T Q' Q₁'),
      (Φ s Q' Q₁' h').toIntertwiningMap.comp (J s Q Q') =
        (J' s Q₁ Q₁').comp (Φ s Q Q₁ h).toIntertwiningMap)
    (hr : ∀ s, ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q₁ Q₁', T Q Q₁ → T Q' Q₁' → r s Q Q' = r' s Q₁ Q₁')
    {R : SameLeviFamily M (π s₀)} (hR : SameLeviFamily.IsNormalizedValue K S π J r s₀ R) :
    ∃ R' : SameLeviFamily M' (π' s₀), SameLeviFamily.IsNormalizedValue K S' π' J' r' s₀ R' ∧
      ∀ Q Q' Q₁ Q₁' (h : T Q Q₁) (h' : T Q' Q₁'), Q₁ ∈ S' → Q₁' ∈ S' →
        (Φ s₀ Q' Q₁' h').toIntertwiningMap.comp (R Q Q') =
          (R' Q₁ Q₁').comp (Φ s₀ Q Q₁ h).toIntertwiningMap := by
  classical
  obtain ⟨R'', hhol, hval, U, hU, O, hO, hOU, hUO, hJO⟩ := hR
  let C : ∀ s, SameLeviFamily M' (π' s) := fun s Q₁ Q₁' =>
    if hc : (∃ Q, T Q Q₁) ∧ (∃ Q', T Q' Q₁') then
      (Φ s _ _ hc.2.choose_spec).toIntertwiningMap.comp
        ((R'' s hc.1.choose hc.2.choose).comp (Φ s _ _ hc.1.choose_spec).symm.toIntertwiningMap)
    else 0
  have hC : ∀ s Q Q' Q₁ Q₁' (h : T Q Q₁) (h' : T Q' Q₁') v,
      C s Q₁ Q₁' v = Φ s Q' Q₁' h' (R'' s Q Q' ((Φ s Q Q₁ h).symm v)) := by
    intro s Q Q' Q₁ Q₁' h h' v
    have hc : (∃ Q, T Q Q₁) ∧ (∃ Q', T Q' Q₁') := ⟨⟨Q, h⟩, ⟨Q', h'⟩⟩
    have aux : ∀ (A B : LeviParabolic M) (hA : T A Q₁) (hB : T B Q₁'),
        Φ s B Q₁' hB (R'' s A B ((Φ s A Q₁ hA).symm v)) =
          Φ s Q' Q₁' h' (R'' s Q Q' ((Φ s Q Q₁ h).symm v)) := by
      intro A B hA hB
      obtain rfl := hinj _ _ _ hA h
      obtain rfl := hinj _ _ _ hB h'
      rfl
    have e : C s Q₁ Q₁' = (Φ s _ _ hc.2.choose_spec).toIntertwiningMap.comp
        ((R'' s hc.1.choose hc.2.choose).comp
          (Φ s _ _ hc.1.choose_spec).symm.toIntertwiningMap) :=
      dite_eq_left hc
    rw [e, Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.coe_toIntertwiningMap]
    exact aux hc.1.choose hc.2.choose hc.1.choose_spec hc.2.choose_spec
  refine ⟨C s₀, ⟨C, ?_, fun Q₁ _ Q₁' _ => rfl, U, hU, O, hO, hOU, hUO, ?_⟩, ?_⟩
  · intro Q₁ hQ₁ Q₁' hQ₁' f₁ hf₁
    obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
    obtain ⟨Q', hQ'S, h'⟩ := hpre Q₁' hQ₁'
    obtain ⟨n, a, hh, ha, hhf, hev⟩ :=
      hhol Q hQS Q' hQ'S (fun s => (Φ s Q Q₁ h).symm (f₁ s)) (hflat' Q Q₁ h f₁ hf₁)
    refine ⟨n, a, fun i s => Φ s Q' Q₁' h' (hh i s), ha,
      fun i => hflat Q' Q₁' h' (hh i) (hhf i), ?_⟩
    filter_upwards [hev] with s hs
    rw [hC s Q Q' Q₁ Q₁' h h', hs, map_sum]
    simp only [map_smul]
  · intro s hs Q₁ hQ₁ Q₁' hQ₁'
    obtain ⟨Q, hQS, h⟩ := hpre Q₁ hQ₁
    obtain ⟨Q', hQ'S, h'⟩ := hpre Q₁' hQ₁'
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    have hJv := DFunLike.congr_fun (hJ s Q hQS Q' hQ'S Q₁ Q₁' h h') ((Φ s Q Q₁ h).symm v)
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply] at hJv
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.smul_apply]
    rw [hC s Q Q' Q₁ Q₁' h h', hJO s hs Q hQS Q' hQ'S, Representation.IntertwiningMap.smul_apply,
      map_smul, hJv, hr s Q hQS Q' hQ'S Q₁ Q₁' h h']
  · intro Q Q' Q₁ Q₁' h h' hQ₁ hQ₁'
    have hmem : ∀ A A₁, T A A₁ → A₁ ∈ S' → A ∈ S := by
      intro A A₁ hA hA₁
      obtain ⟨A₂, hA₂, h₂⟩ := hpre A₁ hA₁
      rw [hinj _ _ _ hA h₂]
      exact hA₂
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap]
    rw [hC s₀ Q Q' Q₁ Q₁' h h', Representation.Equiv.symm_apply_apply,
      hval Q (hmem _ _ h hQ₁) Q' (hmem _ _ h' hQ₁')]

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A parabolic decomposition with Levi `M` is determined by its parabolic subgroup and its
unipotent radical. -/
theorem LeviParabolic.ext_of_eq {M : Subgroup G} {Q Q' : LeviParabolic M} (hP : Q.P = Q'.P)
    (hN : Q.N = Q'.N) : Q = Q' := by
  cases Q
  cases Q'
  cases hP
  cases hN
  rfl

section Lift

variable {D E : Parabolic G} {x : Lift D E}

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A lift transports at most one parabolic decomposition onto a given one. -/
theorem Lift.Transports.inj {Q Q' : LeviParabolic D.M} {Q₁ : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁) : Q = Q' :=
  LeviParabolic.ext_of_eq (Subgroup.ext fun g => (h.parabolic g).trans (h'.parabolic g).symm)
    (Subgroup.ext fun g => (h.radical g).trans (h'.radical g).symm)

omit [LocallyCompactSpace G] [NonarchimedeanGroup G] in
/-- A lift transports a parabolic decomposition onto at most one parabolic decomposition. -/
theorem Lift.Transports.unique {Q : LeviParabolic D.M} {Q₁ Q₂ : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (h' : x.Transports Q Q₂) : Q₁ = Q₂ := by
  refine LeviParabolic.ext_of_eq (Subgroup.ext fun g => ?_) (Subgroup.ext fun g => ?_)
  · have e := (h.parabolic (x.rep⁻¹ * g * x.rep)).symm.trans (h'.parabolic (x.rep⁻¹ * g * x.rep))
    simpa [mul_assoc] using e
  · have e := (h.radical (x.rep⁻¹ * g * x.rep)).symm.trans (h'.radical (x.rep⁻¹ * g * x.rep))
    simpa [mul_assoc] using e

/-- Left translation `L(x̃) f (g) = f(x̃⁻¹ g)`. -/
theorem Lift.Transports.conjugator_left_eval {Q : LeviParabolic D.M} {Q₁ : LeviParabolic E.M}
    (h : x.Transports Q Q₁) (π : Representation ℂ D.M V) (f : Q.toParabolic.sections π)
    (g : G) :
    Q₁.toParabolic.eval (x.act π) (h.conjugator.left π f) g =
      Q.toParabolic.eval π f (x.rep⁻¹ * g) :=
  rfl

/-- The inverse of left translation: `L(x̃)⁻¹ f (y) = f(x̃ y)`. -/
theorem Lift.Transports.conjugator_left_symm_eval {Q : LeviParabolic D.M}
    {Q₁ : LeviParabolic E.M} (h : x.Transports Q Q₁) (π : Representation ℂ D.M V)
    (f : Q₁.toParabolic.sections (x.act π)) (y : G) :
    Q.toParabolic.eval π ((h.conjugator.left π).symm f) y =
      Q₁.toParabolic.eval (x.act π) f (x.rep * y) := by
  rw [← Representation.Equiv.apply_symm_apply (h.conjugator.left π) f,
    h.conjugator_left_eval, inv_mul_cancel_left, Representation.Equiv.symm_apply_apply]

omit [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] in
/-- Left translation by `x̃ ∈ K` preserves families that are flat for `K`. -/
theorem Lift.Transports.flat_left {Q : LeviParabolic D.M} {Q₁ : LeviParabolic E.M}
    {K : Subgroup G} (hx : x.rep ∈ K) (h : x.Transports Q Q₁) {π : Λ → Representation ℂ D.M V}
    {f : ∀ s, Q.toParabolic.sections (π s)} (hf : Q.Flat K π f) :
    Q₁.Flat K (fun s => x.act (π s)) (fun s => h.conjugator.left (π s) (f s)) := by
  intro s s' k hk
  rw [h.conjugator_left_eval, h.conjugator_left_eval]
  exact hf s s' _ (K.mul_mem (K.inv_mem hx) hk)

omit [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] in
/-- The inverse of left translation by `x̃ ∈ K` preserves families that are flat for `K`. -/
theorem Lift.Transports.flat_left_symm {Q : LeviParabolic D.M} {Q₁ : LeviParabolic E.M}
    {K : Subgroup G} (hx : x.rep ∈ K) (h : x.Transports Q Q₁) {π : Λ → Representation ℂ D.M V}
    {f : ∀ s, Q₁.toParabolic.sections (x.act (π s))}
    (hf : Q₁.Flat K (fun s => x.act (π s)) f) :
    Q.Flat K π (fun s => (h.conjugator.left (π s)).symm (f s)) := by
  intro s s' k hk
  rw [h.conjugator_left_symm_eval, h.conjugator_left_symm_eval]
  exact hf s s' _ (K.mul_mem hx hk)

end Lift

/-- **Conjugation of normalized values.** -/
theorem normalizedValueConjugation : NormalizedValueConjugationStatement.{u, v, w} := by
  intro G _ _ _ _ V _ _ Λ _ _ D E x K S S' π J J' r r' s₀ hx hK hflat hS hto hfrom hJ hr
  classical
  let Φ : ∀ s (Q : LeviParabolic D.M) (Q₁ : LeviParabolic E.M), x.Transports Q Q₁ →
      (Q.toParabolic.ind (π s)).Equiv (Q₁.toParabolic.ind (x.act (π s))) :=
    fun s _ _ h => h.conjugator.left (π s)
  have hleft : ∀ s Q Q₁ (h : x.Transports Q Q₁),
      h.left (π s) 1 = (Φ s Q Q₁ h).toIntertwiningMap := fun _ _ _ _ => one_smul ℂ _
  have hJΦ : ∀ s, ∀ Q ∈ S, ∀ Q' ∈ S, ∀ Q₁ Q₁' (h : x.Transports Q Q₁)
      (h' : x.Transports Q' Q₁'), (Φ s Q' Q₁' h').toIntertwiningMap.comp (J s Q Q') =
        (J' s Q₁ Q₁').comp (Φ s Q Q₁ h).toIntertwiningMap := by
    intro s Q hQ Q' hQ' Q₁ Q₁' h h'
    rw [← hleft, ← hleft]
    exact hJ s Q hQ Q' hQ' Q₁ Q₁' h h'
  have hpre : ∀ Q₁ ∈ S', ∃ Q ∈ S, x.Transports Q Q₁ := fun Q₁ hQ₁ => by
    obtain ⟨Q, h⟩ := hfrom Q₁ hQ₁
    exact ⟨Q, (hS Q Q₁ h).mpr hQ₁, h⟩
  have himg : ∀ Q ∈ S, ∃ Q₁ ∈ S', x.Transports Q Q₁ := fun Q hQ => by
    obtain ⟨Q₁, h⟩ := hto Q hQ
    exact ⟨Q₁, (hS Q Q₁ h).mp hQ, h⟩
  have hJrev : ∀ s, ∀ Q₁ ∈ S', ∀ Q₁' ∈ S', ∀ Q Q' (h : x.Transports Q Q₁)
      (h' : x.Transports Q' Q₁'), (Φ s Q' Q₁' h').symm.toIntertwiningMap.comp (J' s Q₁ Q₁') =
        (J s Q Q').comp (Φ s Q Q₁ h).symm.toIntertwiningMap := by
    intro s Q₁ hQ₁ Q₁' hQ₁' Q Q' h h'
    refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
    have e := DFunLike.congr_fun (hJΦ s Q ((hS Q Q₁ h).mpr hQ₁) Q' ((hS Q' Q₁' h').mpr hQ₁')
      Q₁ Q₁' h h') ((Φ s Q Q₁ h).symm v)
    simp only [Representation.IntertwiningMap.comp_apply,
      Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.apply_symm_apply] at e
    simp only [Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap]
    rw [← e, Representation.Equiv.symm_apply_apply]
  have hrrev : ∀ s, ∀ Q₁ ∈ S', ∀ Q₁' ∈ S', ∀ Q Q', x.Transports Q Q₁ →
      x.Transports Q' Q₁' → r' s Q₁ Q₁' = r s Q Q' :=
    fun s Q₁ hQ₁ Q₁' hQ₁' Q Q' h h' =>
      (hr s Q ((hS Q Q₁ h).mpr hQ₁) Q' ((hS Q' Q₁' h').mpr hQ₁') Q₁ Q₁' h h').symm
  have bwd : ∀ R' : SameLeviFamily E.M (x.act (π s₀)),
      SameLeviFamily.IsNormalizedValue K S' (fun s => x.act (π s)) J' r' s₀ R' →
      ∃ R : SameLeviFamily D.M (π s₀), SameLeviFamily.IsNormalizedValue K S π J r s₀ R ∧
        ∀ Q₁ Q₁' Q Q' (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁'), Q ∈ S → Q' ∈ S →
          (Φ s₀ Q' Q₁' h').symm.toIntertwiningMap.comp (R' Q₁ Q₁') =
            (R Q Q').comp (Φ s₀ Q Q₁ h).symm.toIntertwiningMap :=
    fun R' hR' => SameLeviFamily.IsNormalizedValue.transport (fun Q₁ Q => x.Transports Q Q₁)
      (fun s Q₁ Q h => (Φ s Q Q₁ h).symm) (fun _ _ _ h h' => h.unique h') himg
      (fun _ _ h _ hf => h.flat_left_symm hx hf) (fun _ _ h _ hf => h.flat_left hx hf)
      hJrev hrrev hR'
  intro Q Q' Q₁ Q₁' h h'
  rw [hleft, hleft]
  by_cases hex : ∃ R, SameLeviFamily.IsNormalizedValue K S π J r s₀ R
  · obtain ⟨R₁, hR₁, -⟩ := SameLeviFamily.IsNormalizedValue.transport x.Transports Φ
      (fun _ _ _ h h' => h.inj h') hpre (fun _ _ h _ hf => h.flat_left hx hf)
      (fun _ _ h _ hf => h.flat_left_symm hx hf) hJΦ hr hex.choose_spec
    have hex' : ∃ R', SameLeviFamily.IsNormalizedValue K S' (fun s => x.act (π s)) J' r' s₀ R' :=
      ⟨R₁, hR₁⟩
    obtain ⟨R₂, hR₂, hrel⟩ := bwd _ hex'.choose_spec
    simp only [SameLeviFamily.normalizedValue, dite_eq_left hex, dite_eq_left hex',
      SameLeviFamily.extendByZero]
    by_cases hQ : Q ∈ S ∧ Q' ∈ S
    · have hQ₁ : Q₁ ∈ S' ∧ Q₁' ∈ S' := ⟨(hS Q Q₁ h).mp hQ.1, (hS Q' Q₁' h').mp hQ.2⟩
      rw [ite_eq_left hQ, ite_eq_left hQ₁, ← SameLeviFamily.IsNormalizedValue.eq_of_isNormalizedValue
        hR₂ hK hflat hex.choose_spec Q hQ.1 Q' hQ.2]
      have e := hrel Q₁ Q₁' Q Q' h h' hQ.1 hQ.2
      refine Representation.IntertwiningMap.ext (LinearMap.ext fun v => ?_)
      have ev := DFunLike.congr_fun e (Φ s₀ Q Q₁ h v)
      simp only [Representation.IntertwiningMap.comp_apply,
        Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply] at ev
      simp only [Representation.IntertwiningMap.toLinearMap_apply,
        Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap]
      rw [← ev, Representation.Equiv.apply_symm_apply]
    · have hQ₁ : ¬(Q₁ ∈ S' ∧ Q₁' ∈ S') := fun hQ₁ =>
        hQ ⟨(hS Q Q₁ h).mpr hQ₁.1, (hS Q' Q₁' h').mpr hQ₁.2⟩
      rw [ite_eq_right hQ, ite_eq_right hQ₁, Representation.IntertwiningMap.comp_zero,
        Representation.IntertwiningMap.zero_comp]
  · have hex' : ¬∃ R', SameLeviFamily.IsNormalizedValue K S' (fun s => x.act (π s)) J' r' s₀ R' :=
      fun ⟨R', hR'⟩ => hex ((bwd R' hR').imp fun _ hR => hR.1)
    simp only [SameLeviFamily.normalizedValue, dite_eq_right hex, dite_eq_right hex',
      Representation.IntertwiningMap.comp_zero, Representation.IntertwiningMap.zero_comp]

end Langlands.Endoscopy.GenericIntertwining
