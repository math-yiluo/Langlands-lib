import Langlands.Ngo.Counting.ModelTransport

namespace Langlands.Ngo.Counting

open MeasureTheory MulAction TwistedCoset QuotientIntegration Endoscopy.ActionOrbital

universe u v w t r s

section

variable {F : Type u} [Group F] [TopologicalSpace F] {X : Type v} [MulAction F X]
  {x : X} {K : Subgroup F} {U : Set X}
  {G : Type w} [Group G] [TopologicalSpace G] {Y : Type t} [MulAction G Y]
  {y : Y} {L : Subgroup G} {V : Set Y}
  (e : F ≃ₜ* G) (hH : ∀ a, e a ∈ stabilizer G y ↔ a ∈ stabilizer F x)
  (hK : ∀ a, e a ∈ L ↔ a ∈ K)
  (hU : ∀ a, (e a)⁻¹ • y ∈ V ↔ a⁻¹ • x ∈ U)

include hK hU in
private theorem moveLocus :
    ∃ d : ↥(locus K x U) ≃ ↥(locus L y V),
      ∀ a : F, ∀ m n, a • m.val = n.val ↔ e a • (d m).val = (d n).val := by
  let q : F ⧸ K ≃ₜ G ⧸ L := Homeomorph.Quotient.congr e.toHomeomorph (by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change a⁻¹ * b ∈ K ↔ (e a)⁻¹ * e b ∈ L
    rw [← map_inv, ← map_mul, hK])
  have hq (b : F) : q (QuotientGroup.mk b) = QuotientGroup.mk (e b) := rfl
  have hmem (z : F ⧸ K) : z ∈ locus K x U ↔ q z ∈ locus L y V := by
    constructor
    · rintro ⟨b, rfl, hb⟩
      exact ⟨e b, (hq b).symm, (hU b).mpr hb⟩
    · rintro ⟨b, hb, h⟩
      obtain ⟨b, rfl⟩ := e.surjective b
      exact ⟨b, q.injective ((hq b).trans hb), (hU b).mp h⟩
  refine ⟨Equiv.subtypeEquiv q.toEquiv hmem, ?_⟩
  intro a m n
  change a • m.val = n.val ↔ e a • q m.val = q n.val
  have hact (z : F ⧸ K) : q (a • z) = e a • q z := by
    induction z using Quotient.inductionOn with
    | h b =>
      change QuotientGroup.mk (e (a * b)) = (QuotientGroup.mk (e a * e b) : G ⧸ L)
      rw [map_mul]
  rw [← hact, q.injective.eq_iff]

include hH hK hU in
private theorem moveTransversal {S : Finset F} (hS : IsUnitTransversal F x K U S) :
    ∃ T, IsUnitTransversal G y L V T := by
  classical
  have hmem (a b : F) :
      Quotient.mk _ (e b) ∈ cosetImage (stabilizer G y) L (e a) ↔
        Quotient.mk _ b ∈ cosetImage (stabilizer F x) K a := by
    rw [mem_cosetImage_iff, mem_cosetImage_iff]
    constructor
    · rintro ⟨⟨h, hh⟩, hmem⟩
      obtain ⟨h, rfl⟩ := e.surjective h
      refine ⟨⟨h, (hH h).mp hh⟩, (hK _).mp ?_⟩
      rw [map_mul, map_inv, map_mul]
      exact hmem
    · rintro ⟨h, hh⟩
      refine ⟨⟨e h.val, (hH _).mpr h.property⟩, ?_⟩
      simpa only [map_mul, map_inv] using (hK _).mpr hh
  refine ⟨S.image e, ?_, ?_⟩
  · intro a ha b hb hne
    obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hb
    apply Set.disjoint_left.mpr
    intro z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨z, rfl⟩ := e.surjective z
      exact fun h₁ h₂ => Set.disjoint_left.mp (hS.1 haS hbS (fun h => hne (congrArg e h)))
        ((hmem a z).mp h₁) ((hmem b z).mp h₂)
  · intro b
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [hU, hS.2]
    constructor
    · rintro ⟨a, ha, h⟩
      exact ⟨e a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, (hmem a b).mpr h⟩
    · rintro ⟨a, ha, h⟩
      obtain ⟨a, haS, rfl⟩ := Finset.mem_image.mp ha
      exact ⟨a, haS, (hmem a b).mp h⟩

variable [IsTopologicalGroup F] [MeasurableSpace F] [BorelSpace F]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

include hH hK hU in
private theorem moveModel
    (q : LeftQuotient (stabilizer F x) ≃ₜ LeftQuotient (stabilizer G y))
    (hq : ∀ a, q (Quotient.mk _ a) = Quotient.mk _ (e a))
    [MeasurableSpace (LeftQuotient (stabilizer F x))]
    [BorelSpace (LeftQuotient (stabilizer F x))]
    [MeasurableSpace (LeftQuotient (stabilizer G y))]
    [BorelSpace (LeftQuotient (stabilizer G y))]
    {dg : Measure F} {ν : Measure (LeftQuotient (stabilizer F x))} {c : ℝ}
    {P : Type r} [Group P] {M : Type s} [MulAction P M]
    {σ : P ≃* P} {τ : M ≃ M} {p : P}
    (h : IsOrbitalModel σ τ p x K U dg c ν) :
    IsOrbitalModel σ τ p y L V (Measure.map e dg) c (Measure.map q ν) := by
  obtain ⟨hcl, ⟨S, hS⟩, _, dt, hr, hdt, hν, ρ, ho, hc, hv, hρ, d, hd⟩ := h
  let H := stabilizer F x
  let J := stabilizer G y
  let f := subgroupContinuousMulEquiv e H J hH
  have hf (a : H) : (f a).val = e a.val := rfl
  have hclosed : IsClosed (J : Set G) := by
    have hj : (J : Set G) = e.symm ⁻¹' (H : Set F) := by
      ext b
      have h := hH (e.symm b)
      rw [e.apply_symm_apply] at h
      exact h
    rw [hj]
    exact hcl.preimage e.symm.continuous
  let ρ' := ρ.comp f.symm.toMonoidHom
  have hp (a : H) : ρ' (f a) = ρ a := congrArg ρ (f.symm_apply_apply a)
  have hpre : f ⁻¹' (ρ'.ker : Set J) = (ρ.ker : Set H) := by
    ext a
    change ρ' (f a) = 1 ↔ ρ a = 1
    rw [hp]
  have him : f '' (ρ.ker : Set H) = (ρ'.ker : Set J) := by
    rw [← hpre, Set.image_preimage_eq _ f.surjective]
  have ho' : IsOpen (ρ'.ker : Set J) := him ▸ f.toHomeomorph.isOpenMap _ ho
  refine ⟨hclosed, moveTransversal e hH hK hU hS, inferInstance, Measure.map f dt,
    isMulRightInvariant_map f dt, f.isHaarMeasure_map dt,
    isCompatible_map_equiv e H J f hf q hq dg dt ν hν, ρ', ho', him ▸ hc.image f.continuous,
    ?_, ?_, ?_⟩
  · have hm : Measurable (f : H → J) := f.continuous.measurable
    unfold Measure.real at hv ⊢
    rw [Measure.map_apply hm ho'.measurableSet, hpre, hv]
  · intro b
    refine Iff.trans ?_ (hρ b)
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨f.symm a, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨f a, hp a⟩
  · obtain ⟨d', hd'⟩ := moveLocus e hK hU
    refine ⟨d.trans d', ?_⟩
    intro a m n
    obtain ⟨a, rfl⟩ := f.surjective a
    rw [hp, hd, hf]
    exact hd' a.val (d m) (d n)

end

/-- The comparison is reversible because the two pushes along the isomorphism
and its inverse cancel on both measures. -/
theorem modelTransport : ModelTransportStatement.{u,v,w,t,r,s} := by
  intro F _ _ _ _ _ X _ x K U G _ _ _ _ _ Y _ y L V e hH hK hU H J
  let q : LeftQuotient H ≃ₜ LeftQuotient J :=
    Homeomorph.Quotient.congr e.toHomeomorph (by
      intro a b
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change b * a⁻¹ ∈ H ↔ e b * (e a)⁻¹ ∈ J
      rw [← map_inv, ← map_mul]
      exact (hH _).symm)
  have hq (a : F) : q (Quotient.mk _ a) = Quotient.mk _ (e a) := rfl
  refine ⟨q, hq, ?_⟩
  intro _ _ _ _ dg ν c P _ M _ σ τ p
  refine ⟨moveModel e hH hK hU q hq, ?_⟩
  intro h
  have hH' (b : G) : e.symm b ∈ H ↔ b ∈ J := by
    have := (hH (e.symm b)).symm
    rw [e.apply_symm_apply] at this
    exact this
  have hK' (b : G) : e.symm b ∈ K ↔ b ∈ L := by
    simpa only [e.apply_symm_apply] using (hK (e.symm b)).symm
  have hU' (b : G) : (e.symm b)⁻¹ • x ∈ U ↔ b⁻¹ • y ∈ V := by
    simpa only [e.apply_symm_apply] using (hU (e.symm b)).symm
  have hq' (b : G) : q.symm (Quotient.mk _ b) = Quotient.mk _ (e.symm b) := rfl
  have ht := moveModel e.symm hH' hK' hU' q.symm hq' h
  have hm : Measurable (e : F → G) := e.continuous.measurable
  have hm' : Measurable (e.symm : G → F) := e.symm.continuous.measurable
  rw [Measure.map_map hm' hm, Measure.map_map q.symm.continuous.measurable q.continuous.measurable,
    show e.symm ∘ e = id from funext e.symm_apply_apply,
    show q.symm ∘ q = id from funext q.symm_apply_apply, Measure.map_id, Measure.map_id] at ht
  exact ht

end Langlands.Ngo.Counting
