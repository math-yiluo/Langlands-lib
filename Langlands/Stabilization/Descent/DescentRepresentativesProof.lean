import Langlands.Stabilization.Descent.DescentRepresentatives

/-! # Finite conjugacy covers and local conditions on double classes -/

namespace Langlands.Stabilization.Descent

open Global Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

namespace DescentPlaces

variable {F : Type} [Field F] [NumberField F] (P : DescentPlaces F) (V : Finset (Place F))

private lemma same_profile (y z : P.D.Y) (e : P.D.doubleClass y = P.D.doubleClass z) :
    P.profile V y = P.profile V z := by
  obtain ⟨_, ⟨a, rfl⟩, g, hg, he⟩ := DoubleCoset.eq.mp e
  funext v
  let r := P.r v.val
  apply Subtype.ext
  apply DoubleCoset.eq.mpr
  refine ⟨_, ⟨r.i a, rfl⟩, r.g g, ?_, ?_⟩
  · intro σ
    rw [← r.hg, hg (r.ρ σ)]
  · change r.g z.val = (P.E v.val).j (r.i a) * r.g y.val * r.g g
    rw [he, map_mul, map_mul, r.square]

private lemma finite_classes {X : Type} [MulAction P.G X] (η : X)
    (hindex : (P.D.j.range.subgroupOf (MulAction.stabilizer P.G η)).FiniteIndex)
    (X₀ : Finset P.D.Y) (h : ∀ y ∈ P.outside V, ∃ z ∈ X₀, ∃ g ∈ fixedGroup P.Γ P.G,
      y.val⁻¹ • η = g • (z.val⁻¹ • η)) : (P.D.doubleClass '' P.outside V).Finite := by
  let Z := MulAction.stabilizer P.G η
  let N := P.D.j.range.subgroupOf Z
  let f := fun x : X₀ × (Z ⧸ N) =>
    DoubleCoset.mk P.D.j.range (fixedGroup P.Γ P.G) ((x.2.out.val)⁻¹ * x.1.val.val)
  apply (Set.finite_range f).subset
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, hz, g, hg, he⟩ := h y hy
  have hp : z.val * g⁻¹ * y.val⁻¹ ∈ Z := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul, he, mul_smul, inv_smul_smul, smul_inv_smul]
  let p : Z := ⟨_, hp⟩
  refine ⟨(⟨z, hz⟩, (p : Z ⧸ N)), Eq.symm (DoubleCoset.eq.mpr ?_)⟩
  obtain ⟨a, ha⟩ := QuotientGroup.mk_out_eq_mul N p
  refine ⟨a.val.val⁻¹, P.D.j.range.inv_mem a.property, g, hg, ?_⟩
  change (Quotient.out (p : Z ⧸ N)).val⁻¹ * z.val = _
  rw [ha, Subgroup.coe_mul]
  change ((z.val * g⁻¹ * y.val⁻¹) * a.val.val)⁻¹ * z.val = _
  group

private lemma restrict_reps {R : Finset P.D.Y} (h : P.Represents V R)
    (b : P.Profile V → Prop) :
    Set.BijOn P.D.doubleClass {y | y ∈ R ∧ b (P.profile V y)}
      (P.D.doubleClass '' {y | y ∈ P.outside V ∧ b (P.profile V y)}) := by
  refine ⟨fun y hy => ⟨y, ⟨h.1 hy.1, hy.2⟩, rfl⟩, fun _ hy _ hz => h.2.2.1 hy.1 hz.1, ?_⟩
  rintro _ ⟨y, ⟨hy, hb⟩, rfl⟩
  obtain ⟨z, hz, ez⟩ := h.2.2.2 ⟨y, hy, rfl⟩
  exact ⟨z, ⟨hz, (P.same_profile V z y ez).symm ▸ hb⟩, ez⟩

private lemma relevant_iff {A : ∀ v, Set (P.Local v)} (ha : P.GoodAway V A)
    (y : P.D.Y) (hy : y ∈ P.outside V) : P.Relevant A y ↔ P.RelevantAt V A (P.profile V y) := by
  refine ⟨fun h v => h v.val, fun h v => ?_⟩
  by_cases hv : v ∈ V
  · exact h ⟨v, hv⟩
  obtain ⟨k, hk, a, g, hg, e⟩ := hy v hv
  have he : (⟨(P.E v).doubleClass k, k, rfl⟩ : P.Local v) = P.atPlace v y :=
    Subtype.ext (DoubleCoset.eq.mpr ⟨_, ⟨a, rfl⟩, g, hg, e⟩)
  exact he ▸ ha v hv k hk

end DescentPlaces

theorem descentRepresentatives : DescentRepresentativesStatement := by
  classical
  intro F _ _ P V X _ η hi hindex h
  obtain ⟨X₀, hX⟩ := h
  have hf := P.finite_classes V η hindex X₀ hX
  refine ⟨?_, hf, ?_, ?_⟩
  · intro y z e
    refine ⟨P.same_profile V y z e, ?_⟩
    obtain ⟨a, ha, g, hg, he⟩ := DoubleCoset.eq.mp e
    refine ⟨g, hg, ?_⟩
    have hη := MulAction.mem_stabilizer_iff.mp (hi (P.D.j.range.inv_mem ha))
    rw [he, mul_inv_rev, mul_inv_rev, mul_smul, smul_inv_smul, mul_smul, hη]
  · have hs : Set.SurjOn P.D.doubleClass (P.outside V) (P.D.doubleClass '' P.outside V) :=
      Set.Subset.rfl
    obtain ⟨R, hR, hiR, e⟩ := hs.exists_subset_injOn_image_eq
    have hfin := Set.Finite.of_finite_image (e.symm ▸ hf : (P.D.doubleClass '' R).Finite) hiR
    refine ⟨hfin.toFinset, ?_⟩
    unfold DescentPlaces.Represents
    rw [Set.Finite.coe_toFinset]
    exact ⟨hR, e ▸ hiR.bijOn_image⟩
  · intro R hR
    refine ⟨fun x => P.restrict_reps V hR (fun z => z = x), fun A ha => ?_⟩
    have hr := P.relevant_iff V ha
    refine ⟨hr, ?_⟩
    have e : {y | y ∈ P.outside V ∧ P.Relevant A y} =
        {y | y ∈ P.outside V ∧ P.RelevantAt V A (P.profile V y)} :=
      Set.ext fun y => and_congr_right (hr y)
    rw [e]
    exact P.restrict_reps V hR (P.RelevantAt V A)

end Langlands.Stabilization.Descent
