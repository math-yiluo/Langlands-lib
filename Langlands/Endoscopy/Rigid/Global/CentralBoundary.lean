import Langlands.Endoscopy.Rigid.Global.CentralDefect

/-! # The connecting map for a central quotient

The lower row of the global rigid diagram in §3.6 of Kaletha, *Global
rigid inner forms*. The comparison of arbitrary lifts also gives a
lifting criterion with a prescribed defect representative.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CentralQuotient

open TwistedConjugacy StableOrbit

universe u v w t

section

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
  {G : Type w} [Group G] [MulDistribMulAction Γ G]
  {Q : Type t} [Group Q] [MulDistribMulAction Γ Q]
  (D : CentralQuotient Γ A G Q) {x : LocallyConstantH1 Γ Q}
  {b b' : Γ → G} {c d : discreteCocycles Γ A}

/-- Transporting a lift by twisted conjugation preserves its central defect. -/
theorem defect_conjugate (hc : D.HasDefect b c) (g : G) :
    D.HasDefect (fun σ => g⁻¹ * b σ * σ • g) c := by
  intro σ τ
  dsimp only
  rw [smul_mul', smul_mul', smul_inv', mul_smul, ← mul_assoc, ← mul_assoc,
    ← D.commute (c.val (σ, τ)) g⁻¹, mul_assoc g⁻¹, hc]
  group

/-- Multiplication of a lift by a central cochain changes its defect by the coboundary. -/
theorem defect_mul_iff (hc : D.HasDefect b c) (k : Γ → A) :
    D.HasDefect (fun σ => D.incl (k σ) * b σ) d ↔
      ∀ σ τ, d.val (σ, τ) * k (σ * τ) = k σ * (σ • k τ) * c.val (σ, τ) := by
  unfold HasDefect
  refine forall_congr' fun σ => forall_congr' fun τ => ?_
  rw [smul_mul', ← D.incl_smul, ← mul_assoc, mul_assoc (D.incl (k σ)),
    ← mul_assoc (b σ), D.commute _ (b σ), mul_assoc (D.incl (σ • k τ)), ← hc,
    ← mul_assoc (D.incl (σ • k τ)), ← mul_assoc (D.incl (k σ)),
    ← mul_assoc (D.incl (k σ)), mul_left_inj]
  simp only [← map_mul, D.injective.eq_iff]

theorem defect_class_eq (hb : D.Lifts x b) (hc : D.HasDefect b c)
    (hb' : D.Lifts x b') (hd : D.HasDefect b' d) : DiscreteH2.mk c = DiscreteH2.mk d := by
  obtain ⟨hl, z, hz, he⟩ := hb
  obtain ⟨hl', z', hz', he'⟩ := hb'
  obtain ⟨a, ha⟩ := Quotient.exact (hz.trans hz'.symm)
  obtain ⟨g, rfl⟩ := D.surjective a
  let t : Γ → G := fun σ => g⁻¹ * b σ * σ • g
  have ht : IsLocallyConstant t := ((IsLocallyConstant.const g⁻¹).mul hl).mul (D.smooth g)
  have hp (σ : Γ) : D.proj (t σ) = D.proj (b' σ) := by
    dsimp only [t]
    rw [map_mul, map_mul, map_inv, D.proj_smul, he, he', ha]
  obtain ⟨k, hk, h⟩ := D.liftKer (fun σ => b' σ * (t σ)⁻¹) (hl'.mul ht.inv)
    (fun σ => by rw [map_mul, map_inv, hp, mul_inv_cancel])
  have heq : b' = fun σ => D.incl (k σ) * t σ := by
    funext σ
    rw [h, inv_mul_cancel_right]
  rw [heq] at hd
  exact ((DiscreteH2.mk_eq_iff d c).mpr
    ⟨k, hk, (D.defect_mul_iff (D.defect_conjugate hc g) k).mp hd⟩).symm

variable [IsTopologicalGroup Γ]

theorem exists_lift_defect (x : LocallyConstantH1 Γ Q) :
    ∃ c, ∃ b, D.Lifts x b ∧ D.HasDefect b c := by
  obtain ⟨b, hb, h1⟩ := D.exists_lift x
  obtain ⟨c, hc⟩ := D.exists_defect hb h1
  exact ⟨c, b, hb, hc⟩

/-- The central connecting map on continuous first cohomology. -/
def boundary (x : LocallyConstantH1 Γ Q) : DiscreteH2 Γ A :=
  DiscreteH2.mk (D.exists_lift_defect x).choose

theorem boundary_eq (hb : D.Lifts x b) (hc : D.HasDefect b c) :
    D.boundary x = DiscreteH2.mk c := by
  obtain ⟨b', hb', hd⟩ := (D.exists_lift_defect x).choose_spec
  exact D.defect_class_eq hb' hd hb hc

/-- Lift with a prescribed representative of the boundary class. -/
theorem boundary_eq_iff (x : LocallyConstantH1 Γ Q) (d : discreteCocycles Γ A) :
    D.boundary x = DiscreteH2.mk d ↔ ∃ b, D.Lifts x b ∧ D.HasDefect b d := by
  refine ⟨fun e => ?_, fun ⟨_, hb, hd⟩ => D.boundary_eq hb hd⟩
  obtain ⟨c, b, hb, hc⟩ := D.exists_lift_defect x
  rw [D.boundary_eq hb hc] at e
  obtain ⟨k, hk, h⟩ := (DiscreteH2.mk_eq_iff d c).mp e.symm
  obtain ⟨hl, z, hz, he⟩ := hb
  refine ⟨fun σ => D.incl (k σ) * b σ, ⟨(hk.comp D.incl).mul hl, z, hz, fun σ => ?_⟩,
    (D.defect_mul_iff hc k).mpr h⟩
  rw [map_mul, D.proj_incl, one_mul, he]

/-- Exactness at quotient classes, with no commutativity assumption on the middle group. -/
theorem boundary_eq_one_iff (x : LocallyConstantH1 Γ Q) :
    D.boundary x = 1 ↔ x ∈ Set.range (LocalDuality.mapContinuousH1 D.proj D.proj_smul) := by
  rw [← map_one (DiscreteH2.mk (Γ := Γ) (A := A)), D.boundary_eq_iff]
  constructor
  · rintro ⟨b, ⟨hl, z, hz, he⟩, hc⟩
    let y : Cocycle Γ G := ⟨b, fun σ τ => by
      have h := hc σ τ
      change D.incl 1 * b (σ * τ) = _ at h
      rwa [map_one, one_mul] at h⟩
    refine ⟨LocalDuality.lcClass y hl, Subtype.ext ?_⟩
    exact (congrArg (Quotient.mk (cohomologySetoid Γ Q)) (show
      LocalDuality.mapCocycle D.proj D.proj_smul y = z from Subtype.ext (funext he))).trans hz
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, he⟩ := y.property
    refine ⟨z.val, ⟨hz, LocalDuality.mapCocycle D.proj D.proj_smul z,
      congrArg (LocalDuality.mapH1 D.proj D.proj_smul) he, fun _ => rfl⟩, fun σ τ => ?_⟩
    change D.incl 1 * z.val (σ * τ) = _
    rw [map_one, one_mul, z.property]

end

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
  {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]
  {G : Type w} [CommGroup G] [MulDistribMulAction Γ G]
  {Q : Type t} [Group Q] [MulDistribMulAction Γ Q]
  (D : CentralQuotient Γ A G Q)

/-- Exactness at degree two of the central subgroup when the middle group is abelian. -/
theorem mem_range_boundary_iff (y : DiscreteH2 Γ A) :
    y ∈ Set.range D.boundary ↔
      DiscreteH2.map (ContinuousMonoidHom.id Γ) D.incl D.incl_smul y = 1 := by
  obtain ⟨c, rfl⟩ := DiscreteH2.mk_surjective y
  change _ ↔ DiscreteH2.mk
    (DiscreteH2.mapCocycles (ContinuousMonoidHom.id Γ) D.incl D.incl_smul c) = 1
  rw [DiscreteH2.mk_eq_one_iff]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨b, hb, hc⟩ := (D.boundary_eq_iff x c).mp hx
    exact ⟨b, hb.1, hc⟩
  · rintro ⟨b, hl, hc⟩
    have hd : D.HasDefect b c := hc
    let z : Cocycle Γ Q := ⟨D.proj ∘ b, fun σ τ => by
      have h := congrArg D.proj (hd σ τ)
      rw [map_mul, D.proj_incl, one_mul, map_mul, D.proj_smul] at h
      exact h⟩
    exact ⟨LocalDuality.lcClass z (hl.comp D.proj),
      D.boundary_eq ⟨hl, z, rfl, fun _ => rfl⟩ hd⟩

end Langlands.Endoscopy.Rigid.Global.CentralQuotient
