import Langlands.Ngo.Counting.LocalMass

/-! # The local stable count in centralizer coordinates -/

noncomputable section

namespace Langlands.Ngo.Nonstandard

open CategoryTheory MeasureTheory MulAction Counting TwistedCoset
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r i l a

/-- Groupoid mass with the constant character, valued in the same field as orbital integrals. -/
def stableCard {C : Type u} [Category.{v} C] (hf : GroupoidCardinality.IsFinite C) : ℂ :=
  weightedCard hf ⟨fun _ => 1, fun _ => rfl⟩

section Coordinates

variable {R H : Type*} [Group R] [Group H] [TopologicalSpace R] [TopologicalSpace H]

/-- Pull the open kernel on the rational stabilizer back to the centralizer. -/
def kernelAt (e : R ≃ₜ* H) (N : Subgroup H) (ho : IsOpen (N : Set H)) : OpenSubgroup R :=
  OpenSubgroup.comap e.toMonoidHom e.continuous ⟨N, ho⟩

theorem kernelAt_compact (e : R ≃ₜ* H) (N : Subgroup H) (ho : IsOpen (N : Set H))
    (hc : IsCompact (N : Set H)) : IsCompact (kernelAt e N ho : Set R) :=
  e.toHomeomorph.isCompact_preimage.mpr hc

variable [IsTopologicalGroup R] [MeasurableSpace R] [BorelSpace R]
  [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]

omit [IsTopologicalGroup R] [IsTopologicalGroup H] in
theorem kernelAt_volume (e : R ≃ₜ* H) (N : Subgroup H) (ho : IsOpen (N : Set H))
    (dt : Measure R) : (dt.map e).real (N : Set H) = dt.real (kernelAt e N ho : Set R) := by
  have hem : Measurable (⇑e) := e.continuous.measurable
  rw [Measure.real, Measure.map_apply hem ho.measurableSet]
  rfl

private theorem changeMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (J : Subgroup G)
    [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
    {dg : Measure G} {ν : Measure (LeftQuotient J)} {μ μ' : Measure J}
    [μ.IsMulRightInvariant] [μ'.IsMulRightInvariant] (h : μ = μ')
    (hc : IsCompatible J dg μ ν) : IsCompatible J dg μ' ν := by
  subst μ'
  exact hc

/-- Reparametrizing the centralizer preserves the entire normalized orbital family. -/
theorem normalized_map {Γ B X : Type*} [Group Γ] [Group B] [MulDistribMulAction Γ B]
    [MulAction Γ X] [MulAction B X] {x : fixedPoints Γ X}
    [TopologicalSpace (fixedGroup Γ B)] [IsTopologicalGroup (fixedGroup Γ B)]
    [MeasurableSpace (fixedGroup Γ B)] [BorelSpace (fixedGroup Γ B)]
    (e : R ≃ₜ* H) (ι : R →* isotropy B x) (dg : Measure (fixedGroup Γ B)) (dt : Measure R)
    [dt.IsMulRightInvariant] (A : OrbitalFamily B x) (h : IsNormalized B x ι dg dt A) :
    letI := isMulRightInvariant_map e dt
    IsNormalized B x (ι.comp e.symm.toMonoidHom) dg (dt.map e) A := by
  let := isMulRightInvariant_map e dt
  intro c
  let := A.measurableSpace c
  obtain ⟨hclosed, hb, d, hd, hc⟩ := h c
  let := hb
  let := isMulRightInvariant_map d dt
  let := isMulRightInvariant_map (e.symm.trans d) (dt.map e)
  refine ⟨hclosed, hb, e.symm.trans d, fun a => hd (e.symm a), ?_⟩
  apply changeMeasure _ _ hc
  have hm : Measurable (⇑(e.symm.trans d)) := (e.symm.trans d).continuous.measurable
  have hem : Measurable (⇑e) := e.continuous.measurable
  rw [Measure.map_map hm hem]
  congr 1
  funext a
  exact (congrArg d (e.symm_apply_apply a)).symm

end Coordinates

set_option maxHeartbeats 1000000 in
/-- Apply the local mass formula with both weights trivial. The input measure is on
`R`, identified by `e` with the rational stabilizer in Frobenius coordinates. -/
theorem stableMass_of_localMass (mass : LocalMassStatement.{u,v,w,t,r,i,l}) :
  ∀ (Γ : Type r) [Group Γ] [TopologicalSpace Γ] (B : Type u) [Group B]
    [MulDistribMulAction Γ B] (X : Type v) [MulAction Γ X] [MulAction B X]
    [SMulDistribClass Γ B X] (x : fixedPoints Γ X) [Finite (RationalClasses B x)]
    (_h : ∀ b : B, IsLocallyConstant (fun γ : Γ => γ • b)) (A : OrbitalFamily B x)
    (G : Type w) [Group G] (σ : G ≃* G) (Y : Type t) [MulAction G Y] (θ : Y ≃ Y),
    (∀ g y, θ (g • y) = σ g • θ y) →
    let F := ↥(fixedGroup Γ B)
    let Q := ↥(rational σ)
    ∀ [TopologicalSpace F] [IsTopologicalGroup F] [MeasurableSpace F] [BorelSpace F]
      [T2Space F] [TopologicalSpace Q] [IsTopologicalGroup Q] [MeasurableSpace Q]
      [BorelSpace Q] (E : F ≃ₜ* Q) (f : fixedPoints Γ X ≃ {y : Y // θ y = y}),
      (∀ a : F, ∀ p q : fixedPoints Γ X, a • p.val = q.val ↔ E a • (f p).val = (f q).val) →
      let y := (f x).val
      (∀ p : fixedPoints Γ X, p.val ∈ orbit B x.val ↔ (f p).val ∈ orbit G y) →
      (∀ a d : stabilizer G y, Commute a d) →
      ∀ (K : Subgroup F) (L : Subgroup G) (U : Set X) (V : Set Y)
        (hL : ∀ k ∈ L, σ k ∈ L), (∀ k ∈ L, ∃ a ∈ L, k * σ a = a) →
        (∀ k ∈ L, ∀ z ∈ V, k • z ∈ V) →
        (∀ a, E a ∈ integral σ L ↔ a ∈ K) →
        (∀ p : fixedPoints Γ X, (f p).val ∈ V ↔ p.val ∈ U) →
        ∀ (P : Type i) [CommGroup P] (s : P ≃* P) (φ : stabilizer G y →* P),
        Function.Surjective φ →
        (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
        (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
        ∀ (M : Type l) [MulAction P M] (τ : M ≃ M) (he : ∀ a m, τ (a • m) = s a • τ m)
          [Finite (Skeleton (TwistedGroupoid s τ he))] (D : M ≃ ↥(locus L y V)),
        (∀ m, (D (τ m)).val = twist σ L hL 1 (D m).val) →
        (∀ a m, (D (φ a • m)).val = a.val • (D m).val) →
        let T := stabilizer Q y
        let N := (φ.comp (includeStabilizer σ y)).ker
        ∀ (R : Type a) [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
          [MeasurableSpace R] [BorelSpace R] (e : R ≃ₜ* T)
          (dg : Measure F) [dg.IsHaarMeasure] (dt : Measure R)
          [dt.IsHaarMeasure] [dt.IsMulRightInvariant] (ι : R →* isotropy B x),
          IsOpen (K : Set F) → IsCompact (K : Set F) → dg (K : Set F) = 1 →
          ∀ ho : IsOpen (N : Set T), IsCompact (N : Set T) →
          IsNormalized B x ι dg dt A →
          (∀ (b : Transporter B x) (g : G), g • y = (f ⟨b.val • x.val, b.property⟩).val →
            ∀ (a : R) (d : F), d.val = b.val * (ι a).val * b.val⁻¹ →
              (E d).val = g * (e a).val.val * g⁻¹) →
          ∃ hf : GroupoidCardinality.IsFinite (TwistedGroupoid s τ he),
            stableCard hf = (dt.real (kernelAt e N ho : Set R) : ℂ) *
              stableOrbitalIntegral B x A (unitTest U) := by
  intro Γ _ _ B _ _ X _ _ _ x _ h A G _ σ Y _ θ hθ F Q _ _ _ _ _ _ _ _ _ E f hE y
    horbit hcomm K L U V hL hLang hV hK htest P _ s φ hφ hσ hker M _ τ he _ D hD hact
    T N R _ _ _ _ _ e dg _ dt _ _ ι hKo hKc hvol ho hc hA hconj
  let := isMulRightInvariant_map e dt
  let := e.isHaarMeasure_map dt
  obtain ⟨hf, hsum⟩ := mass Γ B X x h A G σ Y θ hθ E f hE horbit hcomm K L U V hL
    hLang hV hK htest P s φ hφ hσ hker M τ he D hD hact dg (dt.map e)
    (ι.comp e.symm.toMonoidHom) hKo hKc hvol ho hc (normalized_map e ι dg dt A hA)
    (by
      intro b g hg a d hd
      have := hconj b g hg (e.symm a) d hd
      rw [e.apply_symm_apply] at this
      exact this)
  refine ⟨hf, ?_⟩
  have hs := hsum 1 (fun _ => rfl) (fun _ => 1) (by intros; rfl)
  rw [kernelAt_volume e N ho dt] at hs
  simp only [kappaOrbitalIntegral, one_mul] at hs
  exact hs

end Langlands.Ngo.Nonstandard
