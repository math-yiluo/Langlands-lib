import Langlands.Stabilization.Geometric.RegularOrbitTranslation
import Langlands.Stabilization.Geometric.OrbitalLift

/-! # Normalized lifts of the strongly regular stable orbital sums -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S}

attribute [local instance] GeometricTests.partTopology

namespace DistributionBasis

variable (D : DistributionBasis ζ S T)

/-- One stable set of ordinary lifts and their measures. Its elements are
compared upstairs, before taking the quotient by the central torus. -/
structure RegularLifts (δ : ζ.RegularStableClass S) where
  component : ↥δ.orbits → G.Indices S
  point : ∀ c, Z.domain S (component c)
  represents : ∀ c, Z.orbit (Z.domain S) (component c) (point c).val = c.val.val
  stable : ∀ c d (w : S), (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
    (i := component c w) (j := component d w) ((point c).val w) ((point d).val w)
  measure : ∀ c, OrbitalLift.QuotientMeasure (point c)

variable {δ : ζ.RegularStableClass S}

/-- Common measure ratio in (1.4), (1.6), for ordinary lifts in a single
stable class with the same centralizers as the specified lifts. The ratio
can absorb a common discriminant normalization. -/
def CommonRatio (L : RegularLifts δ) : Prop :=
  ∀ (k : ∀ c, Z.domain S (L.component c)) (hk : ∀ c g, Commute (k c) g)
    (δ' : ζ.RegularStableClass S) (e : ↥δ.orbits ≃ ↥δ'.orbits),
    (∀ c d (w : S), (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := L.component c w) (j := L.component d w) ((k c).val w) ((k d).val w)) →
    (∀ c, Z.orbit (Z.domain S) (L.component c) (k c * L.point c).val = (e c).val.val) →
    (∀ c d (w : S), (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := L.component c w) (j := L.component d w)
      ((k c * L.point c).val w) ((k d * L.point d).val w)) →
    ∃ a : ℂˣ, ∀ (c : ↥δ.orbits) (f : T.space),
      OrbitalLift.integral (L.measure c) (k c) (hk c) (fun y => f.val ⟨L.component c, y⟩) =
        (a : ℂ) * D.invariant (D.orbital (e c).val) f

abbrev RegularLifts.value (L : RegularLifts δ) (c : ↥δ.orbits) (f : T.space) : ℂ :=
  OrbitalLift.value (L.measure c) f

theorem CommonRatio.value (L : RegularLifts δ) (h : D.CommonRatio L) :
    ∃ a : ℂˣ, ∀ c (f : T.space),
      L.value c f = (a : ℂ) * D.invariant (D.orbital c.val) f := by
  obtain ⟨a, ha⟩ := h (fun _ => 1) (fun _ g => Commute.one_left g) δ (Equiv.refl _)
    (by
      intro c d w
      change (G.localGroup w.val).toMultipleGroup.GeometricallyConjugate
        (i := L.component c w) (j := L.component d w) 1 1
      intro e _
      simp)
    (by simpa only [one_mul, Equiv.refl_apply] using L.represents)
    (by simpa only [one_mul] using L.stable)
  refine ⟨a, fun c f => ?_⟩
  simpa only [OrbitalLift.integral_eq, one_mul, Equiv.refl_apply, RegularLifts.value,
    OrbitalLift.value] using ha c f

/-- The analytic orbital measure convention. On each stable class there
are ordinary lifts with compatible normalization, and their sums detect
stable nullity. -/
structure RegularNormalization where
  lifts : ∀ δ : ζ.RegularStableClass S, RegularLifts δ
  integrable : ∀ δ c (f : T.space),
    let L := lifts δ
    letI := borel (LeftQuotient (twistedCentralizer (MonoidHom.id _) (L.point c)))
    Integrable (twistedOrbitFunction (MonoidHom.id _) (L.point c)
      (fun y => f.val ⟨L.component c, y⟩)) (L.measure c).ν
  ratio : ∀ δ, D.CommonRatio (lifts δ)
  null : ∀ f : T.space, f ∈ D.stablyNull ↔
    ∀ δ, ∑ c, (lifts δ).value c f = 0

variable {D}

/-- The ratio in each stable sum gives the individual (1.4) ratios. -/
theorem RegularNormalization.orbitalRatio (N : D.RegularNormalization) (δ : ζ.RegularStableClass S) :
    ∃ a : ℂˣ, ∀ c : ↥δ.orbits, D.OrbitalRatio c.val ((N.lifts δ).measure c) a := by
  obtain ⟨a, ha⟩ := CommonRatio.value D _ (N.ratio δ)
  exact ⟨a, fun c => ⟨(N.lifts δ).represents c, N.integrable δ c, ha c⟩⟩

theorem RegularNormalization.kernel (N : D.RegularNormalization) :
    D.stablyNull = D.regularStableKernel := by
  ext f
  rw [N.null, mem_regularStableKernel]
  apply forall_congr'
  intro δ
  obtain ⟨a, ha⟩ := CommonRatio.value D _ (N.ratio δ)
  simp_rw [ha]
  rw [← Finset.mul_sum, regularStableSum, LinearMap.sum_apply, ← Finset.sum_attach δ.orbits,
    mul_eq_zero, or_iff_right (Units.ne_zero a)]
  rfl

theorem RegularNormalization.compatible (N : D.RegularNormalization) (Q : GlobalCentre G)
    (hT : Q.TranslationInvariant Z S T.space)
    (hgeom : ∀ z δ, RegularOrbitTranslationStatement F G Z ζ S Q z δ) :
    D.CompatibleOrbitalTranslation Q hT := by
  intro z δ
  obtain ⟨δ', e, he⟩ := hgeom z δ
  let L := N.lifts δ
  let k : ∀ c, Z.domain S (L.component c) :=
    fun c => ⟨Q.atIndices S (L.component c) z.val, Q.atIndices_mem_domain Z _ z.property⟩
  have hk (c : ↥δ.orbits) (g : Z.domain S (L.component c)) : Commute (k c) g :=
    Subtype.ext (Q.commute_atIndices S (L.component c) z.val g.val).eq
  obtain ⟨a, ha⟩ := CommonRatio.value D L (N.ratio δ)
  obtain ⟨b, hb⟩ := N.ratio δ k hk δ' e (by
    intro c d w
    have h := (Q.localCentre w.val).geometricallyConjugate_mul
      (i := L.component c w) (j := L.component d w)
      (Q.rationalAt w.val z.val) (x := 1) (y := 1) (by intro e _; simp)
    rw [mul_one, mul_one] at h
    exact h) (by
    intro c
    rw [← he, ← L.represents, Q.translatePoint_orbit]
    rfl) (by
    intro c d w
    exact (Q.localCentre w.val).geometricallyConjugate_mul (Q.rationalAt w.val z.val)
      (L.stable c d w))
  refine ⟨δ', e, a⁻¹ * b, fun c => ⟨he c, fun f => ?_⟩⟩
  have eq : L.value c (Q.translateTest T hT z f) =
      OrbitalLift.integral (L.measure c) (k c) (hk c) (fun y => f.val ⟨L.component c, y⟩) := by
    rw [OrbitalLift.integral_eq]
    rfl
  rw [ha, hb c f] at eq
  rw [Units.val_mul, mul_assoc, ← eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- The part of the distribution space annihilating the common kernel of
the strongly regular stable forms. -/
def regularStableDual (D : DistributionBasis ζ S T) (p : ζ.Part S) : Submodule ℂ (D.U p) where
  carrier := {d | D.regularStableKernel ≤ LinearMap.ker d.val}
  add_mem' := by
    intro d e hd he f hf
    change d.val f + e.val f = 0
    exact add_eq_zero_iff_eq_neg.mpr (by rw [show d.val f = 0 from hd hf,
      show e.val f = 0 from he hf, neg_zero])
  zero_mem' := fun _ _ => rfl
  smul_mem' := by
    intro a d hd f hf
    change a * d.val f = 0
    rw [show d.val f = 0 from hd hf, mul_zero]

/-- The stable distribution basis in each part is included in the extended
basis, as in STF I §5. -/
structure RegularStableBasis (D : DistributionBasis ζ S T) where
  index : ζ.Part S → Type u
  B : ∀ p, Module.Basis (index p) ℂ (D.regularStableDual p)
  embed : ∀ p, index p ↪ D.delta p
  apply : ∀ p i, (B p i).val = D.B p (embed p i)

theorem RegularNormalization.stableSpan (N : D.RegularNormalization) (E : D.RegularStableBasis) :
    D.StableSpan := by
  intro p d
  have hm (x : D.U p) : D.stablyNull ≤ LinearMap.ker x.val ↔ x ∈ D.regularStableDual p := by
    rw [N.kernel]
    rfl
  rw [hm]
  suffices D.regularStableDual p =
      Submodule.span ℂ (D.B p '' {i | (⟨p, i⟩ : D.ΔE) ∈ D.Δ}) by rw [this]
  apply le_antisymm
  · let A := D.regularStableDual p
    calc
      _ = Submodule.map A.subtype (Submodule.span ℂ (Set.range (E.B p))) := by
        rw [(E.B p).span_eq, Submodule.map_top, Submodule.range_subtype]
      _ ≤ _ := by
        rw [Submodule.map_span]
        apply Submodule.span_mono
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine ⟨E.embed p i, ?_, (E.apply p i).symm⟩
        apply (hm (D.B p (E.embed p i))).mpr
        rw [← E.apply]
        exact (E.B p i).property
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact (hm (D.B p i)).mp hi

end DistributionBasis

end Langlands.Stabilization.Geometric
