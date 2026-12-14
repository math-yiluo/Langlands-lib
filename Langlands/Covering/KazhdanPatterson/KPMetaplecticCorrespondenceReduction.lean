import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableLiftExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPSquareIntegrableDescentExistenceStatement
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationProof
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftLinearUniquenessProof
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTwist
import Langlands.Covering.KazhdanPatterson.KPCentralUnitarization
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform

/-!
# Reduction of the metaplectic correspondence to unitary central characters

Flicker and Kazhdan, *Metaplectic correspondence* (1986), §26, prove the correspondence between
square-integrable representations of `GL_r(F)` and genuine square-integrable representations of
its Kazhdan–Patterson cover. Zou, *Local metaplectic correspondence and applications* (2023),
Proposition 3.6, states it for essentially square-integrable representations. This module derives
`KPMetaplecticCorrespondenceStatement` for an arbitrary central character from existence
in both directions for a unitary linear central character. For uniqueness it uses
`kpStarCharacterDetermination` and `kpCharacterLiftLinearUniqueness`.

We twist by real powers `ν^t = |det ∘ p|^t` of the cover and `|det|^{nt}` of `GL_r(F)`.
Since `x*` lies over `xⁿ`, the twisted pair satisfies the same character relation
(`IsKPCharacterLift.realPowerTwist`).
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (HasScalarCharacter)
open Langlands.JacquetLanglands (determinantNorm)

attribute [local instance] trivialCoefficientAction

section Helpers

/-- `ν^{-t} = (ν^t)⁻¹` for the real power characters of a cover. -/
theorem kpRealPowerCharacter_neg {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : Type*} [Group G] {r : ℕ} (p : G →* GeneralLinear r F)
    (t : ℝ) : kpRealPowerCharacter p (-t) = (kpRealPowerCharacter p t)⁻¹ := by
  rw [kpRealPowerCharacter, kpRealPowerCharacter, realPowerCharacter_neg, MonoidHom.inv_comp]

/-- A scalar action whose scalars agree on a nonzero space has equal scalars. -/
theorem eq_of_forall_smul_eq {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    {a b : ℂ} (h : ∀ v : V, a • v = b • v) : a = b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hv (h v)

/-- A twist by `χ` multiplies a scalar character by `χ`. -/
theorem hasScalarCharacter_twist {G C V : Type*} [Group G] [Group C] [AddCommGroup V]
    [Module ℂ V] (χ : G →* ℂˣ) {ρ : Representation ℂ G V} {z : C →* G} {ω : C →* ℂˣ}
    (h : HasScalarCharacter ρ z ω) : HasScalarCharacter (Langlands.twist χ ρ) z (ω * χ.comp z) := by
  intro c v
  change ((χ (z c) : ℂˣ) : ℂ) • ρ (z c) v = _
  rw [h c v, smul_smul]
  simp [mul_comm]

/-- A twist by `χ⁻¹` removes the factor `χ` from a scalar character. -/
theorem hasScalarCharacter_twist_inv {G C V : Type*} [Group G] [Group C] [AddCommGroup V]
    [Module ℂ V] (χ : G →* ℂˣ) {ρ : Representation ℂ G V} {z : C →* G} {ω : C →* ℂˣ}
    (h : HasScalarCharacter ρ z (ω * χ.comp z)) : HasScalarCharacter (Langlands.twist χ⁻¹ ρ) z ω := by
  intro c v
  change (((χ⁻¹) (z c) : ℂˣ) : ℂ) • ρ (z c) v = _
  rw [h c v, smul_smul, ← Units.val_mul, MonoidHom.inv_apply, MonoidHom.mul_apply,
    MonoidHom.comp_apply, mul_comm (ω c), inv_mul_cancel_left]

/-- Essential square-integrability modulo the centre is invariant under twisting. -/
theorem isEssentiallySquareIntegrableModuloCenter_twist {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace (G ⧸ Subgroup.center G)]
    [BorelSpace (G ⧸ Subgroup.center G)] (A : SmoothRep.{0, _, _} ℂ G) (χ : G →* ℂˣ)
    (hχ : IsOpen (χ.ker : Set G)) (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
    (h : A.IsEssentiallySquareIntegrableModuloCenter μ) :
    (A.twist χ hχ).IsEssentiallySquareIntegrableModuloCenter μ := by
  obtain ⟨ω, hω, c, hc⟩ := h
  have hker : IsOpen ((ω * χ⁻¹).ker : Set G) := by
    refine Subgroup.isOpen_mono (H₁ := ω.ker ⊓ χ.ker) ?_ ?_
    · intro g hg
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker] at hg
      simp [MonoidHom.mem_ker, hg.1, hg.2]
    · rw [Subgroup.coe_inf]
      exact hω.inter hχ
  refine ⟨ω * χ⁻¹, hker, ?_⟩
  have heq : Langlands.twist (ω * χ⁻¹) (Langlands.twist χ A.representation) =
      Langlands.twist ω A.representation := by
    rw [twist_twist, inv_mul_cancel_right ω χ]
  change ∃ c : UnitaryCentralCharacter
      (Langlands.twist (ω * χ⁻¹) (Langlands.twist χ A.representation)),
    ∀ (ℓ : SmoothDual (Langlands.twist (ω * χ⁻¹) (Langlands.twist χ A.representation)))
      (x : A), MemLp (c.coefficientNorm ℓ x) 2 μ
  rw [heq]
  exact ⟨c, hc⟩

end Helpers

section Twist

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n : ℕ}

/-- The real power `ν^t` of the cover at `s(zⁿ)` is `|det z|^{nt}`. -/
theorem kpRealPowerCharacter_scalarPowerLift {A : Type*} [CommGroup A]
    (G : CentralTwoCocycle (GeneralLinear r F) A) (t : ℝ) (z : Fˣ) :
    kpRealPowerCharacter (projection G) t (scalarPowerLift G n z) =
      realPowerCharacter (determinantNorm F r) ((n : ℝ) * t) (GeneralLinear.scalar z) := by
  rw [realPowerCharacter_natCast_mul_apply, ← map_pow]
  simp only [kpRealPowerCharacter, MonoidHom.comp_apply, projection_scalarPowerLift]

/-- The pair of central characters `(ω̃ ν^t, ω |·|^{nrt})` again satisfies the compatibilities of
`KPMetaplecticCorrespondenceStatement`. -/
theorem kpTwistedCentralCharacters_compat (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ)
    (h1 : ∀ a : rootsOfUnity n F, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a)
    (h2 : ∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z)
    (t : ℝ) :
    (∀ a : rootsOfUnity n F,
      (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype)
        ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) ∧
    (∀ z : Fˣ,
      (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype)
        ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ =
      (ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp GeneralLinear.scalar)
        z) := by
  refine ⟨fun a => ?_, fun z => ?_⟩
  · rw [MonoidHom.mul_apply, h1, MonoidHom.comp_apply, Subgroup.coe_subtype,
      kpRealPowerCharacter_coefficient (inl G) (projection G) (projection_inl G), mul_one]
  · rw [MonoidHom.mul_apply, h2, MonoidHom.comp_apply, Subgroup.coe_subtype,
      kpRealPowerCharacter_scalarPowerLift, MonoidHom.mul_apply, MonoidHom.comp_apply]

end Twist

section Reduction

/-- Existence in the two directions with a unitary linear central character suffices for
the full metaplectic correspondence. -/
def KPMetaplecticCorrespondenceReductionStatement : Prop :=
  KPSquareIntegrableLiftExistenceStatement → KPSquareIntegrableDescentExistenceStatement →
    KPMetaplecticCorrespondenceStatement

/-- The metaplectic correspondence of Flicker and Kazhdan (1986), §26, for essentially
square-integrable representations with an arbitrary central character, from existence of the
lift and of the descent for unitary linear central characters.
Twisting by `ν^t` on the cover and `|det|^{nt}` on `GL_r(F)` makes the central characters
unitary and preserves the character relation (`IsKPCharacterLift.realPowerTwist`). -/
theorem kpMetaplecticCorrespondence_of_existence :
    KPMetaplecticCorrespondenceReductionStatement := by
  intro hLift hDesc F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ K G D ε ω ωt hωε hωω Q Rep CSI LSI
  let _ := D.topology
  have := D.isTopologicalGroup
  let _ : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  refine ⟨fun W _ _ π hπ => ?_, fun L hL => ?_⟩
  · -- From `GL_r(F)` to the cover.
    obtain ⟨hirr, hess, hωπ⟩ := hπ
    have hW : Nontrivial W := by
      let : π.IsIrreducible := hirr
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear r F)) π.asModule
    obtain ⟨s₀, hs₀⟩ := id hess
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    obtain ⟨t, ht⟩ : ∃ t : ℝ, (n : ℝ) * t = -s₀ := ⟨-s₀ / n, by field_simp⟩
    rw [← ht] at hs₀
    obtain ⟨cu⟩ : Nonempty (UnitaryCentralCharacter
        (realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π)) := by
      let := JacquetLanglands.centralQuotientMeasurableSpace F r
      have := JacquetLanglands.centralQuotientBorelSpace F r
      obtain ⟨μ, hμ⟩ := JacquetLanglands.exists_isHaarMeasure_centralQuotient F r
      obtain ⟨_, cμ, _⟩ := hs₀ μ
      exact ⟨cμ⟩
    obtain ⟨hc1, hc2⟩ := kpTwistedCentralCharacters_compat hA G ε ω ωt hωε hωω t
    have hω₁ : HasScalarCharacter (realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π)
        GeneralLinear.scalar
        (ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp GeneralLinear.scalar) :=
      hasScalarCharacter_twist _ hωπ
    have hω₁u : ∀ z : Fˣ, ‖(((ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp
        GeneralLinear.scalar) z : ℂˣ) : ℂ)‖ = 1 := by
      intro z
      rw [eq_of_forall_smul_eq (V := W) fun v =>
        (hω₁ z v).symm.trans (cu.acts (GeneralLinear.scalarToCenter z) v)]
      exact cu.norm_eq_one _
    obtain ⟨L₁, hL₁irr, hL₁ess, hL₁ω, hL₁lift⟩ := hLift F n hζ hn hA H hH r hr c hc ψ hψ D ε
      (ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp GeneralLinear.scalar)
      (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype)
      hc1 hc2 hω₁u W (realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π)
      ((Langlands.isIrreducible_twist_iff _ π).mpr hirr) (hess.realPowerTwist _) hω₁
    let L : Rep := (kpRealPowerTwist (inl G) (projection G) D.continuous_projection
      (projection_inl G) ε (-t)).obj L₁
    have hLlift : IsKPCharacterLift hn K H c D ε L.obj.representation π := by
      have h := hL₁lift.realPowerTwist (-t)
      rw [mul_neg, realPowerTwist_neg_cancel] at h
      exact h
    have hLirr : L.obj.IsIrreducible := (Langlands.isIrreducible_twist_iff _ _).mpr hL₁irr
    have hLω : HasScalarCharacter L.obj.representation (Subgroup.center G.Extension).subtype ωt := by
      have h : HasScalarCharacter
          (Langlands.twist (kpRealPowerCharacter (projection G) t)⁻¹ L₁.obj.representation)
          (Subgroup.center G.Extension).subtype ωt :=
        hasScalarCharacter_twist_inv _ hL₁ω
      rw [← kpRealPowerCharacter_neg] at h
      exact h
    refine ⟨L, ⟨hLirr, fun μ _ => isEssentiallySquareIntegrableModuloCenter_twist L₁.obj _
      (isOpen_ker_kpRealPowerCharacter _ D.continuous_projection (-t)) μ (hL₁ess μ), hLω⟩,
      hLlift, fun L' hL' hL'lift => ?_⟩
    exact kpCoverLiftUniqueness_of_starCharacterDetermination kpStarCharacterDetermination
      F n hζ hn hA H hH r hr c hc ψ hψ D ε ωt L L' W π hLω hL'.2.2 hLlift hL'lift
  · -- From the cover to `GL_r(F)`.
    obtain ⟨hLirr, hLess, hLω⟩ := hL
    have hLnt : Nontrivial L.obj := by
      let : L.obj.representation.IsIrreducible := hLirr
      exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ G.Extension) L.obj.representation.asModule
    have hopen : IsOpen (ωt.ker : Set (Subgroup.center G.Extension)) :=
      Langlands.isOpen_ker_of_scalar_action L.obj.representation L.obj.isSmooth
        (Subgroup.center G.Extension).subtype continuous_subtype_val ωt hLω
    obtain ⟨t, ⟨cu⟩⟩ := exists_kpRealPowerCharacter_unitaryCentralCharacter G D hr hn
      L.obj.representation ωt hopen hLω
    obtain ⟨hc1, hc2⟩ := kpTwistedCentralCharacters_compat hA G ε ω ωt hωε hωω t
    let L₁ : Rep := (kpRealPowerTwist (inl G) (projection G) D.continuous_projection
      (projection_inl G) ε t).obj L
    have hL₁irr : L₁.obj.IsIrreducible := (Langlands.isIrreducible_twist_iff _ _).mpr hLirr
    have hL₁ω : HasScalarCharacter L₁.obj.representation (Subgroup.center G.Extension).subtype
        (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype) :=
      hasScalarCharacter_twist _ hLω
    have hωt₁u : ∀ z, ‖(((ωt * (kpRealPowerCharacter (projection G) t).comp
        (Subgroup.center G.Extension).subtype) z : ℂˣ) : ℂ)‖ = 1 := by
      intro z
      rw [eq_of_forall_smul_eq (V := L.obj) fun v => (hL₁ω z v).symm.trans (cu.acts z v)]
      exact cu.norm_eq_one z
    have hω₁u : ∀ z : Fˣ, ‖(((ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp
        GeneralLinear.scalar) z : ℂˣ) : ℂ)‖ = 1 := fun z => by
      rw [← hc2 z]
      exact hωt₁u _
    obtain ⟨W, _, _, π₁, hπ₁irr, hπ₁ess, hπ₁ω, hπ₁lift⟩ := hDesc F n hζ hn hA H hH r hr c hc ψ hψ
      D ε (ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp GeneralLinear.scalar)
      (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype)
      hc1 hc2 hω₁u L₁ hL₁irr
      (fun μ _ => isEssentiallySquareIntegrableModuloCenter_twist L.obj _
        (isOpen_ker_kpRealPowerCharacter _ D.continuous_projection t) μ (hLess μ)) hL₁ω
    have hπω : HasScalarCharacter (realPowerTwist (determinantNorm F r) (-((n : ℝ) * t)) π₁)
        GeneralLinear.scalar ω := by
      change HasScalarCharacter (Langlands.twist
        (realPowerCharacter (determinantNorm F r) (-((n : ℝ) * t))) π₁) GeneralLinear.scalar ω
      rw [realPowerCharacter_neg]
      exact hasScalarCharacter_twist_inv _ hπ₁ω
    have hlift : IsKPCharacterLift hn K H c D ε L.obj.representation
        (realPowerTwist (determinantNorm F r) (-((n : ℝ) * t)) π₁) := by
      have h₀ : IsKPCharacterLift hn K H c D ε
          (Langlands.twist (kpRealPowerCharacter (projection G) t) L.obj.representation) π₁ :=
        hπ₁lift
      have h := h₀.realPowerTwist (-t)
      rw [mul_neg, twist_twist, kpRealPowerCharacter_neg,
        inv_mul_cancel (kpRealPowerCharacter (projection G) t), Langlands.twist_one] at h
      exact h
    refine ⟨W, inferInstance, inferInstance,
      realPowerTwist (determinantNorm F r) (-((n : ℝ) * t)) π₁,
      ⟨(Langlands.isIrreducible_twist_iff _ _).mpr hπ₁irr, hπ₁ess.realPowerTwist _, hπω⟩, hlift,
      fun W' _ _ π' hπ' hπ'lift => ?_⟩
    obtain ⟨hπ'irr, hπ'ess, hπ'ω⟩ := hπ'
    have h₁ : IsKPCharacterLift hn K H c D ε L₁.obj.representation
        (realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π') :=
      hπ'lift.realPowerTwist t
    obtain ⟨e⟩ := kpCharacterLiftLinearUniqueness F n hζ hn hA H hH r hr c hc ψ hψ D ε
      (ω * (realPowerCharacter (determinantNorm F r) ((n : ℝ) * t)).comp GeneralLinear.scalar)
      (ωt * (kpRealPowerCharacter (projection G) t).comp (Subgroup.center G.Extension).subtype)
      hc1 hc2 hω₁u L₁ hL₁irr
      (fun μ _ => isEssentiallySquareIntegrableModuloCenter_twist L.obj _
        (isOpen_ker_kpRealPowerCharacter _ D.continuous_projection t) μ (hLess μ)) hL₁ω
      W π₁ W' (realPowerTwist (determinantNorm F r) ((n : ℝ) * t) π')
      hπ₁irr hπ₁ess hπ₁ω ((Langlands.isIrreducible_twist_iff _ _).mpr hπ'irr)
      (hπ'ess.realPowerTwist _) (hasScalarCharacter_twist _ hπ'ω) hπ₁lift h₁
    have e₂ := realPowerTwistEquiv (determinantNorm F r) (-((n : ℝ) * t)) e
    rw [realPowerTwist_neg_cancel] at e₂
    exact ⟨e₂⟩

end Reduction

end Langlands.KazhdanPatterson
