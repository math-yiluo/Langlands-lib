import Langlands.Endoscopy.Tempered.ResidualSlotStatement
import Langlands.Endoscopy.Tempered.ResidualNormalizationProof
import Langlands.BaseChange.SigmaLiftTransport

/-! # The residual factor of a proper Levi in its own coordinates

In residual degree zero the slot is the trivial group with one one-dimensional class: the
identity extension and the unit scalar give the total mass `∫ f dμ`. In positive degree
`residualNormalization` gives the grouped character identity and the Whittaker
normalization in the coordinates of the identity subgroup of the packet table; the
extensions are transported to the slot by the representation equivalences
`π d ≃ ρ d ∘ β` (`extensionTransport`) and the tests by `β⁻¹`
(`twistedDistribution_eq_of_equivalent` and `twistedDistribution_comp_equiv`). -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Packet Whittaker MeasureTheory HarmonicAnalysis BaseChange

universe u v w i g r o a j t m y

section Transport

universe uH uL uX uV

variable {H : Type uH} [Group H] {L : Type uL} [Group L] {η : H ≃* H} {θ : L ≃* L}
  {X : Type uX} [AddCommGroup X] [Module ℂ X] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {π : Representation ℂ H X} {ρ : Representation ℂ L V}

/-- Transport of an extension along a homomorphism `β` intertwining `η` and `θ` and a
representation equivalence `π ≃ ρ ∘ β`: the operator `e⁻¹ ∘ T ∘ e`. -/
def extensionTransport (β : H →* L) (hβ : ∀ h, β (η h) = θ (β h))
    (e : π.Equiv (ρ.comp β)) (T : Extension θ ρ) : Extension η π :=
  Representation.Equiv.mk (e.toLinearEquiv.trans (T.toLinearEquiv.trans e.toLinearEquiv.symm))
    (by
      intro h
      ext v
      have h1 : e.toLinearEquiv (π h v) = ρ (β h) (e.toLinearEquiv v) :=
        Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap h v
      have h2 : T.toLinearEquiv (ρ (β h) (e.toLinearEquiv v)) =
          ρ (θ (β h)) (T.toLinearEquiv (e.toLinearEquiv v)) :=
        Representation.IntertwiningMap.isIntertwining _ _ T.toIntertwiningMap (β h)
          (e.toLinearEquiv v)
      have h3 : e.toLinearEquiv.symm (ρ (β (η h)) (T.toLinearEquiv (e.toLinearEquiv v))) =
          π (η h) (e.toLinearEquiv.symm (T.toLinearEquiv (e.toLinearEquiv v))) :=
        Representation.IntertwiningMap.isIntertwining _ _ e.symm.toIntertwiningMap (η h)
          (T.toLinearEquiv (e.toLinearEquiv v))
      change e.toLinearEquiv.symm (T.toLinearEquiv (e.toLinearEquiv (π h v))) =
        π (η h) (e.toLinearEquiv.symm (T.toLinearEquiv (e.toLinearEquiv v)))
      rw [h1, h2, ← hβ, h3])

/-- The transported extension is the conjugate of `T` by the inverse equivalence. -/
theorem extensionTransport_toLinearMap (β : H →* L) (hβ : ∀ h, β (η h) = θ (β h))
    (e : π.Equiv (ρ.comp β)) (T : Extension θ ρ) :
    (extensionTransport β hβ e T).toLinearMap = e.symm.toLinearEquiv.conj T.toLinearMap := by
  ext v
  rfl

end Transport

section DegreeZero

/-- On a trivial group the character of a one-dimensional representation is the
total mass of the test function. -/
theorem distribution_eq_integral_of_subsingleton {H : Type m} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] [Subsingleton H] (μ : Measure H) [μ.IsHaarMeasure]
    {X : Type y} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ H X)
    (hπ : IsAdmissible π) (hX : Module.finrank ℂ X = 1) (f : SchwartzBruhat H) :
    Character.distribution μ π hπ f = ∫ h, f h ∂μ := by
  have : FiniteDimensional ℂ X := Module.finite_of_finrank_pos (by rw [hX]; exact one_pos)
  have hρ : ∀ g : H, π g = 1 := fun g => by rw [Subsingleton.elim g 1, map_one]
  let b := Module.finBasis ℂ X
  have hact : Hecke.integratedAction μ π hπ.1 f = (∫ y, f y ∂μ) • (1 : Module.End ℂ X) := by
    ext v
    refine b.ext_elem fun k => ?_
    rw [← b.coord_apply, ← b.coord_apply, Hecke.integratedAction_dual, LinearMap.smul_apply,
      map_smul, smul_eq_mul, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp [hρ y]
  rw [Character.distribution_apply, FiniteRankEnd.trace_eq_ambient]
  change LinearMap.trace ℂ X (Hecke.integratedAction μ π hπ.1 f) = _
  rw [hact, map_smul, LinearMap.trace_one, hX]
  simp

end DegreeZero

/-- `Langlands.Endoscopy.Tempered.ResidualSlotStatement` holds in all its universes: the
matched relation of a residual slot is total, its weights are nonzero, and units `p d` with
extensions `T d` of `η` give the weighted twisted character sum and fix every Whittaker
functional after scaling. -/
theorem residualSlot : ResidualSlotStatement.{u,v,w,i,g,r,o,a,j,t,m,y} := by
  intro W _ _ K B D G M allowed hECR hTensor H _ _ _ _ _ _ _ _ μ _ η N ψ J _ _ X _ _ π ha c
    Match hslot
  rcases hslot with ⟨-, hsub, hne, hsubJ, hdim, hmatch⟩ |
    ⟨x, s, ε, _, _, _, ν, _, β, V, _, _, ρ, p, θ, T, R, U, χ, axis, hxG, hdeg, htemp, hA, hν,
      hμν, hβη, hβaxis, hψχ, hρ, hc, htot, hmatch, hreal, hcase⟩
  · -- Degree zero: the identity extension and the trivial character.
    obtain ⟨d₀⟩ := hne
    let T : ∀ d, Extension η (π d) := fun d =>
      Representation.Equiv.mk (LinearEquiv.refl ℂ (X d)) (by
        intro h
        ext v
        change π d h v = π d (η h) v
        rw [Subsingleton.elim (η h) h])
    refine ⟨fun f => ⟨_, (hmatch f _).2 rfl⟩, fun d => by rw [(hdim d).2]; exact one_ne_zero,
      fun _ => 1, T, ?_, ?_⟩
    · intro f z hz
      rw [(hmatch f z).1 hz, Fintype.sum_subsingleton _ d₀, (hdim d₀).2, Units.val_one, one_mul,
        one_mul]
      change twistedDistribution μ (π d₀) (ha d₀) 1 f = _
      rw [twistedDistribution_one]
      exact distribution_eq_integral_of_subsingleton μ (π d₀) (ha d₀) (hdim d₀).1 f
    · intro d ℓ
      change ℓ.val.comp (((1 : ℂˣ) : ℂ) • LinearMap.id) = ℓ.val
      rw [Units.val_one, one_smul, LinearMap.comp_id]
  · -- Positive degree: transport the residual normalization along `β`.
    subst hμν
    obtain ⟨-, hsum, hw⟩ := residualNormalization.{u,v,w,i,g,r,o,a,j,t} B D G M allowed hECR
      hTensor x hxG hdeg htemp hA s ε (μ.map β) hν ρ (fun d => (hρ d).1) p T R U χ hreal hcase
    have hβ' : ∀ h, β.toMonoidHom (η h) = θ (β.toMonoidHom h) := hβη
    let e : ∀ d, (π d).Equiv ((ρ d).comp β.toMonoidHom) := fun d => (hρ d).2.some
    refine ⟨fun f => (htot _).imp fun z hz => (hmatch f z).2 hz,
      fun d => by rw [hc d]; exact (hw d).1, p,
      fun d => extensionTransport β.toMonoidHom hβ' (e d) (T d), ?_, ?_⟩
    · intro f z hz
      rw [← hsum _ z ((hmatch f z).1 hz)]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hc d]
      congr 1
      have heρ := isAdmissible_comp_continuousMulEquiv (ρ d) β (hρ d).1
      rw [extensionTransport_toLinearMap, twistedDistribution_eq_of_equivalent μ heρ (ha d)]
      exact twistedDistribution_comp_equiv β μ (ρ d) (hρ d).1 heρ _ f
    · intro d ℓ
      -- Pull the Whittaker functional back to the residual coordinates.
      let ℓ' : functionals U χ (ρ d) :=
        ⟨ℓ.val ∘ₗ (e d).toLinearEquiv.symm.toLinearMap, by
          intro u v
          have h3 : (e d).toLinearEquiv.symm (ρ d (β ((axis u : N) : H)) v) =
              π d ((axis u : N) : H) ((e d).toLinearEquiv.symm v) :=
            Representation.IntertwiningMap.isIntertwining _ _ (e d).symm.toIntertwiningMap _ v
          change ℓ.val ((e d).toLinearEquiv.symm (ρ d (u : residualGroup B x) v)) =
            (χ u : ℂ) * ℓ.val ((e d).toLinearEquiv.symm v)
          rw [← hβaxis u, h3, ℓ.property (axis u), hψχ u]⟩
      have hnorm := (hw d).2 ℓ'
      ext w
      have hw' := LinearMap.congr_fun hnorm ((e d).toLinearEquiv w)
      change ℓ.val ((e d).toLinearEquiv.symm ((p d : ℂ) • (T d).toLinearMap
        ((e d).toLinearEquiv w))) = ℓ.val ((e d).toLinearEquiv.symm ((e d).toLinearEquiv w))
        at hw'
      rw [LinearEquiv.symm_apply_apply] at hw'
      rw [← hw', LinearMap.comp_apply, LinearMap.smul_apply, extensionTransport_toLinearMap,
        map_smul, map_smul, map_smul]
      rfl

end Langlands.Endoscopy.Tempered
