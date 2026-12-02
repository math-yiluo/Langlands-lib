import Langlands.BaseChange.TwistedLeviPaleyWiener
import Langlands.BaseChange.TwistedCharacter.LeviTwistInterpolation
import Langlands.Representation.Induction.SingleBlock

/-! # Realizing a regular form on finitely many Levi twist orbits -/

noncomputable section

namespace Langlands.BaseChange.TwistedLeviPaleyWiener

open GeneralLinear HarmonicAnalysis HarishChandraSchwartz MeasureTheory Induction

universe u v z uI

section Algebraic

variable {E : Type v} [CommRing E] {n : ℕ} (B : BlockShape n)

private theorem relParabolic_self :
    relParabolic E B B = ⊤ := by
  apply top_unique
  intro g _
  exact (B.leviInParabolic E g).2

private theorem relProjection_self (g : relParabolic E B B) :
    relProjection E B B g = (g : B.Levi E) := by
  rw [relProjection_apply]
  exact B.leviProjection_section E g

end Algebraic

variable {F : Type u} [CommRing F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [IsTopologicalRing E] [Algebra F E] [IsModuleTopology F E]
  {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n)
  [T2Space (B.Levi E)] [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
  [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)]
  (μ : Measure (B.Levi E)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

local notation "p" => leviDeterminantOrder E B

/-- The regularity condition for induction from the whole Levi gives the
Laurent coefficients of the directly twisted distribution. -/
theorem exists_laurent_characterTwist
    {W : Type z} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (B.Levi E) W) (hπ : IsAdmissible π) (hirr : π.IsIrreducible)
    (A : π.Equiv (π.comp (leviAut σ B).toMonoidHom))
    (Φ : Module.Dual ℂ (Distribution (B.Levi E)))
    (hΦ : IsLeviSigmaInducedRegularFunctional.{u,v,z} σ B μ Φ) :
    ∃ P : (Fin B.length → Multiplicative ℤ) →₀ ℂ,
      ∀ χ : (Fin B.length → Multiplicative ℤ) →* ℂˣ,
        ∀ hχ : IsOpen ((χ.comp p).ker : Set (B.Levi E)),
          Φ (characterTwistDistribution (χ.comp p) hχ (twistedDistribution μ π hπ A.toLinearMap)) =
            finsuppCharacterSum P χ := by
  classical
  obtain ⟨s, c, hc⟩ := hΦ B le_rfl W π hπ hirr A
  refine ⟨(Finsupp.indicator s (fun g _ => c g)).mapDomain p, fun χ hχ => ?_⟩
  let ψ := χ.comp p
  have hψ := isUnramifiedCharacter_comp_leviDeterminantOrder E B χ
  have hψσ (g : B.Levi E) : ψ (leviAut σ B g) = ψ g := by
    change χ (p (leviAut σ B g)) = χ (p g)
    rw [leviDeterminantOrder_leviAut E B σ (IsModuleTopology.continuous_of_linearMap σ.toLinearMap)]
  let ρ := twist ψ π
  have hρ : IsAdmissible ρ := (isAdmissible_twist_iff ψ π hχ).mpr hπ
  let A' := twistTwistedIntertwiner (leviAut σ B) ψ hψσ A
  let R := relParabolic E B B
  let q := relProjection E B B
  let e := smoothInducedTopEquiv R (relParabolic_self (E := E) B)
    (ρ.comp q) ρ (fun g => congrArg ρ (relProjection_self B g)) hρ.1
  have hI := isAdmissible_of_equiv e.symm hρ
  have hd :
      twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B B ρ A').toLinearMap =
        twistedDistribution μ ρ hρ A'.toLinearMap := by
    apply twistedDistribution_eq_of_equivariant μ _ hI _ hρ _ _ e.toLinearEquiv
    · intro g w
      exact LinearMap.congr_fun (e.isIntertwining' g) w
    · intro f
      change eval R (ρ.comp q) (relInducedSigmaIntertwiner σ B B ρ A' f) 1 =
        A' (eval R (ρ.comp q) f 1)
      rw [eval_relInducedSigmaIntertwiner, map_one]
  calc
    _ = Φ (twistedDistribution μ ρ hρ A'.toLinearMap) := congrArg Φ
      (twistedDistribution_twist_eq_comp μ π hπ A.toLinearMap ψ hχ hρ).symm
    _ = Φ (twistedDistribution μ _ hI (relInducedSigmaIntertwiner σ B B ρ A').toLinearMap) :=
      congrArg Φ hd.symm
    _ = ∑ g ∈ s, c g * (χ (p g) : ℂ) := hc ψ hψ hψσ hI
    _ = _ := by
      unfold finsuppCharacterSum
      rw [Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
      exact (Finsupp.sum_indicator_index (s := s) c
        (h := fun a m => m * (χ (p a) : ℂ)) (fun _ _ => zero_mul _)).symm

/-- Regularity on the relative inducing families realizes the form on all
invariant unramified twists of a finite list of irreducible Levi pairs. -/
def LeviFiniteOrbitRealizationStatement
    {F : Type u} [CommRing F] [TopologicalSpace F] {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsTopologicalRing E] [Algebra F E]
    [IsModuleTopology F E] {n : ℕ} (σ : E ≃ₐ[F] E) (B : BlockShape n) [T2Space (B.Levi E)]
    [LocallyCompactSpace (B.Levi E)] [TotallyDisconnectedSpace (B.Levi E)]
    [MeasurableSpace (B.Levi E)] [BorelSpace (B.Levi E)] (μ : Measure (B.Levi E))
    [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] : Prop :=
  ∀ (I : Type uI) [Finite I] (W : I → Type z) [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (π : ∀ i, Representation ℂ (B.Levi E) (W i)),
    (∀ i, IsAdmissible (π i)) → (∀ i, (π i).IsIrreducible) →
    ∀ (A : ∀ i, (π i).Equiv ((π i).comp (leviAut σ B).toMonoidHom))
      (Φ : Module.Dual ℂ (Distribution (B.Levi E))),
      IsLeviSigmaInducedRegularFunctional.{u,v,z} σ B μ Φ →
      ∃ f : SchwartzBruhat (B.Levi E), ∀ i (ψ : B.Levi E →* ℂˣ), IsUnramifiedCharacter ψ →
        ∀ (hψσ : ∀ g, ψ (leviAut σ B g) = ψ g) (hψ : IsAdmissible (twist ψ (π i))),
          twistedDistribution μ _ hψ
            (twistTwistedIntertwiner (leviAut σ B) ψ hψσ (A i)).toLinearMap f =
          Φ (twistedDistribution μ _ hψ
            (twistTwistedIntertwiner (leviAut σ B) ψ hψσ (A i)).toLinearMap)

/-- Use relative induction from the whole Levi product to obtain Laurent
expansions, then apply determinant-lattice interpolation. -/
theorem leviFiniteOrbitRealization : LeviFiniteOrbitRealizationStatement.{u,v,z,uI} σ B μ := by
  intro I _ W _ _ π hπ hirr A Φ hΦ
  choose P hP using (fun i => exists_laurent_characterTwist σ B μ (π i) (hπ i) (hirr i) (A i) Φ hΦ)
  obtain ⟨f, hf⟩ := leviDeterminantTwistInterpolation E B μ I W π hπ hirr
    (fun i => (A i).toLinearMap) Φ P (fun i χ => hP i χ _)
  refine ⟨f, fun i ψ hψ hψσ hTw => ?_⟩
  obtain ⟨χ, rfl⟩ := exists_character_comp_leviDeterminantOrder E B ψ hψ
  rw [show (twistTwistedIntertwiner (leviAut σ B) (χ.comp p) hψσ (A i)).toLinearMap =
    (A i).toLinearMap from rfl, twistedDistribution_twist_eq_comp μ (π i) (hπ i) _ _
    hψ.isOpen_ker hTw]
  exact hf i χ

end Langlands.BaseChange.TwistedLeviPaleyWiener
