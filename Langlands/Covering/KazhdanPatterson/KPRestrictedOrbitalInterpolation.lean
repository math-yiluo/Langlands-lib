import Langlands.Covering.KazhdanPatterson.KPSmoothOrbitalInterpolation

/-! # Interpolation by restrictions of ambient cover tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson.KPGenuineOrbitFamily
open _root_.AlgebraicGeometry _root_.Topology _root_.MeasureTheory
open TraceFormula QuotientIntegration Global Covering.CentralCover kpTraceAntiGenuine
open scoped CompactlySupported Classical CategoryTheory.MonObj
variable {A E H L M J : Type*} [CommGroup A] [Finite A]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [Group M] [TopologicalSpace M]
  {p : E →* H} {κ : A →* E} {q : L →* M} {kL : A →* L} {reps : J → L}
  {j : L →* E} {i : M →* H}
  {F : Type*} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {π : E →* AdelicGroupPoints F G}

/-- The compactly supported functions on a subgroup obtained by restricting
smooth compact anti-genuine tests of the ambient cover. -/
def restrictedTests (π : E →* AdelicGroupPoints F G) (κ : A →* E)
    (ε : FaithfulCoefficientCharacter A) (j : L →* E) : Submodule ℂ C_c(L, ℂ) where
  carrier := {f | ∃ g : C_c(E, ℂ), kpTraceAntiGenuine κ ε g ∧ ⇑g ∈ smoothCoverAlgebra π ∧
    ∀ x, f x = g (j x)}
  zero_mem' := ⟨0, fun _ _ => (mul_zero _).symm, (smoothCoverAlgebra π).zero_mem, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨u,hu,hs,he⟩ ⟨v,hv,ht,hf⟩
    refine ⟨u + v, fun a x => ?_, (smoothCoverAlgebra π).add_mem hs ht, fun x => ?_⟩
    · simp only [CompactlySupportedContinuousMap.add_apply, hu a, hv a, mul_add]
    · exact congrArg₂ (· + ·) (he x) (hf x)
  smul_mem' := by
    rintro z f ⟨u,hu,hs,he⟩
    refine ⟨z • u, fun a x => ?_, (smoothCoverAlgebra π).smul_mem hs z, fun x => ?_⟩
    · rw [CompactlySupportedContinuousMap.smul_apply, CompactlySupportedContinuousMap.smul_apply,
        hu a x, mul_smul_comm]
    · exact congrArg (z • ·) (he x)

local notation "Q" x => LeftQuotient (twistedCentralizer (MonoidHom.id _) x)
local notation:max "O" x:max => twistedOrbitFunction (MonoidHom.id _) x id
variable [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
  [MeasurableSpace L] [BorelSpace L]
  [∀ t, MeasurableSpace (Q (reps t))] [∀ t, BorelSpace (Q (reps t))]
  {ν : ∀ t, Measure (Q (reps t))}

/-- Interpolation on a closed subgroup by tests on the ambient group. The map
of projected groups needs only to be continuous and injective. -/
theorem interpolate_restriction (D : KPGenuineOrbitFamily q kL reps)
    (ε : FaithfulCoefficientCharacter A) (hπ : IsFiniteCentralCovering π)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hp : IsQuotientMap p) (hi : Function.Injective κ)
    (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y) (hk : ∀ a, p (κ a) = 1)
    (hq : IsQuotientMap q) (hj : IsClosedEmbedding j) (hc : Continuous i)
    (hin : Function.Injective i) (hcomm : ∀ x, i (q x) = p (j x)) (hl : ∀ a, j (kL a) = κ a)
    (hν : ∀ t, ν t ≠ 0) (hf : ∀ t, IsFiniteMeasureOnCompacts ((ν t).map (O (reps t))))
    (w : J →₀ ℂ) : ∃ f : E → ℂ, kpTraceAntiGenuine κ ε f ∧ IsCoverTestFunction π f ∧
      ∀ t, orbitalIntegral (reps t) (ν t) (f ∘ j) = w t := by
  let T := restrictedTests π κ ε j
  let ρ : C(H, ℝ) →ₐ[ℝ] C(M, ℝ) :=
    { toFun := fun f => f.comp ⟨i, hc⟩
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun _ _ => rfl
      map_mul' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  let R := (smoothMultipliers π p).map ρ
  have hR : R.SeparatesPoints := by
    intro x y hxy
    obtain ⟨_,⟨g,hg,rfl⟩,he⟩ := smoothMultipliers_separates hπ hsmooth hp hκ hk
      (hin.ne hxy)
    exact ⟨_,⟨ρ g, ⟨g, hg, rfl⟩, rfl⟩,he⟩
  have hker (x y) (he : q x = q y) : ∃ a, x = kL a * y := by
    obtain ⟨a,ha⟩ := hκ (j x) (j y) (by rw [← hcomm, ← hcomm, he])
    exact ⟨a, hj.injective (by rw [map_mul, hl, ha])⟩
  have ht : ∀ f ∈ (T : Set C_c(L, ℂ)), kpTraceAntiGenuine kL ε f := by
    rintro f ⟨g,hg,_,he⟩ a x
    rw [he, map_mul, hl, hg a, he]
  have hn (x : L) : ∃ f ∈ (T : Set C_c(L, ℂ)), f x ≠ 0 := by
    obtain ⟨g,⟨ha,hs⟩,hg⟩ := exists_smooth_nonzero hπ hsmooth hi ε (j x)
    let f : C_c(L, ℂ) := ⟨⟨g ∘ j, g.continuous.comp hj.continuous⟩,
      g.hasCompactSupport.comp_isClosedEmbedding hj⟩
    exact ⟨f, ⟨g,ha,hs.1,fun _ => rfl⟩,hg⟩
  have hz (c : J → ℂ) (h : ∀ f ∈ T, ∑' t, c t * orbitalIntegral (reps t) (ν t) f = 0) :
      ∀ t, c t = 0 := by
    apply D.eq_zero ε hν hf
    apply D.vanish_of_multipliers ε hq hker hf ht hn hR
    rintro f ⟨g,ha,hs,he⟩ _ ⟨b,hb,rfl⟩
    let m := b.comp (⟨p, hp.continuous⟩ : C(E, H)) • g
    have hm : kpTraceAntiGenuine κ ε m := by
      intro a x
      change b (p (κ a * x)) • g (κ a * x) = _ * (b (p x) • g x)
      rw [map_mul, hk, one_mul, ha, mul_smul_comm]
    have hsm : ⇑m ∈ smoothCoverAlgebra π := by
      change (fun x => b (p x) • g x) ∈ smoothCoverAlgebra π
      simp only [Complex.real_smul]
      exact (smoothCoverAlgebra π).mul_mem hb hs
    let u := (ρ b).comp (⟨q,hq.continuous⟩ : C(L,M)) • f
    refine h u ⟨m,hm,hsm,fun x => ?_⟩
    change b (i (q x)) • f x = b (p (j x)) • g (j x)
    rw [hcomm, he]
  obtain ⟨f,⟨g,ha,hs,he⟩,hw⟩ := D.interpolate hf T hz w
  have he' : ⇑f = g ∘ j := funext he
  exact ⟨g, ha, kpTrace_test_of_smooth hs g.hasCompactSupport, by rwa [← he']⟩

end Langlands.KazhdanPatterson.KPGenuineOrbitFamily
