import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite
import Langlands.Representation.Archimedean.GKStableMultiplicity
import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionStatement

/-! # Finite length from finiteness of irreducibles at a fixed infinitesimal character -/

open Module
open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean
open Langlands.Automorphic

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

private theorem isGKModule_restrict {K L X : Type*} [Group K] [TopologicalSpace K]
    [LieRing L] [LieAlgebra ℂ L] [AddCommGroup X] [Module ℂ X]
    (P : HarishChandraPair K L) {ρ : Representation ℂ K X}
    {π : L →ₗ⁅ℂ⁆ Module.End ℂ X} {N : Submodule ℂ X}
    (hN : PlaceComponent.IsStable ρ π N) (hgk : P.IsGKModule ρ π) :
    P.IsGKModule (PlaceComponent.restrictCompact hN) (PlaceComponent.restrictLie hN) := by
  let ρN := PlaceComponent.restrictCompact hN
  let incl := N.subtype.intertwiningMap_of_isIntertwiningMap ρN ρ fun _ _ => rfl
  refine ⟨fun x => ?_, fun x ℓ => ?_, fun γ Y hγ x ℓ => ?_, fun k Y x => ?_⟩
  · exact (FiniteVectors.isFiniteVector_map_iff incl Subtype.val_injective x).mp (hgk.1 x)
  · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    rw [← hℓ']
    exact hgk.2.1 x ℓ'
  · obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
    rw [← hℓ']
    exact hgk.2.2.1 γ Y hγ x ℓ'
  · exact Subtype.ext (hgk.2.2.2 k Y x)

private theorem exists_lift_compact_intertwiner {K L X Y : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    {P : HarishChandraPair K L} {ρ : Representation ℂ K X} {π : L →ₗ⁅ℂ⁆ Module.End ℂ X}
    (hgk : P.IsGKModule ρ π) (σ : Representation ℂ K Y)
    (q : X →ₗ[ℂ] Y) (hqs : Function.Surjective q) (hq : ∀ k x, q (ρ k x) = σ k (q x))
    {d : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ)
    {ψ : (Fin d → ℂ) →ₗ[ℂ] Y} (hψ : ψ ∈ gkIntertwiners σ d τ) :
    ∃ T ∈ gkIntertwiners ρ d τ, q ∘ₗ T = ψ :=
  CompactMaschke.exists_lift_intertwiner ρ σ
    (fun x => ⟨FiniteVectors.orbitSpan ρ x, hgk.1 x, FiniteVectors.self_mem_orbitSpan ρ x,
      fun k _ hy => (FiniteVectors.orbitSubrepresentation ρ x).apply_mem_toSubmodule k hy⟩)
    (fun ℓ x => hgk.2.1 x ℓ) q hq τ ψ hψ (fun x => hqs (ψ x))

set_option maxHeartbeats 600000 in
/-- In inner type, finiteness of the irreducible classes at a fixed infinitesimal character
implies both chain conditions for admissible modules at that character. -/
theorem infinitesimalCharacterFiniteLengthReduction :
    InfinitesimalCharacterFiniteLengthReductionStatement.{u, v, w} := by
  classical
  intro hfinite 𝔸 _ _ _ _ _ G _ _ _ R hinner χ
  have hclasses := hfinite 𝔸 G R hinner χ
  refine ⟨hclasses, ?_⟩
  intro X _ _ ρX πX hgkX hadmX hχX
  obtain ⟨m, V, _, _, ρ, π, hV, hclassify⟩ := hclasses
  -- Use the orbit span of a nonzero vector as a finite-dimensional test representation.
  have htest : ∀ i, ∃ (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
      (f : (Fin d → ℂ) →ₗ[ℂ] V i),
      Continuous τ ∧ f ∈ gkIntertwiners (ρ i) d τ ∧ f ≠ 0 := by
    intro i
    obtain ⟨hgk, hirr, -⟩ := hV i
    have : Nontrivial (V i) := hirr.1
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V i)
    let F := FiniteVectors.orbitSpan (ρ i) v₀
    have hF : ∀ (k : R.maximalCompact), ∀ y ∈ F, ρ i k y ∈ F := fun k y hy =>
      (FiniteVectors.orbitSubrepresentation (ρ i) v₀).apply_mem_toSubmodule k hy
    have : Module.Finite ℂ F := hgk.1 v₀
    let b := Module.finBasis ℂ F
    refine ⟨_, GKModuleDensity.matrixRep F hF b, GKModuleDensity.inclusion F b,
      GKModuleDensity.continuous_matrixRep F hF b hgk.2.1,
      GKModuleDensity.inclusion_mem F hF b, ?_⟩
    intro hzero
    apply hv₀
    have h := LinearMap.congr_fun hzero (b.equivFun ⟨v₀, FiniteVectors.self_mem_orbitSpan _ v₀⟩)
    simpa [GKModuleDensity.inclusion] using h
  choose d τ f hτ hf hf0 using htest
  refine GKStableSubspaces.wellFounded_of_exists_intertwiner d τ
    (fun i => hadmX (d i) (τ i) (hτ i)) ?_
  intro W N hWN
  obtain ⟨x₀, hx₀N, hx₀W⟩ := IsConcreteLE.exists_of_lt (show W.val < N.val from hWN)
  -- Find an irreducible quotient of a cyclic submodule of N/W.
  have hN : PlaceComponent.IsStable ρX πX N.val := N.prop
  let ρN := PlaceComponent.restrictCompact hN
  let πN := PlaceComponent.restrictLie hN
  have hgkN : R.IsGKModule ρN πN := isGKModule_restrict R.harishChandraPair hN hgkX
  let WN : Submodule ℂ N.val := W.val.comap N.val.subtype
  have hWNκ : ∀ k, WN ≤ WN.comap (ρN k) := fun k x hx => W.prop.1 k x hx
  have hWNπ : ∀ Y, WN ≤ WN.comap (πN Y) := fun Y x hx => W.prop.2 Y x hx
  let ρY := ρN.quotient WN hWNκ
  let πY := quotientLieAction πN WN hWNπ
  have hgkY : R.IsGKModule ρY πY := isGKModule_quotient R.harishChandraPair hgkN WN hWNκ hWNπ
  have hxY : WN.mkQ ⟨x₀, hx₀N⟩ ≠ 0 := by
    rw [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx₀W
  have htop : PlaceComponent.IsStable ρY πY ⊤ :=
    ⟨fun _ _ _ => Submodule.mem_top, fun _ _ _ => Submodule.mem_top⟩
  obtain ⟨E, hE, -, S, hSκ, hSπ, hirr⟩ :=
    exists_isIrreducibleGKModule_quotient ρY πY htop Submodule.mem_top hxY
  let ρE := PlaceComponent.restrictCompact hE
  let πE := PlaceComponent.restrictLie hE
  have hgkE : R.IsGKModule ρE πE := isGKModule_restrict R.harishChandraPair hE hgkY
  let ρQ := ρE.quotient S hSκ
  let πQ := quotientLieAction πE S hSπ
  have hgkQ : R.IsGKModule ρQ πQ := isGKModule_quotient R.harishChandraPair hgkE S hSκ hSπ
  have hχQ : HasSpecifiedInfinitesimalCharacter R πQ χ := by
    intro z
    apply LinearMap.ext
    intro q
    change envelopingAction πQ z.val q = _
    rw [Module.algebraMap_end_apply]
    obtain ⟨y, rfl⟩ := S.mkQ_surjective q
    obtain ⟨x, hx⟩ := WN.mkQ_surjective (y : N.val ⧸ WN)
    have hπN : ((envelopingAction πN z.val x : N.val) : X) =
        envelopingAction πX z.val x :=
      envelopingAction_intertwine πN πX N.val.subtype (fun _ _ => rfl) z.val x
    have hπY : WN.mkQ (envelopingAction πN z.val x) =
        envelopingAction πY z.val (WN.mkQ x) :=
      envelopingAction_intertwine πN πY WN.mkQ (fun _ _ => rfl) z.val x
    have hπE : ((envelopingAction πE z.val y : E) : N.val ⧸ WN) =
        envelopingAction πY z.val y :=
      envelopingAction_intertwine πE πY E.subtype (fun _ _ => rfl) z.val y
    have hxχ : envelopingAction πN z.val x = χ z • x := by
      apply Subtype.ext
      rw [hπN]
      change (UniversalEnvelopingAlgebra.lift ℂ πX z.val) (x : X) = χ z • (x : X)
      rw [hχX z, Module.algebraMap_end_apply]
    have hyχ : envelopingAction πE z.val y = χ z • y := by
      apply Subtype.ext
      rw [hπE, Submodule.coe_smul, ← hx, ← hπY, hxχ, map_smul]
    rw [← envelopingAction_intertwine πE πQ S.mkQ (fun _ _ => rfl), hyχ, map_smul]
  obtain ⟨i, e, he, -⟩ := hclassify (E ⧸ S) ρQ πQ hgkQ hirr hχQ
  let ψ := e.symm.toLinearMap ∘ₗ f i
  have hψ : ψ ∈ gkIntertwiners ρQ (d i) (τ i) := fun k x => by
    apply e.injective
    change e (e.symm (f i (τ i k *ᵥ x))) = e (ρQ k (e.symm (f i x)))
    have hi := hf i
    change ∀ k x, f i (τ i k *ᵥ x) = ρ i k (f i x) at hi
    simp only [he, e.apply_symm_apply, hi]
  have hψ0 : ψ ≠ 0 := by
    intro hzero
    apply hf0 i
    apply LinearMap.ext
    intro x
    apply e.symm.injective
    simpa [ψ] using LinearMap.congr_fun hzero x
  -- Lift the test intertwiner through the two quotient maps.
  obtain ⟨TE, hTE, hqE⟩ :=
    exists_lift_compact_intertwiner hgkE ρQ S.mkQ S.mkQ_surjective (fun _ _ => rfl) (τ i) hψ
  have hTY : E.subtype ∘ₗ TE ∈ gkIntertwiners ρY (d i) (τ i) := fun k x => by
    simp only [LinearMap.comp_apply]
    rw [hTE k x]
    rfl
  obtain ⟨TN, hTN, hqN⟩ :=
    exists_lift_compact_intertwiner hgkN ρY WN.mkQ WN.mkQ_surjective (fun _ _ => rfl) (τ i) hTY
  refine ⟨i, N.val.subtype ∘ₗ TN, fun k x => ?_, fun x => (TN x).2, ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [hTN k x]
    rfl
  · by_contra hall
    push Not at hall
    apply hψ0
    apply LinearMap.ext
    intro x
    have h0 : WN.mkQ (TN x) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (hall x)
    have hTE0 : TE x = 0 := Subtype.ext ((LinearMap.congr_fun hqN x).symm.trans h0)
    rw [← hqE, LinearMap.comp_apply, hTE0, map_zero, LinearMap.zero_apply]

end Langlands.RealReductive
