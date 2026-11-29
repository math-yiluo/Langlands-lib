import Langlands.Cohomology.ArtinSchreierCochainDescent
import Langlands.Cohomology.ContinuousCohomologyFunctions
import Langlands.Cohomology.Profinite.OpenNormal
import Mathlib.Topology.Instances.ZMod

/-!
# Vanishing of continuous `𝔽_p`-cohomology by Artin–Schreier descent

The cochain-level Artin–Schreier descent `exists_d_eq_of_artinSchreier` gives, for a compact
totally disconnected group `π` whose levels have open kernels, cofinal among the open normal
subgroups (each open normal subgroup contains some kernel), the vanishing of the continuous
cohomology `H^(n+2)(π, ℤ/p)` with trivial coefficients.
-/

universe t v w

namespace Langlands.HomogeneousCochain

open Function CategoryTheory Topology

section LocallyConstant

variable {π : Type*} [Group π] [TopologicalSpace π] [IsTopologicalGroup π]

/-- A cochain that is right invariant under an open subgroup is locally constant. -/
theorem isLocallyConstant_of_isRightInvariant {M : Type*} [AddCommGroup M] {K : Subgroup π}
    (hK : IsOpen (K : Set π)) {m : ℕ} {F : (Fin m → π) → M}
    (hF : IsRightInvariant (K : Set π) F) : IsLocallyConstant F := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have h : ∀ᶠ y in 𝓝 x, ∀ i, (x i)⁻¹ * y i ∈ K := by
    refine Filter.eventually_all.2 fun i => ?_
    have hc : Continuous fun y : Fin m → π => (x i)⁻¹ * y i :=
      continuous_const.mul (continuous_apply i)
    refine hc.continuousAt.preimage_mem_nhds (hK.mem_nhds ?_)
    simp only [inv_mul_cancel, SetLike.mem_coe]
    exact K.one_mem
  filter_upwards [h] with y hy
  have h' := hF x (fun i => (x i)⁻¹ * y i) hy
  simp only [mul_inv_cancel_left] at h'
  exact h'

end LocallyConstant

variable {π : Type v} [Group π] [TopologicalSpace π] [IsTopologicalGroup π] [CompactSpace π]
  [TotallyDisconnectedSpace π]
  {p : ℕ} [Fact p.Prime] {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)]
  {q : ∀ i, π →* G i} {B : ι → Type*} [∀ i, CommRing (B i)] [∀ i, MulSemiringAction (G i) (B i)]
  [∀ i, CharP (B i) p]

/-- The discrete group `ℤ/p`, lifted to a universe `t`, is a topological `ℤ/p`-module. -/
local instance continuousSMul_zmod_ulift' : ContinuousSMul (ZMod p) (ULift.{t} (ZMod p)) :=
  ⟨continuous_of_discreteTopology⟩

/-- **Vanishing of continuous `𝔽_p`-cohomology in degrees `≥ 2`.** Let `π` be a compact,
totally disconnected topological group with finite quotients `q i : π → G i` with open kernels,
such that every open normal subgroup contains some `ker q i`, and rings `B i` of characteristic
`p` with an action of `G i` satisfying the hypotheses of `exists_d_eq_of_artinSchreier`. Then
the continuous cohomology `H^(n+2)(π, ℤ/p)` with trivial coefficients vanishes. -/
theorem subsingleton_continuousCohomology_of_artinSchreier (hq : ∀ i, Surjective (q i))
    (htrace : ∀ i, ∃ t : B i, ∑ γ : G i, γ • t = 1)
    (hfix : ∀ i (b : B i), b ^ p = b → ∃ a : ZMod p, ZMod.castHom (dvd_refl p) (B i) a = b)
    (hroot : ∀ i (b : B i), ∃ j, (q j).ker ≤ (q i).ker ∧ ∃ f : B i →+* B j,
      (∀ g b', f (q i g • b') = q j g • f b') ∧ ∃ r : B j, r ^ p - r = f b)
    (hopen : ∀ i, IsOpen ((q i).ker : Set π))
    (hbasis : ∀ U : OpenNormalSubgroup π, ∃ i, (q i).ker ≤ U.toSubgroup) (n : ℕ) :
    Subsingleton (continuousCohomology.{0, v, w} (n + 2)
      (TopRep.of (ContRepresentation.trivial (ZMod p) π (ULift.{max v w} (ZMod p))))) := by
  apply subsingleton_continuousCohomology_succ (n := n + 1)
  intro F hFe hFd
  have hlc : IsLocallyConstant ⇑F := (IsLocallyConstant.iff_continuous _).2 F.continuous
  obtain ⟨U, hU⟩ := ProfiniteCohomology.exists_openNormalSubgroup_fin_of_isLocallyConstant hlc
  obtain ⟨i, hi⟩ := hbasis U
  let φ : ULift.{max v w} (ZMod p) →+ ZMod p := AddEquiv.ulift.toAddMonoidHom
  let ψ : ZMod p →+ ULift.{max v w} (ZMod p) := AddEquiv.ulift.symm.toAddMonoidHom
  let F' : (Fin (n + 3) → π) → ZMod p := fun x => φ (F x)
  have hF'e : ∀ (g : π) x, F' (fun k => g * x k) = F' x := fun g x =>
    congrArg φ (hFe g x)
  have hF'r : IsRightInvariant ((q i).ker : Set π) F' := by
    intro x y hy
    refine congrArg φ (hU _ _ fun k => ?_).symm
    rw [inv_mul_cancel_left]
    exact hi (hy k)
  have hF'd : d (n + 2) F' = 0 := by
    change d (n + 2) (fun y => φ (F y)) = 0
    rw [← d_comp φ (n + 2) ⇑F, hFd]
    funext x
    exact map_zero φ
  obtain ⟨j, E', hE'e, hE'r, hE'd⟩ :=
    exists_d_eq_of_artinSchreier hq htrace hfix hroot i hF'e hF'r hF'd
  have hcont : Continuous fun x => ψ (E' x) :=
    ((isLocallyConstant_of_isRightInvariant (hopen j) hE'r).comp ψ).continuous
  refine ⟨⟨fun x => ψ (E' x), hcont⟩, fun g x => ?_, ?_⟩
  · change ψ (E' fun k => g * x k) = ψ (E' x)
    rw [hE'e]
  · change d (n + 1) (fun y => ψ (E' y)) = ⇑F
    rw [← d_comp ψ (n + 1) E', hE'd]
    funext x
    rfl

end Langlands.HomogeneousCochain
