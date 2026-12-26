import Langlands.Endoscopy.Tempered.LeviNaturalityStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminationProof
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # Naturality of paired operators on restriction to a subgroup of index at most two

This file proves `LeviNaturalityStatement`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe m v j

section Algebra
variable {M V W : Type*} [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] {π : Representation ℂ M V} {ρ : Representation ℂ M W}
    {χ : M →* ℂˣ} {θ : M ≃* M}

private theorem twist_move (D : π.Equiv (twist χ ρ)) (g : M) (x : V) :
    D (π g x) = (χ g : ℂ) • ρ g (D x) :=
  Representation.IntertwiningMap.isIntertwining _ _ D.toIntertwiningMap g x

private def transportSign (h : ∀ g, χ (θ g) = χ g) (D : π.Equiv (twist χ ρ))
    (A : Extension θ ρ) : Extension θ π :=
  Representation.Equiv.mk (D.toLinearEquiv.trans (A.toLinearEquiv.trans D.toLinearEquiv.symm))
    (by
      intro g
      ext x
      change D.symm (A (D (π g x))) = π (θ g) (D.symm (A (D x)))
      apply D.injective
      change D (D.symm (A (D (π g x)))) = D (π (θ g) (D.symm (A (D x))))
      have hA : A (ρ g (D x)) = ρ (θ g) (A (D x)) :=
        Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g _
      have sm (z : ℂ) (v : W) : A (z • v) = z • A v := map_smul A.toLinearEquiv z v
      rw [D.apply_symm_apply, twist_move, twist_move, D.apply_symm_apply, h,
        sm, hA])

private theorem components (H : Subgroup M)
    (hχ : ∀ g, (χ g : ℂ) = if g ∈ H then 1 else -1)
    (p : V →ₗ[ℂ] W) (hp : ∀ g ∈ H, ∀ x, p (π g x) = ρ g (p x)) :
    ∃ q : V →ₗ[ℂ] W, (∀ g x, (p + q) (π g x) = ρ g ((p + q) x)) ∧
      (∀ g x, (p - q) (π g x) = (χ g : ℂ) • ρ g ((p - q) x)) := by
  by_cases h : ∀ g, g ∈ H
  · refine ⟨0, fun g x => ?_, fun g x => ?_⟩ <;> simp [hχ, h, hp g (h g)]
  push Not at h
  obtain ⟨e, he⟩ := h
  let q := ρ e⁻¹ ∘ₗ p ∘ₗ π e
  have mem (g : M) (hg : (χ g : ℂ) = 1) : g ∈ H := by
    by_contra hn
    rw [hχ, ite_eq_right hn] at hg
    norm_num at hg
  have hei : e⁻¹ ∉ H := fun h' => he (H.inv_mem_iff.mp h')
  have commute (g : M) (hg : g ∈ H) (x : V) : q (π g x) = ρ g (q x) := by
    have hmem : e * g * e⁻¹ ∈ H := mem _ (by
      simp only [map_mul, Units.val_mul, hχ e, hχ g, hχ e⁻¹, ite_eq_right he, ite_eq_left hg,
        ite_eq_right hei]
      norm_num)
    have hh := hp _ hmem (π e x)
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right] at hh
    change ρ e⁻¹ (p (π e (π g x))) = ρ g (ρ e⁻¹ (p (π e x)))
    rw [← Module.End.mul_apply, ← map_mul, hh, ← Module.End.mul_apply, ← map_mul,
      mul_assoc e, inv_mul_cancel_left, map_mul, Module.End.mul_apply]
  have swap (g : M) (hg : g ∉ H) (x : V) :
      q (π g x) = ρ g (p x) ∧ p (π g x) = ρ g (q x) := by
    have h₁ : e * g ∈ H := mem _ (by simp [hχ, he, hg])
    have h₂ : g * e⁻¹ ∈ H := mem _ (by
      simp only [map_mul, Units.val_mul, hχ g, hχ e⁻¹, ite_eq_right hg, ite_eq_right hei]
      norm_num)
    constructor
    · change ρ e⁻¹ (p (π e (π g x))) = _
      rw [← Module.End.mul_apply, ← map_mul, hp _ h₁, ← Module.End.mul_apply,
        ← map_mul, inv_mul_cancel_left]
    · have hh := hp _ h₂ (π e x)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul ρ] at hh
      exact hh
  refine ⟨q, fun g x => ?_, fun g x => ?_⟩
  · simp only [LinearMap.add_apply, map_add]
    by_cases hg : g ∈ H
    · rw [hp _ hg, commute _ hg]
    · rw [(swap _ hg _).1, (swap _ hg _).2, add_comm]
  · simp only [LinearMap.sub_apply, map_sub, hχ]
    by_cases hg : g ∈ H
    · rw [hp _ hg, commute _ hg, ite_eq_left hg, one_smul]
    · rw [(swap _ hg _).1, (swap _ hg _).2, ite_eq_right hg, neg_one_smul, neg_sub]

end Algebra

section Trace
variable {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
    [LocallyCompactSpace M] [TotallyDisconnectedSpace M] [MeasurableSpace M] [BorelSpace M]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ M V} {ρ : Representation ℂ M W}
    {χ : M →* ℂˣ} {θ : M ≃* M}

private theorem trace_transportSign (μ : Measure M) [μ.IsHaarMeasure]
    (hloc : IsLocallyConstant fun g => (χ g : ℂ)) (h : ∀ g, χ (θ g) = χ g)
    (ha : IsAdmissible π) (hb : IsAdmissible ρ) (D : π.Equiv (twist χ ρ))
    (A : Extension θ ρ) (f : SchwartzBruhat M) :
    twistedDistribution μ π ha (transportSign h D A).toLinearMap f =
      twistedDistribution μ ρ hb A.toLinearMap (Character.weightedTest χ hloc f) := by
  have ht := isAdmissible_of_equiv D ha
  have he : (transportSign h D A).toLinearMap = D.symm.toLinearEquiv.conj A.toLinearMap := by
    ext x
    rfl
  rw [he, twistedDistribution_eq_of_equivalent μ ht ha, twistedDistribution_apply,
    twistedDistribution_apply]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  simp only [Character.finiteRankIntegratedAction_coe]
  ext x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Hecke.integratedAction_apply,
    Hecke.integratedAction_apply]
  congr 1
  ext g
  simp only [Hecke.actionIntegrand_apply]
  change f g • ((χ g : ℂ) • ρ g (A x)) = ((χ g : ℂ) * f g) • ρ g (A x)
  rw [smul_smul, mul_comm]

end Trace

/-- Invariance of the unit-weight twisted character sum under weighting by the
component character forces the paired operators to commute with every
intertwiner of the restrictions to `H`. -/
theorem leviNaturality : LeviNaturalityStatement.{m,v,j} := by
  intro M _ _ _ _ _ _ _ _ μ _ H χ hloc hχ θ hθ horder hpres
    J _ V _ _ π ha hirr hne δ hδ A hT
  let D := fun b => (hδ b).some
  let B := fun b => transportSign hpres (D b) (A (δ b))
  have test (f : SchwartzBruhat M) : extensionCharacter μ π ha (fun _ => 1) A f =
      extensionCharacter μ π ha (fun _ => 1) B f := by
    rw [hT]
    simp only [extensionCharacter, one_smul, LinearMap.sum_apply]
    refine (Equiv.sum_comp δ (fun c => twistedDistribution μ (π c) (ha c)
      (A c).toLinearMap (Character.weightedTest χ hloc f))).symm.trans ?_
    exact Finset.sum_congr rfl fun b _ =>
      (trace_transportSign μ hloc hpres (ha b) (ha (δ b)) (D b) (A (δ b)) f).symm
  have hB := extensionDetermination μ θ hθ horder π ha hirr hne (fun _ => 1) A B
    Set.univ Submodule.span_univ (fun f _ => test f)
  have hD (b : J) (x : V b) : D b (A b x) = A (δ b) (D b x) := by
    rw [hB b one_ne_zero]
    exact (D b).apply_symm_apply _
  have full (b c : J) (p : V b →ₗ[ℂ] V c) (hp : ∀ g x, p (π b g x) = π c g (p x)) :
      p ∘ₗ (A b).toLinearMap = (A c).toLinearMap ∘ₗ p := by
    let P : (π b).IntertwiningMap (π c) := ⟨p, fun g => LinearMap.ext (hp g)⟩
    by_cases h : b = c
    · subst c
      obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism (π b) (ha b) (hirr b) P
      have hz' (x : V b) : p x = z • x :=
        congrArg (fun t : (π b).IntertwiningMap (π b) => t x) hz
      ext x
      simp only [LinearMap.comp_apply, hz', map_smul]
    · rcases Representation.IsIrreducible.bijective_or_eq_zero P with hb | hzero
      · exact (hne h ⟨P.ofBijective hb⟩).elim
      · have : p = 0 := congrArg Representation.IntertwiningMap.toLinearMap hzero
        rw [this, LinearMap.zero_comp, LinearMap.comp_zero]
  intro b c p hp
  obtain ⟨q, hpos, hneg⟩ := components H hχ p hp
  have first := full b c (p + q) hpos
  have aux := full b (δ c) ((D c).toLinearMap ∘ₗ (p - q)) (by
    intro g x
    change D c ((p - q) (π b g x)) = π (δ c) g (D c ((p - q) x))
    have sm (z : ℂ) (v : V c) : D c (z • v) = z • D c v := map_smul (D c).toLinearEquiv z v
    rw [hneg, sm, twist_move, hχ]
    split <;> simp)
  have second : (p - q) ∘ₗ (A b).toLinearMap = (A c).toLinearMap ∘ₗ (p - q) := by
    ext x
    apply (D c).injective
    exact (LinearMap.congr_fun aux x).trans (hD c ((p - q) x)).symm
  apply smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)
  dsimp only
  have hsum : p + p = (p + q) + (p - q) := by abel
  rw [two_smul, two_smul, ← LinearMap.add_comp, ← LinearMap.comp_add, hsum,
    LinearMap.add_comp, LinearMap.comp_add, first, second]

end Langlands.Endoscopy.Tempered
