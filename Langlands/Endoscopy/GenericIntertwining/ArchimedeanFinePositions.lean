import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAngularPositions
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitWalls

/-! # Affine positions from split cocharacters in a parabolic refinement -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean ArchimedeanFactors
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical NNReal _root_.Matrix

namespace SmoothModel

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {P Q : ParabolicPair R}
  {A : ParabolicPair P.zeroLevi}

/-- Resolve a cocharacter into the inner and outer split parts, with the field
scale included in the evaluations of both components. -/
def Wall.Position.OnCoroot (p : Position) (x : A.ComplexDual) (H : P.splitPart)
    (e : ℝˣ) (v : (P.refinement A).splitPart) : Prop :=
  ∃ (c : ℝ) (Y : A.splitPart), c ≠ 0 ∧ p.slope = c ∧ x Y = e.val * p.offset ∧
    v = P.refinementSplitEquiv A (Y, (e.val * c) • H)

/-- Convert scaled cocharacter data to the normalized affine arguments. -/
theorem RootSpectrum.matches_of_coroots {E : RootSpectrum (P.refinement A)}
    {w : WeylLift P Q} {x : A.ComplexDual} {H : P.splitPart} {D : WallSpectrum}
    (e : ℝˣ) (p : Module.Dual ℝ (P.refinement A).splitPart → Position)
    (h : ∀ γ ∈ w.refinedDirections A, ∃ d : ℕ+,
      (p γ).OnCoroot x H e ((e.val * d.val) • E.axis γ) ∧
      ∀ a s : ℂ, Position.Expansion a s (E.blocks γ)
        [⟨(p γ).type, d.val * a, d.val * s⟩])
    (hD : Position.Expansion 1 0 D ((w.refinedDirections A).toList.map p)) :
    E.MatchesPositions w x H D := by
  refine ⟨fun γ => [p γ], ?_, ?_⟩
  · intro γ hγ
    obtain ⟨d, ⟨c, Y, hc, hsl, hoff, hv⟩, hb⟩ := h γ hγ
    have hd : (d.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
    have he := e.ne_zero
    let t : ℝ := (e.val * d.val)⁻¹
    refine ⟨c / d.val, div_ne_zero hc hd, t • Y, ?_, ?_⟩
    · calc
        _ = t • ((e.val * d.val) • E.axis γ) := (inv_smul_smul₀ (mul_ne_zero he hd) _).symm
        _ = _ := by
          rw [hv, ← map_smul]
          congr 1
          apply Prod.ext
          · rfl
          · change t • ((e.val * c) • H) = (c / d.val) • H
            rw [smul_smul, show t * (e.val * c) = c / d.val by unfold t; field_simp]
    · have hsl' : (d.val : ℂ) * ((c / d.val : ℝ) : ℂ) = (p γ).slope := by
        rw [hsl, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, mul_div_cancel₀ _ hd]
      have hoff' : (d.val : ℂ) * x (t • Y) = (p γ).offset := by
        rw [map_smul, Complex.real_smul, hoff]
        have he' := Complex.ofReal_ne_zero.mpr he
        have hd' : (d.val : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.pos.ne'
        unfold t
        push_cast
        field_simp
      have hpos := hb ((c / d.val : ℝ) : ℂ) (x (t • Y))
      rw [hsl', hoff'] at hpos
      exact hpos
  · have heq : ∀ l : List (Module.Dual ℝ (P.refinement A).splitPart),
        l.flatMap (fun γ => [p γ]) = l.map p := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih => rw [List.flatMap_cons, ih]; rfl
    rw [heq]
    exact hD

theorem WeylLift.refined_positive {w : WeylLift P Q}
    {γ : Module.Dual ℝ (P.refinement A).splitPart} (hγ : γ ∈ w.refinedDirections A) :
    γ ∈ (labeling (P.refinement A)).pos (baseLabel (P.refinement A)) := by
  obtain ⟨β, ⟨hb, _⟩, rfl⟩ := mem_refinedDirections.mp hγ
  exact ⟨⟨β, hb.1, rfl⟩, ((P.refinement A).rootRay_pos hb.1 _).mpr hb.2⟩

end SmoothModel

namespace ArchimedeanClassical.PinnedPath

open RelativeGrading

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P Q U V : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {L M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift (P.refinement A) U} {b : WeylLift U V} {w : WeylLift (P.refinement A) V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L)
  (hd : RootModel.EvenEntries L R)
  (w₀ : WeylLift P Q) (x : A.ComplexDual) (H₀ : P.splitPart) (D₀ : WallSpectrum)
  (f : Module.Dual ℝ (P.refinement A).splitPart → Position)

local notation "S" => P.refinement A
local notation "h₁" => le_of_eq H.weights.first

include h hd

private theorem refined_coroot (e : ℝˣ) (B : Weight n → WallBlock)
    {γ : Module.Dual ℝ (S).splitPart} (hγ : γ ∈ w₀.refinedDirections A) :
    ∃ α ∈ positive κ n, restrict L α ∈ H.P.P₁ ∧
      (Z.grading H e).weights.dir (restrict L α) = γ ∧
      (e.val * (((Z.grading H e).degree (restrict L α)).val : ℝ)) •
        (RelativeGrading.spectrum (Z.grading H e) B).standard.axis γ =
        Z.root.matrices.eval α := by
  obtain ⟨α, hα, hβ, he⟩ :=
    Z.root.positive_direction Z.hL Z.shape hd (WeylLift.refined_positive hγ)
  rw [← H.weights.first] at hβ
  refine ⟨α, hα, hβ, he, ?_⟩
  rw [← he]
  exact Z.scaledAxis_eq H e B (baseLabel (S)) (x := α) (by rw [h]; trivial)
    (Finset.mem_union_left _ hβ)

section Real

variable (φ : ClassicalAdjoint.Parameter L .split component) (hφ : φ.Bounded)
  (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => realBlocks H.P Z.hL h₁ ht φ.angularReal (φ.angularReal_bounded hφ) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z.grading H 1) 𝒲

set_option maxHeartbeats 800000 in
/-- Match the angular real parameter on a refinement by testing the original
parameter at `j` and resolving the coroot in the two split parts. -/
theorem real_matches
    (hf : ∀ γ ∈ w₀.refinedDirections A, ∀ α ∈ positive κ n, restrict L α ∈ H.P.P₁ →
      (Z.grading H 1).weights.dir (restrict L α) = γ →
      (f γ).OnCoroot x H₀ 1 (Z.root.matrices.eval α) ∧
      ∃ j : Fin 2, (f γ).type = .inl j ∧ φ.rootValue α RealWeil.j = (-1 : ℂ) ^ j.val)
    (hD : Position.Expansion 1 0 D₀ ((w₀.refinedDirections A).toList.map f)) :
    (Ξ).standard.MatchesPositions w₀ x H₀ D₀ := by
  refine RootSpectrum.matches_of_coroots 1 f ?_ hD
  intro γ hγ
  obtain ⟨α, hα, hβ, he, hv⟩ := Z.refined_coroot H h hd w₀ 1 (𝒲) hγ
  obtain ⟨hc, j, hj, hj'⟩ := hf γ hγ α hα hβ he
  refine ⟨(Z.grading H 1).degree (restrict L α), hv.symm ▸ hc, ?_⟩
  obtain ⟨χ, hχ, _, hval, hp, _⟩ := Z.real_sign_spectrum H h hα hβ ht
    φ.angularReal (φ.angularReal_bounded hφ) u m hm (fun _ => φ.angularReal_radial α)
  have hsign := hval RealWeil.j
  rw [RealWeil.abelianCoordinate_j] at hsign
  change _ = φ.rootValue α (realAngular RealWeil.j) at hsign
  rw [realAngular_j, hj'] at hsign
  intro t s
  rw [he] at hp
  rw [hp, hj]
  exact Position.sign_expansion _ χ hχ t s hsign

end Real

section Complex

variable (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks H.P Z.hL h₁ ht φ.angularComplex
  (φ.angularComplex_bounded hφ) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z.grading H complexDegree) 𝒲

set_option maxHeartbeats 800000 in
/-- The complex test uses the character on the unit circle and the
degree-two normalization of the split cocharacter. -/
theorem complex_matches
    (hf : ∀ γ ∈ w₀.refinedDirections A, ∀ α ∈ positive κ n, restrict L α ∈ H.P.P₁ →
      (Z.grading H complexDegree).weights.dir (restrict L α) = γ →
      (f γ).OnCoroot x H₀ complexDegree (Z.root.matrices.eval α) ∧
      ∃ k : ℤ, (f γ).type = .inr k.natAbs ∧
        ∀ z : ComplexWeil, ‖(z : ℂ)‖ = 1 → φ.rootValue α z = (z : ℂ) ^ k)
    (hD : Position.Expansion 1 0 D₀ ((w₀.refinedDirections A).toList.map f)) :
    (Ξ).standard.MatchesPositions w₀ x H₀ D₀ := by
  refine RootSpectrum.matches_of_coroots complexDegree f ?_ hD
  intro γ hγ
  obtain ⟨α, hα, hβ, he, hv⟩ := Z.refined_coroot H h hd w₀ complexDegree (𝒲) hγ
  obtain ⟨hc, k, hk, hk'⟩ := hf γ hγ α hα hβ he
  refine ⟨(Z.grading H complexDegree).degree (restrict L α), hv.symm ▸ hc, ?_⟩
  obtain ⟨χ, hχ, _, hval, hp, _⟩ := Z.complex_angular_spectrum H h hα hβ ht
    φ.angularComplex (φ.angularComplex_bounded hφ) u m hm (fun _ => φ.angularComplex_radial α)
  intro t s
  rw [he] at hp
  rw [hp, hk]
  apply Position.angular_expansion
  intro z hz
  rw [hval]
  change φ.rootValue α (complexAngular z) = _
  rw [complexAngular_unit hz, hk' z hz]

end Complex
end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
