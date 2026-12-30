import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPhaseComparison
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamberVolumes
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

/-! # Recovering norm-one diagonals and both scales from the two root images -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean WeylLift Module
open scoped NNReal
open private diag_one from Langlands.Endoscopy.GenericIntertwining.ArchimedeanCompactVolume

universe u v

variable {G : Type v} [Group G]

theorem RootImages.turn_diag {F : Type*} [RCLike F] (φ : SL2.G F →* G) (x : Fˣ) :
    turn φ (sl2Diag x) = φ (sl2Diag x⁻¹) := by
  have he : sl2Weyl * sl2Diag x = sl2Diag x⁻¹ * sl2Weyl := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, sl2Diag, sl2Weyl]
  change φ sl2Weyl * φ _ * (φ sl2Weyl)⁻¹ = _
  rw [← map_mul, he, map_mul, mul_inv_cancel_right]

namespace PhaseCoordinate

variable {M N : Type v}

theorem opposite_opposite (g : PhaseCoordinate M) : g.opposite.opposite = g := by
  cases g <;> simp [opposite]
  funext x hx
  rfl

theorem map_opposite (f : M → N) (g : PhaseCoordinate M) : g.opposite.map f = (g.map f).opposite := by
  cases g <;> rfl

theorem over_map (f : M → N) (g : PhaseCoordinate M) (a : ℝˣ) : (g.map f).Over a ↔ g.Over a := by
  cases g <;> rfl

theorem over_opposite (g : PhaseCoordinate M) (a : ℝˣ) : g.opposite.Over a ↔ g.Over a := by
  cases g <;> rfl

theorem map_cancel {f : M → N} {k : N → M} (h : Function.LeftInverse k f) (g : PhaseCoordinate M) :
    (g.map f).map k = g := by
  cases g <;> simp only [map] <;> congr 1 <;> funext x hx <;> exact h _

variable [TopologicalSpace G] {L : Subgroup G} {A B : Set G}

/-- The entire norm-one map comes from a split chart with the two given root images. -/
inductive Images (A B : Set G) : PhaseCoordinate L → Prop where
  | real {g : ∀ x : ℝˣ, ‖(x : ℝ)‖ = 1 → L} {r : ℝˣ} {c : ℝ≥0} {hc : 0 < c}
      {φ : SL2.G ℝ →* G} (h : RootImages φ A B) (e : ∀ x hx, (g x hx : G) = φ (sl2Diag x)) :
      Images A B (.real g r c hc)
  | complex {g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → L} {r : ℂˣ} {c : ℝ≥0} {hc : 0 < c}
      {φ : SL2.G ℂ →* G} (h : RootImages φ A B) (e : ∀ x hx, (g x hx : G) = φ (sl2Diag x)) :
      Images A B (.complex g r c hc)

variable {g g' : PhaseCoordinate L}

theorem Images.turn [IsTopologicalGroup G] (h : Images A B g) : Images B A g.opposite := by
  cases h with
  | real r e =>
    refine .real r.turn_images (fun x hx => ?_)
    rw [RootImages.turn_diag, e]
  | complex r e =>
    refine .complex r.turn_images (fun x hx => ?_)
    rw [RootImages.turn_diag, e]

private theorem compareImages {F K : Type} [RCLike F] [RCLike K]
    {φ : SL2.G F →* G} {ψ : SL2.G K →* G} (h : RootImages φ A B) (k : RootImages ψ A B) :
    Nonempty (OppositeImages φ ψ) :=
  OppositeImages.of_ranges h.embedding k.embedding (h.upper.trans k.upper.symm)
    (h.lower.trans k.lower.symm).le

/-- Fixing the ground character leaves at most a reversal of the circle. -/
theorem Images.compare {a : ℝˣ} (h : Images A B g) (h' : Images A B g')
    (hg : g.Over a) (hg' : g'.Over a) (hs : g.SelfDual) (hs' : g'.SelfDual) :
    g = g' ∨ g = g'.opposite := by
  cases h with
  | @real f r c hc φ b e =>
    cases h' with
    | @real f' r' c' hc' ψ b' e' =>
      obtain ⟨p⟩ := compareImages b b'
      change r = a at hg
      change r' = a at hg'
      subst r r'
      have hcc : c = c' := NNReal.eq ((sq_eq_sq₀ c.coe_nonneg c'.coe_nonneg).mp
        (Eq.trans hs (Eq.symm hs')))
      subst c'
      left
      congr 1
      funext x hx
      apply Subtype.ext
      rw [e,e']
      have habs : |(x : ℝ)| = 1 := hx
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp habs with he | he
      · rw [show x = 1 from Units.ext he, diag_one, map_one, map_one]
      · rw [show x = -1 from Units.ext he]
        exact p.neg_one
    | complex b' _ =>
      obtain ⟨p⟩ := compareImages b b'
      have he := p.same_dimension
      norm_num [Complex.finrank_real_complex] at he
  | @complex f r c hc φ b e =>
    cases h' with
    | real b' _ =>
      obtain ⟨p⟩ := compareImages b b'
      have he := p.same_dimension
      norm_num [Complex.finrank_real_complex] at he
    | @complex f' r' c' hc' ψ b' e' =>
      obtain ⟨p⟩ := compareImages b b'
      change r = realToComplex a at hg
      change r' = realToComplex a at hg'
      subst r r'
      have hcc : c = c' := NNReal.eq (Eq.trans hs (Eq.symm hs'))
      subst c'
      rcases p.circle with hp | hp
      · left
        congr 1
        funext x hx
        apply Subtype.ext
        rw [e,e',hp]
      · right
        simp only [opposite]
        congr 1
        funext x hx
        apply Subtype.ext
        rw [e,e',hp x hx]

end PhaseCoordinate

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {P S T : ParabolicPair R}

open PhaseCoordinate

theorem PhaseCoordinate.Images.crossing {l : WeylLift S P} {n : WeylLift S T}
    {α : Dual ℝ S.splitPart} {g : PhaseCoordinate P.zeroLeviSubgroup}
    (h : Images (R.expSet (l.ratio n).inverseLift.reverseSpace)
      (MulAut.conj (l.ratio n).rep⁻¹ '' R.expSet (l.ratio n).reverseSpace) g)
    (hl : α ∈ l.positiveDirections) (hn : n.positiveDirections = RootArrangement.cross l.positiveDirections α) :
    Images (S.rayExp α) (S.rayExp (-α)) (g.map l.levi) := by
  cases h with
  | real b e =>
    refine .real (b.crossing l n hl hn rfl rfl) (fun x hx => ?_)
    rw [l.conjM, e]
    change _ = l.rep⁻¹ * _ * (l.rep⁻¹)⁻¹
    rw [inv_inv]
  | complex b e =>
    refine .complex (b.crossing l n hl hn rfl rfl) (fun x hx => ?_)
    rw [l.conjM, e]
    change _ = l.rep⁻¹ * _ * (l.rep⁻¹)⁻¹
    rw [inv_inv]

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {i j : JacquetCell U}

set_option maxHeartbeats 800000 in
theorem PhaseChart.images {w : WeylLift P T} {g : PhaseCoordinate P.zeroLeviSubgroup} {H : P.splitPart}
    (s : PhaseChart R χ w i j g H) :
    Images (R.expSet w.inverseLift.reverseSpace) (MulAut.conj w.rep⁻¹ '' R.expSet w.reverseSpace) g := by
  cases s with
  | real p hw a c hc ha h => exact .real (p.images h.minimal hw) (fun _ _ => rfl)
  | complex p hw a c hc ha h => exact .complex (p.images h.minimal hw) (fun _ _ => rfl)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
