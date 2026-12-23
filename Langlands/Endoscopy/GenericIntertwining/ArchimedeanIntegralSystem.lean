import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSameChamber

/-! # Product, identity and inverse from integral data and simple wall crossings -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}
  {i j : CompactLabel S}

namespace RatioIntegral

/-- A normalization of the two directed integrals, with inversion on the target
of the first at imaginary twists. -/
def Reversible (D : RatioIntegral σ i j) (E : RatioIntegral σ j i) : Prop :=
  ∃ A B, D.Normalizes A ∧ E.Normalizes B ∧
    ∀ t : S.ComplexDual, (∀ X, (t X).re = 0) → ∀ F, evaluate A t (evaluate B t F) = F

theorem Reversible.inverse {D : RatioIntegral σ i j} {E : RatioIntegral σ j i}
    (h : D.Reversible E) (hσ : σ.IsUnitary) {A : RatioFamily σ i j} {B : RatioFamily σ j i}
    (hA : D.Normalizes A) (hB : E.Normalizes B) (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0)
    (F) : evaluate A t (evaluate B t F) = F := by
  obtain ⟨C, L, hC, hL, he⟩ := h
  have h₁ := hA.unique hC hσ (ν := i.lift.parameter t) (fun X => ht (i.lift.split X))
  have h₂ := hB.unique hL hσ (ν := j.lift.parameter t) (fun X => ht (j.lift.split X))
  unfold evaluate
  rw [h₁, h₂]
  exact he t ht F

end RatioIntegral

/-- The measure and scalar conditions concern only length-additive triples
and pairs in the same chamber. Inversion is required only across single walls
with both representatives equal to one. -/
structure IntegralSystem (D : ∀ i j, RatioIntegral σ i j) : Prop where
  unitary : σ.IsUnitary
  admissible : ∀ i, Admissible σ i
  same : ∀ i j, (labeling S).pos i = (labeling S).pos j → (D i j).Trivial
  compatible : ∀ i j k, (labeling S).Between i j k → (D i j).Compatible (D j k) (D i k)
  wall : ∀ X Y, (labeling S).Adjacent (chamber X) (chamber Y) →
    (D (chamber X) (chamber Y)).Reversible (D (chamber Y) (chamber X))

/-- A simultaneous choice of regular extensions. -/
structure Normalization (D : ∀ i j, RatioIntegral σ i j) where
  family : ∀ i j, RatioFamily σ i j
  normalizes : ∀ i j, (D i j).Normalizes (family i j)

variable {D : ∀ i j, RatioIntegral σ i j}

theorem IntegralSystem.exists_family (h : IntegralSystem D) (i j : CompactLabel S) :
    ∃ A, (D i j).Normalizes A := by
  refine CompactLabel.induction (fun l m => ∃ A, (D l m).Normalizes A) ?_ ?_ ?_ i j
  · intro l m he
    obtain ⟨A, hA, -⟩ := (h.same l m he).translate h.unitary he
    exact ⟨A, hA⟩
  · intro X Y he
    obtain ⟨A, _, hA, -⟩ := h.wall X Y he
    exact ⟨A, hA⟩
  · rintro l m n hb ⟨A, hA⟩ ⟨B, hB⟩
    obtain ⟨C, hC, -⟩ := (h.compatible l m n hb).join h.unitary
      (h.admissible m) (h.admissible n) hb hA hB
    exact ⟨C, hC⟩

/-- A choice exists by gallery induction without fixing any reduced expressions. -/
def IntegralSystem.normalization (h : IntegralSystem D) : Normalization D where
  family i j := (h.exists_family i j).choose
  normalizes i j := (h.exists_family i j).choose_spec

namespace Normalization

variable (A : Normalization D)

/-- The chosen smooth operators as families on the common split dual. -/
def system : RegularSystem (fun i : CompactLabel S => i.pair) (fun i => i.lift.act σ)
    (fun i => i.lift.parameter) :=
  RegularSystem.ofRatios (fun i : CompactLabel S => i.lift) σ A.family
    (fun i j => (A.normalizes i j).regular)

variable (h : IntegralSystem D)
include h

theorem diagonal (i : CompactLabel S) (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0) :
    A.system.op i i t = Representation.IntertwiningMap.id _ :=
  (h.same i i rfl).identity h.unitary (A.normalizes i i) t ht

theorem additive (i j k : CompactLabel S) (hb : (labeling S).Between i j k)
    (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0) :
    (A.system.op j k t).comp (A.system.op i j t) = A.system.op i k t :=
  (h.compatible i j k hb).comp h.unitary (h.admissible j) (h.admissible k) hb
    (A.normalizes i j) (A.normalizes j k) (A.normalizes i k) t ht

theorem adjacent (i j : CompactLabel S) (hw : (labeling S).Adjacent i j)
    (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0) :
    ∀ F, A.system.op i j t (A.system.op j i t F) = F := by
  refine adjacent_inverse (E := fun l : CompactLabel S =>
      ↥(l.pair.normalizedInductionSmooth (l.lift.act σ) (l.lift.parameter t)))
    (fun l m => A.system.op l m t) ?_ ?_ ?_ i j hw
  · intro l m n hb F
    rw [← A.additive h l m n hb t ht]
    rfl
  · intro l F
    rw [A.diagonal h l t ht]
    rfl
  · intro X Y he F
    exact (h.wall X Y he).inverse h.unitary (A.normalizes _ _) (A.normalizes _ _) t ht F

theorem identity (i : CompactLabel S) {t : S.ComplexDual} (hi : t ∈ A.system.domain i i) :
    A.system.op i i t = Representation.IntertwiningMap.id _ :=
  A.system.identity i (i.lift.act_unitary h.unitary) (A.diagonal h i) hi

/-- No length condition remains on the three labels. -/
theorem product (i j k : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hjk : t ∈ A.system.domain j k)
    (hik : t ∈ A.system.domain i k) :
    (A.system.op j k t).comp (A.system.op i j t) = A.system.op i k t :=
  A.system.product (labeling S) (A.additive h) (A.adjacent h) i j k
    (i.lift.act_unitary h.unitary) (h.admissible j) hij hjk hik

/-- The domain of the diagonal need not contain the parameter. -/
theorem inverse (i j : CompactLabel S) {t : S.ComplexDual}
    (hij : t ∈ A.system.domain i j) (hji : t ∈ A.system.domain j i) :
    (A.system.op j i t).comp (A.system.op i j t) = Representation.IntertwiningMap.id _ :=
  A.system.inverse (labeling S) (A.additive h) (A.adjacent h) i j
    (i.lift.act_unitary h.unitary) (h.admissible j) (A.diagonal h i) hij hji

end Normalization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
