import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitTrace

/-! # Recovering the graded L-functions from compact diagonal characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  Langlands.LocalFactor Langlands.LocalFactor.Archimedean ArchimedeanFactors _root_.MeasureTheory
  WeylLift WeylLift.CompactLabel Module
open scoped NNReal

universe u v b

/-- The element at `-1` or the family of elements indexed by the circle. -/
inductive CompactCoordinate (M : Type v) where
  | real (g : M)
  | complex (g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M)

namespace CompactCoordinate

variable {M N : Type*}

def map (f : M → N) : CompactCoordinate M → CompactCoordinate N
  | real g => real (f g)
  | complex g => complex (fun x h => f (g x h))

/-- Transport on the compact diagonal, allowing inversion of the circle. -/
inductive Matches (γ : M → M) : CompactCoordinate M → CompactCoordinate M → Prop where
  | direct (g : CompactCoordinate M) : Matches γ g (g.map γ)
  | reverse (g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M) : Matches γ (.complex g)
      (.complex fun x h => γ (g x⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one])))

end CompactCoordinate

/-- A single grade at exponent zero, with its observed compact character on the functional. -/
inductive CompactGrade {M : Type v} [Group M] [TopologicalSpace M]
    (σ : HilbertRepresentation.{v,b} M) (ω : Dual ℂ σ.Space) :
    CompactCoordinate M → WallSpectrum → Prop where
  | real {g : M} {a : ℝˣ} {c : ℝ≥0} {hc : 0 < c} (d : RealCharacterData)
      (hd : d.exponent = 0)
      (he : ∀ v, ω (σ.action g v) = (-1 : ℂ) ^ d.parity.val * ω v) :
      CompactGrade σ ω (.real g) ⟨[(1, .real a c hc (RealBlocks.singleCharacter d (by simp [hd])))]⟩
  | complex {g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → M} {a : ℂˣ} {c : ℝ≥0} {hc : 0 < c}
      (d : ComplexCharacterData) (hd : d.exponent = 0)
      (he : ∀ x h v, ω (σ.action (g x h) v) = (x : ℂ) ^ d.weight * ω v) :
      CompactGrade σ ω (.complex g)
        ⟨[(1, .complex a c hc (ComplexBlocks.singleCharacter d (by simp [hd])))]⟩

namespace CompactGrade

private theorem parity_eq {m n : Fin 2} (h : (-1 : ℂ) ^ m.val = (-1 : ℂ) ^ n.val) : m = n := by
  fin_cases m <;> fin_cases n <;> norm_num at *

/-- Integer powers are distinguished by their values on the unit circle. -/
theorem weight_eq {m n : ℤ}
    (h : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → (x : ℂ) ^ m = (x : ℂ) ^ n) : m = n := by
  by_contra hne
  let t : ℝ := Real.pi / ↑(m - n)
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hz : z ≠ 0 := Complex.exp_ne_zero _
  have h₁ : z ^ (m - n) = 1 := by
    have he : z ^ m = z ^ n := h (Units.mk0 z hz) (Complex.norm_exp_ofReal_mul_I t)
    rw [zpow_sub₀ hz, he, div_self (zpow_ne_zero _ hz)]
  have h₂ : ((m - n : ℤ) : ℂ) * ((t : ℂ) * Complex.I) = Real.pi * Complex.I := by
    rw [← mul_assoc, ← Complex.ofReal_intCast, ← Complex.ofReal_mul]
    have hc : ((m - n : ℤ) : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hne
    rw [show ((m - n : ℤ) : ℝ) * t = Real.pi from mul_div_cancel₀ _ hc]
  unfold z at h₁
  rw [← Complex.exp_int_mul, h₂, Complex.exp_pi_mul_I] at h₁
  norm_num at h₁

private theorem regular_eq {X Y : RegularL} (h : X.L = Y.L) : X = Y := by
  cases X
  cases Y
  congr

private theorem real_eq {d e : RealCharacterData} (hd : d.exponent = 0) (he : e.exponent = 0)
    (h : d.parity = e.parity) :
    (RealBlocks.singleCharacter d (by simp [hd])).factor =
      (RealBlocks.singleCharacter e (by simp [he])).factor := by
  apply regular_eq
  change realLFactor [.character d] = realLFactor [.character e]
  rw [realLFactor_singleton, realLFactor_singleton]
  change d.lFactor = e.lFactor
  rw [RealCharacterData.lFactor, RealCharacterData.lFactor, hd, he, h]

private theorem complex_eq {d e : ComplexCharacterData} (hd : d.exponent = 0) (he : e.exponent = 0)
    (h : d.weight.natAbs = e.weight.natAbs) :
    (ComplexBlocks.singleCharacter d (by simp [hd])).factor =
      (ComplexBlocks.singleCharacter e (by simp [he])).factor := by
  apply regular_eq
  change complexLFactor [d] = complexLFactor [e]
  rw [complexLFactor_singleton, complexLFactor_singleton, ComplexCharacterData.lFactor,
    ComplexCharacterData.lFactor, hd, he, h]

variable {M : Type v} [Group M] [TopologicalSpace M] {σ : HilbertRepresentation.{v,b} M}
  {ω : Dual ℂ σ.Space} {γ : M → M}

private theorem eigen_eq (hω : ω ≠ 0) (A : σ.Space → σ.Space)
    (ha : ∀ m v, A (σ.action (γ m) v) = σ.action m (A v)) (hb : ∀ v, ω (A v) = ω v)
    {m : M} {a b : ℂ} (h : ∀ v, ω (σ.action m v) = a * ω v)
    (h' : ∀ v, ω (σ.action (γ m) v) = b * ω v) : a = b := by
  obtain ⟨v,hv⟩ : ∃ v, ω v ≠ 0 := by
    by_contra! hz
    exact hω (LinearMap.ext hz)
  apply mul_right_cancel₀ hv
  calc
    a * ω v = ω (σ.action m (A v)) := by rw [h, hb]
    _ = b * ω v := by rw [← ha, hb, h']

/-- A Whittaker-preserving coefficient map identifies the compact characters up to orientation,
so that the graded L-functions agree. -/
theorem grades_eq {g g' : CompactCoordinate M} {L L' : WallSpectrum}
    (h : CompactGrade σ ω g L) (h' : CompactGrade σ ω g' L') (hm : g.Matches γ g')
    (hω : ω ≠ 0) (A : σ.Space → σ.Space)
    (ha : ∀ m v, A (σ.action (γ m) v) = σ.action m (A v)) (hb : ∀ v, ω (A v) = ω v) :
    (L.terms.map fun x => (x.1, x.2.grade.L)) = (L'.terms.map fun x => (x.1, x.2.grade.L)) := by
  cases hm with
  | direct g =>
    cases h with
    | real d hd h =>
      cases h' with
      | real e he h' =>
        have hh := real_eq hd he (parity_eq (eigen_eq hω A ha hb h h'))
        exact congrArg (fun l : RegularL => [(1, l)]) hh
    | complex d hd h =>
      cases h' with
      | complex e he h' =>
        have hw : d.weight = e.weight := weight_eq fun x hx => eigen_eq hω A ha hb (h x hx) (h' x hx)
        exact congrArg (fun l : RegularL => [(1, l)]) (complex_eq hd he (congrArg Int.natAbs hw))
  | reverse g =>
    cases h with
    | complex d hd h =>
      cases h' with
      | complex e he h' =>
        have hw : -d.weight = e.weight := by
          apply weight_eq
          intro x hx
          have hi : ‖(↑(x⁻¹) : ℂ)‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, hx, inv_one]
          rw [zpow_neg, ← inv_zpow, ← Units.val_inv_eq_inv_val]
          exact eigen_eq hω A ha hb (h x⁻¹ hi) (h' x hx)
        exact congrArg (fun l : RegularL => [(1, l)]) (complex_eq hd he (by rw [← hw, Int.natAbs_neg]))

end CompactGrade

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S T : ParabolicPair R}

theorem WeylLift.compactGrade (w : WeylLift S T) {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup}
    {ω : Dual ℂ σ.Space} {g : CompactCoordinate T.zeroLeviSubgroup} {L : WallSpectrum}
    (h : CompactGrade (w.act σ) ω g L) : CompactGrade σ ω (g.map w.levi) L := by
  cases h with
  | real d hd he => exact .real d hd he
  | complex d hd he => exact .complex d hd he

private local instance (w : WeylLift P T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift P T) : BorelSpace w.domain := ⟨rfl⟩

variable [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ}

set_option maxHeartbeats 900000 in
/-- Read the compact character of an ambient step from its inner split chart. -/
theorem SplitWall.compactGrade {w : WeylLift P T}
    {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ω : Dual ℂ σ.Space}
    {a d : JacquetCell U} {η : Measure w.domain} {L : WallSpectrum} {H : P.splitPart} {q : ℝ≥0}
    (s : SplitWall R χ w σ ω a d η L H q) : ∃ g, CompactGrade σ ω g L := by
  cases s with
  | @real P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests s η =>
    let x : ℝˣ := -1
    have hx : ‖(x : ℝ)‖ = 1 := by simp [x]
    let g : Q.zeroLeviSubgroup := ⟨_, b.mem x hx⟩
    let e := P.refinementZeroLeviEquiv Q
    refine ⟨.real (e g), .real d hd ?_⟩
    intro v
    change ℓ (σ.action (e.symm (e g)) v) = _ * ℓ v
    rw [MulEquiv.symm_apply_apply]
    have h := b.eigen x hx v
    rw [d.character_eq] at h
    simpa [x, g] using h
  | @complex P Q w σ ℓ ι _ _ p hw hu hi hℓ d hd b a c hc ha tests s η =>
    let g : ∀ x : ℂˣ, ‖(x : ℂ)‖ = 1 → Q.zeroLeviSubgroup := fun x hx => ⟨_, b.mem x hx⟩
    let e := P.refinementZeroLeviEquiv Q
    refine ⟨.complex (fun x hx => e (g x hx)), .complex d hd ?_⟩
    intro x hx v
    change ℓ (σ.action (e.symm (e (g x hx))) v) = _ * ℓ v
    rw [MulEquiv.symm_apply_apply]
    have h := b.eigen x hx v
    rw [d.character_eq] at h
    simpa [hx, g] using h

namespace RootSpectrum

variable {D : RootSpectrum S} {q : Dual ℝ S.splitPart → ℝ≥0} {B : RootBases S} {r : ℝ≥0}
  {σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {cells : CompactLabel S → JacquetCell U}
  {ω : Dual ℂ σ.Space}

theorem RealizedAt.compactGrade {α : Dual ℝ S.splitPart} (s : D.RealizedAt q B r σ cells χ ω α) :
    ∃ g, CompactGrade σ ω g (D.blocks α) := by
  obtain ⟨l,n,_,_,wall⟩ := s
  obtain ⟨g,h⟩ := wall.compactGrade
  exact ⟨_, l.lift.compactGrade h⟩

theorem SplitWalls.compactGrades (s : D.SplitWalls q B r σ cells χ ω)
    {α : Dual ℝ S.splitPart} (ha : α ∈ S.rootDirections.roots) :
    ∃ g, CompactGrade σ ω g (D.blocks α) :=
  (s.exists_wall ha).compactGrade

/-- One compact coordinate for each direction, with no conditions off the root arrangement. -/
structure CompactCoordinates (D : RootSpectrum S) (σ : HilbertRepresentation.{v,b} S.zeroLeviSubgroup)
    (ω : Dual ℂ σ.Space) where
  coord : Dual ℝ S.splitPart → CompactCoordinate S.zeroLeviSubgroup
  grade : ∀ α ∈ S.rootDirections.roots, CompactGrade σ ω (coord α) (D.blocks α)

def SplitWalls.coordinates (s : D.SplitWalls q B r σ cells χ ω) : D.CompactCoordinates σ ω := by
  classical
  exact ⟨fun α => if h : α ∈ S.rootDirections.roots then (s.compactGrades h).choose else .real 1,
    fun α ha => by rw [dite_eq_left ha]; exact (s.compactGrades ha).choose_spec⟩

omit [MeasurableSpace G] [BorelSpace G] in
theorem CompactCoordinates.gradedTransport (C : D.CompactCoordinates σ ω)
    {e : Dual ℝ S.splitPart → Dual ℝ S.splitPart} {γ : S.zeroLeviSubgroup → S.zeroLeviSubgroup}
    (he : Set.MapsTo e ((labeling S).pos (baseLabel S)) S.rootDirections.roots)
    (hm : ∀ α ∈ (labeling S).pos (baseLabel S), (C.coord α).Matches γ (C.coord (e α)))
    (hω : ω ≠ 0) (A : σ.Space → σ.Space)
    (ha : ∀ m v, A (σ.action (γ m) v) = σ.action m (A v)) (hb : ∀ v, ω (A v) = ω v) :
    D.GradedTransport e := by
  intro α hα
  have h := C.grade α (((labeling S).chamber _).subset hα)
  rw [h.grades_eq (C.grade _ (he hα)) (hm α hα) hω A ha hb]

end RootSpectrum
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
