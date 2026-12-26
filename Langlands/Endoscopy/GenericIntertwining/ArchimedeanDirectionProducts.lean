import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelReduction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootMeasures
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntegralSystem
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRootSpectrum

/-! # Quotient measures and scalar multiplication along reduced galleries -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive _root_.MeasureTheory Set

namespace Langlands.RealReductive.RootArrangement.Labeling

variable {W I : Type*} [AddCommGroup W] [Module ℝ W] {Φ : RootArrangement W}
  {C : Φ.Labeling I} {i j k : I}

theorem crossings_single {α : W} (hi : α ∈ C.pos i) (hj : C.pos j = cross (C.pos i) α) :
    C.crossings i j = {α} := by
  ext β
  rw [mem_crossings, hj, Finset.mem_singleton]
  constructor
  · intro h
    by_contra e
    exact h.2 (Or.inr ⟨h.1, e⟩)
  · rintro rfl
    refine ⟨hi, ?_⟩
    rintro (h | h)
    · have hn : -β ∈ C.pos i := Eq.mp (congrArg (· ∈ C.pos i) h) hi
      exact ((C.chamber i).neg_mem ((C.chamber i).subset hi)).mp hn hi
    · exact h.2 rfl

theorem Between.crossings_union [DecidableEq W] (h : C.Between i j k) :
    C.crossings i k = C.crossings i j ∪ C.crossings j k := by
  ext α
  rw [Finset.mem_union, mem_crossings, mem_crossings, mem_crossings]
  constructor
  · rintro ⟨hi, hk⟩
    by_cases hj : α ∈ C.pos j
    · exact Or.inr ⟨hj, hk⟩
    · exact Or.inl ⟨hi, hj⟩
  · rintro (⟨hi, hj⟩ | ⟨hj, hk⟩)
    · exact ⟨hi, fun hk => hj (h ⟨hi, hk⟩)⟩
    · refine ⟨?_, hk⟩
      by_contra hi
      have ha := (C.chamber j).subset hj
      exact ((C.chamber j).neg_mem ha).mp (h ⟨((C.chamber i).neg_mem ha).mpr hi,
        ((C.chamber k).neg_mem ha).mpr hk⟩) hj

theorem Between.crossings_prod {M : Type*} [CommMonoid M] (h : C.Between i j k) (f : W → M) :
    ∏ α ∈ C.crossings i k, f α = (∏ α ∈ C.crossings i j, f α) * (∏ α ∈ C.crossings j k, f α) := by
  classical
  rw [h.crossings_union, Finset.prod_union]
  exact Finset.disjoint_left.mpr fun _ hi hj =>
    ((C.mem_crossings i j).mp hi).2 ((C.mem_crossings j k).mp hj).1

end Langlands.RealReductive.RootArrangement.Labeling

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {i j k : CompactLabel S}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

/-- Multiply the directional factors at the common parameter of the two labels. -/
def directionMultiplier (f : Module.Dual ℝ S.splitPart → S.ComplexDual → ℂ)
    (i j : CompactLabel S) (x : i.pair.ComplexDual) : ℂ :=
  ∏ α ∈ (labeling S).crossings i j, f α (i.lift.parameterEquiv.symm x)

theorem directionMultiplier_apply (f : Module.Dual ℝ S.splitPart → S.ComplexDual → ℂ)
    (i j : CompactLabel S) (t : S.ComplexDual) :
    directionMultiplier f i j (i.lift.parameter t) = ∏ α ∈ (labeling S).crossings i j, f α t := by
  rw [directionMultiplier, ← i.lift.parameterEquiv_apply, i.lift.parameterEquiv.symm_apply_apply]

theorem directionMultiplier_mul (f : Module.Dual ℝ S.splitPart → S.ComplexDual → ℂ)
    (hb : (labeling S).Between i j k) (x : i.pair.ComplexDual) :
    directionMultiplier f i k x = directionMultiplier f i j x *
      directionMultiplier f j k ((i.lift.ratio j.lift).parameter x) := by
  obtain ⟨t, rfl⟩ := i.lift.parameterEquiv.surjective x
  rw [i.lift.parameterEquiv_apply, i.lift.ratio_parameter, directionMultiplier_apply,
    directionMultiplier_apply, directionMultiplier_apply]
  exact hb.crossings_prod (fun α => f α t)

private local instance {P Q : ParabolicPair R} (w : WeylLift P Q) : MeasurableSpace w.domain := borel _
private local instance {P Q : ParabolicPair R} (w : WeylLift P Q) : BorelSpace w.domain := ⟨rfl⟩

/-- A system of normalized families presented by common root coordinates and
one multiplier for each oriented direction on the common split dual. -/
structure DirectionSystem (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup) where
  bases : RootBases S
  scale : NNReal
  nonzero : scale ≠ 0
  factor : Module.Dual ℝ S.splitPart → S.ComplexDual → ℂ
  family : ∀ i j : CompactLabel S, RatioFamily σ i j
  integral : ∀ i j, (family i j).ByIntegral (bases.quotient scale i.lift j.lift)
    (directionMultiplier factor i j)

namespace DirectionSystem

variable (D : DirectionSystem σ)

def data (i j : CompactLabel S) : RatioIntegral σ i j where
  μ := D.bases.quotient D.scale i.lift j.lift
  sfinite := by
    have := D.bases.sigmaFinite D.scale i.lift j.lift D.nonzero
    infer_instance
  finite := D.bases.finite D.scale i.lift j.lift D.nonzero
  law := D.bases.measureLaw D.scale i.lift j.lift D.nonzero
  opp := (i.lift.ratio j.lift).hasOppositeRepresentatives
  scalar := directionMultiplier D.factor i j
  domain := (D.integral i j).choose
  mero := (D.integral i j).choose_spec.choose
  J := (D.integral i j).choose_spec.choose_spec.choose
  integral := (D.integral i j).choose_spec.choose_spec.choose_spec.1

def normalization : Normalization D.data where
  family := D.family
  normalizes i j := (D.integral i j).choose_spec.choose_spec.choose_spec.2

theorem same (h : (labeling S).pos i = (labeling S).pos j) : (D.data i j).Trivial := by
  refine ⟨D.bases.probability D.scale i.lift j.lift (empty_of_same h),
    univ, isOpen_univ, univ_nonempty, fun t _ => ?_⟩
  change directionMultiplier D.factor i j t = _
  rw [directionMultiplier, (labeling S).crossings_empty i j h, Finset.prod_empty]

theorem translate (hu : σ.IsUnitary) (h : (labeling S).pos i = (labeling S).pos j)
    (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) (g : G) :
    (evaluate (D.family i j) t F).val g = F.val (g * (i.lift.ratio j.lift).rep) := by
  obtain ⟨A, hA, he⟩ := (D.same h).translate hu h
  have e := (D.normalization.normalizes i j).unique hA hu
    (ν := i.lift.parameter t) (fun X => ht (i.lift.split X))
  change (D.family i j).op _ = _ at e
  rw [evaluate, e]
  exact he t F g

theorem compatible (hb : (labeling S).Between i j k) :
    (D.data i j).Compatible (D.data j k) (D.data i k) := by
  have hn := (i.lift.between_iff_noCancellation j.lift k.lift).mp hb
  exact ⟨D.bases.productChart D.scale i.lift j.lift k.lift D.nonzero hn,
    univ, isOpen_univ, univ_nonempty, fun t _ => directionMultiplier_mul D.factor hb t⟩

theorem admissible (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (i : CompactLabel S) : Admissible σ i :=
  i.pair.zeroLevi.isAdmissible_of_isIrreducible_isUnitary _ (i.lift.act_irreducible hi)
    (i.lift.act_unitary hu)

theorem comp (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (hb : (labeling S).Between i j k)
    (t : S.ComplexDual) (ht : ∀ X, (t X).re = 0) :
    (evaluate (D.family j k) t).comp (evaluate (D.family i j) t) = evaluate (D.family i k) t :=
  (D.compatible hb).comp hu (admissible hu hi j) (admissible hu hi k) hb
    (D.normalization.normalizes i j) (D.normalization.normalizes j k)
    (D.normalization.normalizes i k) t ht

end DirectionSystem
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
