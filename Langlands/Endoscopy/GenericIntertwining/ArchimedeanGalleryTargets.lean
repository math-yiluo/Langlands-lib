import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGalleryJacquet
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMinimalComparison

/-! # Passing between labeled comparisons and the original Weyl operators -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive _root_.MeasureTheory Set

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {i j k : CompactLabel S}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup}

private theorem induction_heq {P : ParabolicPair R}
    {σ τ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} (h : σ = τ) (x : P.ComplexDual) :
    HEq (P.normalizedInductionSmooth σ x) (P.normalizedInductionSmooth τ x) := by
  subst τ
  rfl

theorem target_eq (i j : CompactLabel S) (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (x : j.pair.ComplexDual) :
    j.pair.normalizedInductionSmooth ((i.lift.ratio j.lift).act (i.lift.act σ)) x =
      j.pair.normalizedInductionSmooth (j.lift.act σ) x :=
  eq_of_heq (induction_heq (i.lift.ratio_act j.lift σ) x)

/-- Identify the twice transported coefficient with that of the target label,
without changing the function on the group. -/
def identify (i j : CompactLabel S) (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (x : j.pair.ComplexDual) :
    (Ind j.pair ((i.lift.ratio j.lift).act (i.lift.act σ)) x).IntertwiningMap
      (Ind j.pair (j.lift.act σ) x) where
  toLinearMap :=
    { toFun := fun F => ⟨F.val, by rw [← target_eq i j σ x]; exact F.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' _ := rfl

theorem identify_surjective (i j : CompactLabel S) (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (x : j.pair.ComplexDual) : Function.Surjective (identify i j σ x) := by
  intro F
  exact ⟨⟨F.val, by rw [target_eq]; exact F.property⟩, rfl⟩

variable {U : Subgroup G} {χ : U →* ℂˣ}
  {ω : Module.Dual ℂ σ.Space} {t : S.ComplexDual} {r : ℂ}
  {Ω : ∀ (l : CompactLabel S) x, Whittaker.functionals U χ (Ind l.pair (l.lift.act σ) x)}

/-- Jacquet family in the target model of the ratio lift. -/
def targetFamily (Ω : ∀ (l : CompactLabel S) x, Whittaker.functionals U χ (Ind l.pair (l.lift.act σ) x))
    (i j : CompactLabel S) (x : j.pair.ComplexDual) :=
  Whittaker.functionalsComap (identify i j σ x) (Ω j x)

theorem targetFamily_nonzero (h : ∀ x, Ω j x ≠ 0) (i : CompactLabel S) (x : j.pair.ComplexDual) :
    targetFamily Ω i j x ≠ 0 := by
  intro he
  apply h x
  apply Subtype.ext
  apply LinearMap.ext
  intro F
  obtain ⟨H, rfl⟩ := identify_surjective i j σ x F
  exact congrArg (fun L => L.val H) he

open private label_eval_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanGalleryJacquet

theorem targetFamily_eval (A : RatioFamily σ i j) (t : S.ComplexDual)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) :
    (targetFamily Ω i j ((i.lift.ratio j.lift).parameter (i.lift.parameter t))).val
      (A.op (i.lift.parameter t) F) = (Ω j (j.lift.parameter t)).val (evaluate A t F) := by
  rw [targetFamily, Whittaker.functionalsComap_apply]
  exact label_eval_eq (σ := σ) (j := j) (i.lift.ratio_parameter j.lift t) (Ω j) _ _
    (i.lift.ratioOperator_apply j.lift (σ := σ) (t := t) (A.op _) F).symm

namespace DirectionSystem

variable {D : DirectionSystem σ}

theorem compares_iff (ht : ∀ X, (t X).re = 0) :
    D.Compares t Ω i j r ↔ (D.family i j).ComparisonAt (i.lift.parameter t) r
      (Ω i (i.lift.parameter t))
      (targetFamily Ω i j ((i.lift.ratio j.lift).parameter (i.lift.parameter t))) := by
  constructor
  · intro h
    refine ⟨(D.normalization.normalizes i j).regular.at_imaginary (fun X => ht (i.lift.split X)), ?_⟩
    apply LinearMap.ext
    intro F
    rw [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul, targetFamily_eval]
    exact h F
  · intro h F
    rw [← targetFamily_eval]
    exact h.eval F

variable [MeasurableSpace G] {cells : CompactLabel S → JacquetCell U}

theorem targetFamily_entire {c : JacquetCell U}
    (h : EntireJacquet c χ (j.lift.act σ) ω (Ω j)) (i : CompactLabel S) :
    EntireJacquet c χ ((i.lift.ratio j.lift).act (i.lift.act σ)) ω (targetFamily Ω i j) where
  chamber := by
    obtain ⟨u, hu⟩ := h.chamber
    exact ⟨u, fun x hx F => hu x hx (identify i j σ x F)⟩
  analytic p hp f hf := h.analytic p hp (fun z => identify i j σ (p z) (f z)) hf

theorem compares_of_jacquetComparison (ht : ∀ X, (t X).re = 0)
    (e : ∀ l, EntireJacquet (cells l) χ (l.lift.act σ) ω (Ω l))
    (h : (D.family i j).JacquetComparison (i.lift.parameter t) r (cells i) (cells j) χ ω) :
    D.Compares t Ω i j r :=
  (compares_iff ht).mpr (h.at_families (e i) (targetFamily_entire (Ω := Ω) (j := j) (e j) i))

theorem Compares.jacquetComparison (ht : ∀ X, (t X).re = 0)
    (e : ∀ l, EntireJacquet (cells l) χ (l.lift.act σ) ω (Ω l))
    (hn : ∀ l x, Ω l x ≠ 0) (h : D.Compares t Ω i j r) :
    (D.family i j).JacquetComparison (i.lift.parameter t) r (cells i) (cells j) χ ω :=
  ⟨Ω i, targetFamily Ω i j, ⟨e i, hn i⟩,
    ⟨targetFamily_entire (Ω := Ω) (j := j) (e j) i, targetFamily_nonzero (Ω := Ω) (j := j) (hn j) i⟩,
    (compares_iff ht).mp h⟩

/-- Both representatives in a wall calculation may be chosen freely inside
their respective chambers, provided the Jacquet cells translate with them. -/
theorem Compares.of_same {l n : CompactLabel S}
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (ht : ∀ X, (t X).re = 0)
    (e : ∀ a, EntireJacquet (cells a) χ (a.lift.act σ) ω (Ω a))
    (m : ∀ a b, (labeling S).pos a = (labeling S).pos b → TranslatedCells a b (cells a) (cells b))
    (hl : (labeling S).pos i = (labeling S).pos l)
    (hn : (labeling S).pos j = (labeling S).pos n) (h : D.Compares t Ω l n r) :
    D.Compares t Ω i j r := by
  have bl : (labeling S).Between i l j := by
    rw [RootArrangement.Labeling.Between, hl]
    exact inter_subset_left
  have bn : (labeling S).Between l n j := by
    rw [RootArrangement.Labeling.Between, hn]
    exact inter_subset_right
  intro F
  rw [← D.comp hu hi bl t ht, ← D.comp hu hi bn t ht,
    Representation.IntertwiningMap.comp_apply, Representation.IntertwiningMap.comp_apply,
    D.same_jacquet hu ht hn.symm (m n j hn.symm) (e n) (e j), h,
    D.same_jacquet hu ht hl (m i l hl) (e i) (e l)]

/-- A comparison on one pair of labels above each oriented wall. -/
def WallComparisons (D : DirectionSystem σ) (t : S.ComplexDual)
    (cells : CompactLabel S → JacquetCell U) (χ : U →* ℂˣ) (ω : Module.Dual ℂ σ.Space)
    (r : Module.Dual ℝ S.splitPart → ℂ) : Prop :=
  ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) α →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
    ∃ l n : CompactLabel S, (labeling S).pos (chamber X) = (labeling S).pos l ∧
      (labeling S).pos (chamber Y) = (labeling S).pos n ∧
      (D.family l n).JacquetComparison (l.lift.parameter t) (r α) (cells l) (cells n) χ ω

variable {weights : Module.Dual ℝ S.splitPart → ℂ}

theorem WallComparisons.jacquetComparison (hu : σ.IsUnitary) (hi : σ.IsIrreducible)
    (ht : ∀ X, (t X).re = 0)
    (e : ∀ l, EntireJacquet (cells l) χ (l.lift.act σ) ω (Ω l))
    (hn : ∀ l x, Ω l x ≠ 0)
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (h : D.WallComparisons t cells χ ω weights) (i j : CompactLabel S) :
    (D.family i j).JacquetComparison (i.lift.parameter t)
      (∏ α ∈ (labeling S).crossings i j, weights α) (cells i) (cells j) χ ω := by
  refine Compares.jacquetComparison ht e hn (D.gallery hu hi ht e m weights ?_ i j)
  intro X Y α hα hw hy
  obtain ⟨l, n, hl, hj, hc⟩ := h X Y α hα hw hy
  exact (compares_of_jacquetComparison ht e hc).of_same hu hi ht e m hl hj

theorem WallComparisons.minimal [BorelSpace G] (hJ : CuspidalJacquetExistence.{u,v,d})
    (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (ht : ∀ X, (t X).re = 0)
    {ℓ : σ.Space →L[ℂ] ℂ} (hℓ : ℓ ≠ 0)
    (hp : ∀ l : CompactLabel S, l.pair.IsMinimal)
    (hc : ∀ l, ∃ B, GenericCell B l.pair (cells l) χ)
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (h : D.WallComparisons t cells χ ℓ.toLinearMap weights) (i j : CompactLabel S) :
    (D.family i j).JacquetComparison (i.lift.parameter t)
      (∏ α ∈ (labeling S).crossings i j, weights α) (cells i) (cells j) χ ℓ.toLinearMap := by
  choose Ω e hn using fun l => (hc l).choose_spec.family_of_minimal (σ := l.lift.act σ)
    hJ (hp l) (l.lift.act_unitary hu) (l.lift.act_irreducible hi) (ℓ := ℓ) hℓ
  exact h.jacquetComparison hu hi ht e hn m i j

end DirectionSystem
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
