import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDirectionProducts

/-! # Jacquet comparisons from single crossings of the restricted root arrangement -/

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

theorem cone_of_same (h : (labeling S).pos i = (labeling S).pos j)
    {c : ℝ} {x : i.pair.ComplexDual} (hx : x ∈ i.pair.positiveConeTranslate c) :
    (i.lift.ratio j.lift).parameter x ∈ j.pair.positiveConeTranslate c := by
  intro β hβ H hH
  let w := i.lift.ratio j.lift
  have hr := w.isRoot_split hβ.1
  refine hx _ ⟨hr, ?_⟩ _ (w.traceDual_split hH)
  rcases (i.pair.isRoot_apply_regularElement_ne_zero hr).lt_or_gt with hn | hp
  · have he : β ∈ (j.lift.ratio i.lift).inversions := ⟨hβ, hn⟩
    rw [empty_of_same h.symm] at he
    exact False.elim he
  · exact hp

private theorem translate_mem (h : (i.lift.ratio j.lift).Carries)
    (x : i.pair.ComplexDual) (F : i.pair.normalizedInductionSmooth (i.lift.act σ) x) :
    (fun g => F.val (g * (i.lift.ratio j.lift).rep)) ∈
      j.pair.normalizedInductionSmooth (j.lift.act σ) ((i.lift.ratio j.lift).parameter x) := by
  obtain ⟨t, rfl⟩ := i.lift.parameterEquiv.surjective x
  have ht : (i.lift.ratio j.lift).parameter (i.lift.parameterEquiv t) = j.lift.parameter t :=
    i.lift.ratio_parameter j.lift t
  rw [ht]
  let A := (i.lift.ratio j.lift).left (i.lift.act σ) (i.lift.parameter t) h
  have hm := (i.lift.ratioOperator j.lift (σ := σ) (t := t) A F).property
  rw [i.lift.ratioOperator_apply j.lift (σ := σ) (t := t) A F] at hm
  exact hm

/-- Translation between the models at two labels, with the target coefficient
written using the second label itself. -/
def translation (σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup)
    (h : (i.lift.ratio j.lift).Carries) (x : i.pair.ComplexDual) :
    (Ind i.pair (i.lift.act σ) x).IntertwiningMap
      (Ind j.pair (j.lift.act σ) ((i.lift.ratio j.lift).parameter x)) where
  toLinearMap :=
    { toFun := fun F => ⟨_, translate_mem (σ := σ) h x F⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  isIntertwining' u := by
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    funext g
    exact congrArg F.val (mul_assoc u⁻¹ g (i.lift.ratio j.lift).rep).symm

variable [MeasurableSpace G] {U : Subgroup G} {χ : U →* ℂˣ}
  {ω : Module.Dual ℂ σ.Space} {a b : JacquetCell U}

/-- Translation preserves the argument of the section and the integration
variable, including its Haar measure. -/
structure TranslatedCells (i j : CompactLabel S) (a b : JacquetCell U) : Prop where
  long : a.long = b.long * (i.lift.ratio j.lift).rep
  measure : ∃ e : a.domain ≃ᵐ b.domain, MeasurePreserving e a.μ b.μ ∧ ∀ n, (e n : G) = n.val

theorem TranslatedCells.entire (m : TranslatedCells i j a b)
    (h : (labeling S).pos i = (labeling S).pos j) (hw : (i.lift.ratio j.lift).Carries)
    {Ω} (he : EntireJacquet b χ (j.lift.act σ) ω Ω) :
    EntireJacquet a χ (i.lift.act σ) ω (fun x => Whittaker.functionalsComap (translation σ hw x)
      (Ω ((i.lift.ratio j.lift).parameter x))) where
  chamber := by
    obtain ⟨u, hu⟩ := he.chamber
    obtain ⟨e, hm, hn⟩ := m.measure
    refine ⟨u, fun x hx F => ?_⟩
    obtain ⟨hi, hF⟩ := hu _ (cone_of_same h hx) (translation σ hw x F)
    let f := integrand (σ := j.lift.act σ) b χ ω (translation σ hw x F)
    have eq : integrand (σ := i.lift.act σ) a χ ω F = fun n => f (e n) := by
      funext n
      have hl : Subgroup.inclusion b.le (e n) = Subgroup.inclusion a.le n := Subtype.ext (hn n)
      change ω (F.val (n.val⁻¹ * a.long)) * _ =
        ω (F.val (((e n : G)⁻¹ * b.long) * (i.lift.ratio j.lift).rep)) *
          (χ (Subgroup.inclusion b.le (e n)) : ℂ)⁻¹
      rw [hl, hn, mul_assoc, m.long]
    rw [eq, hm.integral_comp' f]
    exact ⟨hm.integrable_comp_of_integrable hi, hF⟩
  analytic p hp F hF := by
    refine he.analytic _ (hp.weyl (i.lift.ratio j.lift)) (fun z => translation σ hw (p z) (F z)) ?_
    exact fun z g hg => hF z _ (R.maximalCompact.mul_mem hg (ratio_compact i j))

variable (D : DirectionSystem σ) {t : S.ComplexDual}

omit [MeasurableSpace G] in
private theorem label_eval_eq {x y : j.pair.ComplexDual} (h : x = y)
    (L : ∀ z, Whittaker.functionals U χ (Ind j.pair (j.lift.act σ) z))
    (F : j.pair.normalizedInductionSmooth (j.lift.act σ) x)
    (H : j.pair.normalizedInductionSmooth (j.lift.act σ) y) (he : F.val = H.val) :
    (L x).val F = (L y).val H := by
  subst y
  rw [show F = H from Subtype.ext he]

theorem DirectionSystem.same_jacquet (hu : σ.IsUnitary) (ht : ∀ X, (t X).re = 0)
    (h : (labeling S).pos i = (labeling S).pos j) (m : TranslatedCells i j a b)
    {L M} (hL : EntireJacquet a χ (i.lift.act σ) ω L) (hM : EntireJacquet b χ (j.lift.act σ) ω M)
    (F : i.pair.normalizedInductionSmooth (i.lift.act σ) (i.lift.parameter t)) :
    (M (j.lift.parameter t)).val (evaluate (D.family i j) t F) = (L (i.lift.parameter t)).val F := by
  let _ := (D.data i j).space
  let _ := (D.same h).probability
  have hw := (i.lift.ratio j.lift).carries_of_empty (D.data i j).law (D.data i j).opp (empty_of_same h)
  rw [hL.unique (m.entire h hw hM), Whittaker.functionalsComap_apply]
  exact label_eval_eq (σ := σ) (j := j) (i.lift.ratio_parameter j.lift t).symm M _ _
    (funext fun g => D.translate hu h t ht F g)

namespace DirectionSystem

/-- The comparison of the evaluations in the two labeled induced spaces. -/
def Compares (D : DirectionSystem σ) (t : S.ComplexDual)
    (Ω : ∀ (l : CompactLabel S) x, Whittaker.functionals U χ (Ind l.pair (l.lift.act σ) x))
    (i j : CompactLabel S) (r : ℂ) : Prop :=
  ∀ F, r * (Ω j (j.lift.parameter t)).val (evaluate (D.family i j) t F) =
    (Ω i (i.lift.parameter t)).val F

variable {Ω : ∀ (l : CompactLabel S) x, Whittaker.functionals U χ (Ind l.pair (l.lift.act σ) x)}
  {cells : CompactLabel S → JacquetCell U}

/-- Reduce the comparison to wall crossings for labels with representative one. -/
theorem gallery (hu : σ.IsUnitary) (hi : σ.IsIrreducible) (ht : ∀ X, (t X).re = 0)
    (e : ∀ l, EntireJacquet (cells l) χ (l.lift.act σ) ω (Ω l))
    (m : ∀ l n, (labeling S).pos l = (labeling S).pos n → TranslatedCells l n (cells l) (cells n))
    (r : Module.Dual ℝ S.splitPart → ℂ)
    (wall : ∀ (X Y : S.splitPart) α, α ∈ (labeling S).pos (chamber X) →
      RootArrangement.Wall ((labeling S).pos (chamber X)) α →
      (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) α →
      D.Compares t Ω (chamber X) (chamber Y) (r α))
    (i j : CompactLabel S) :
    D.Compares t Ω i j (∏ α ∈ (labeling S).crossings i j, r α) := by
  refine CompactLabel.induction (fun l n => D.Compares t Ω l n
    (∏ α ∈ (labeling S).crossings l n, r α)) ?_ ?_ ?_ i j
  · intro l n h F
    rw [(labeling S).crossings_empty l n h, Finset.prod_empty, one_mul]
    exact D.same_jacquet hu ht h (m l n h) (e l) (e n) F
  · rintro X Y ⟨α, hα, hw, hy⟩
    rw [RootArrangement.Labeling.crossings_single hα hy, Finset.prod_singleton]
    exact wall X Y α hα hw hy
  · intro l n q hb h₁ h₂ F
    rw [hb.crossings_prod, ← D.comp hu hi hb t ht,
      Representation.IntertwiningMap.comp_apply, mul_assoc, h₂, h₁]

end DirectionSystem
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift.CompactLabel
