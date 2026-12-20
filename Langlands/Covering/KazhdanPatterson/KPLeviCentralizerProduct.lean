import Langlands.Covering.KazhdanPatterson.KPLeviCompactAverage
import Langlands.Covering.KazhdanPatterson.KPLeviQuotientProduct
import Mathlib.GroupTheory.NoncommCoprod

/-! # Block products enlarged by their centralizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure

variable {M : Type} [Group M] {k : ℕ} {G D : Fin k → Type}
  [∀ i, Group (G i)] [∀ i, Group (D i)]
  (α : (∀ i, G i) →* M)
local notation "Z" => Subgroup.centralizer (Set.range α)

/-- Multiply an element of the centralizer by the product of the blocks. -/
def blockCentralizerProduct : Z × (∀ i, G i) →* M :=
  MonoidHom.noncommCoprod (Z).subtype α (fun z x =>
    (Subgroup.mem_centralizer_iff.mp z.property _ ⟨x,rfl⟩).symm)

namespace blockCentralizerProduct

theorem mem_of_commute {m : M} (h : ∀ i (x : G i), Commute m (α (Pi.mulSingle i x))) :
    m ∈ (blockCentralizerProduct α).range := by
  have hm : m ∈ Z := by
    apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨y,rfl⟩
    suffices α y ∈ Subgroup.centralizer {m} from
      Subgroup.mem_centralizer_singleton_iff.mp this
    rw [← blockOrderedProduct_single y]
    rw [map_blockOrderedProduct]
    exact blockOrderedProduct_mem fun i => Subgroup.mem_centralizer_singleton_iff.mpr (h i (y i)).eq.symm
  exact ⟨(⟨m,hm⟩,1),show m * α 1 = m by rw [map_one,mul_one]⟩

theorem mem_single (i) (x : G i) : α (Pi.mulSingle i x) ∈ (blockCentralizerProduct α).range :=
  ⟨(1,Pi.mulSingle i x),one_mul _⟩

/-- Replace every block by a group mapping onto it. The centralizer is
computed before the replacement. -/
def pullback (w : ∀ i, D i →* G i) : Z × (∀ i, D i) →* M :=
  (blockCentralizerProduct α).comp ((MonoidHom.id Z).prodMap
    (MonoidHom.pi fun i => (w i).comp (Pi.evalMonoidHom _ i)))

theorem pullback_single (w : ∀ i, D i →* G i) (i) (x : D i) :
    pullback α w (1,Pi.mulSingle i x) = α (Pi.mulSingle i (w i x)) := by
  change 1 * α (fun l => w l ((Pi.mulSingle i x : ∀ a, D a) l)) = _
  rw [one_mul]
  congr 1
  funext l
  by_cases hl : l = i
  · subst l
    simp
  · simp [Pi.mulSingle_eq_of_ne hl]

variable [TopologicalSpace M] [IsTopologicalGroup M]
  [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (D i)]
  {j : ∀ i, G i →* M}

omit [∀ i, TopologicalSpace (D i)] in
theorem continuous (hj : ∀ i (x : G i), α (Pi.mulSingle i x) = j i x)
    (hc : ∀ i, Continuous (j i)) : Continuous α := by
  have he (x : ∀ i, G i) : α x = blockOrderedProduct (fun i => j i (x i)) := by
    conv_lhs => rw [← blockOrderedProduct_single x]
    simp only [map_blockOrderedProduct, hj]
  have h : ∀ l : List (Fin k), Continuous fun x : ∀ i, G i =>
      (l.map (fun i => j i (x i))).prod := by
    intro l
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact ((hc i).comp (continuous_apply i)).mul ih
  exact (h Finset.univ.toList).congr (fun x => (he x).symm)

theorem isBlockQuotient (hs : Function.Surjective (blockCentralizerProduct α))
    (hj : ∀ i (x : G i), α (Pi.mulSingle i x) = j i x) (hc : ∀ i, Continuous (j i))
    (w : ∀ i, D i →* G i) (hw : ∀ i, Continuous (w i)) (hsw : ∀ i, Function.Surjective (w i)) :
    IsBlockQuotient j (pullback α w) := by
  refine ⟨?_,?_,?_⟩
  · exact (continuous_subtype_val.comp continuous_fst).mul ((continuous α hj hc).comp
      (continuous_pi fun i => (hw i).comp ((continuous_apply i).comp continuous_snd)))
  · intro m
    obtain ⟨⟨z,x⟩,rfl⟩ := hs m
    choose d hd using fun i => hsw i (x i)
    exact ⟨(z,d),show z.val * α (fun i => w i (d i)) = z.val * α x by rw [funext hd]⟩
  · intro i m
    simp only [pullback_single, hj]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨x,rfl⟩
      obtain ⟨d,rfl⟩ := hsw i x
      exact ⟨d,rfl⟩

theorem compactBlockTest [LocallyCompactSpace M] [T2Space M] [SecondCountableTopology M]
    [∀ i, IsTopologicalGroup (D i)] [∀ i, LocallyCompactSpace (D i)] [∀ i, T2Space (D i)]
    [∀ i, SecondCountableTopology (D i)] [MeasurableSpace M] [BorelSpace M]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {ρ : Representation ℂ M E} {hn : ∀ g x, ‖ρ g x‖ = ‖x‖}
    {hm : ∀ x, StronglyMeasurable fun g => ρ g x} {μ : Measure M} [IsHaarMeasure μ]
    (hs : Function.Surjective (blockCentralizerProduct α))
    (hj : ∀ i (x : G i), α (Pi.mulSingle i x) = j i x) (hc : ∀ i, Continuous (j i))
    (w : ∀ i, D i →* G i) (hw : ∀ i, Continuous (w i)) (hsw : ∀ i, Function.Surjective (w i))
    (hT : HasCompactIntegratedAction ρ hn hm μ) (hρ : ∀ x, Continuous fun g => ρ g x) :
    HasCompactBlockTest (fun i => ρ.comp (j i)) := by
  have : SecondCountableTopology Z := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : LocallyCompactSpace Z := (Set.isClosed_centralizer (Set.range α)).locallyCompactSpace
  exact (isBlockQuotient α hs hj hc w hw hsw).compactBlockTest hT hρ

end blockCentralizerProduct
end Langlands.KazhdanPatterson
