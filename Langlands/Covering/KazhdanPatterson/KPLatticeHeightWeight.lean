import Langlands.Covering.KazhdanPatterson.KPProjectedVolume
import Langlands.Covering.KazhdanPatterson.KPHeightPolytope
import Langlands.Covering.KazhdanPatterson.KPTameWeightedUnit
import Langlands.Global.LocalModularCharacter.HaarScaleNorm

/-! # A local orbital weight from the projected volumes of a lattice -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Langlands.KazhdanPatterson.KPLeviClass

open GeneralLinear (BlockShape)
open GeneralLinearGroup (integralSubgroup mem_integralSubgroup)
open ProjectedVolume Chambers MeasureTheory
open HarmonicAnalysis.GeneralLocalField
open scoped Classical _root_.Matrix

variable {r : ℕ} (B : BlockShape (r+1))
  {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
local notation "I" => Fin B.length
local notation "J" => Fin (r+1)
local notation "G" => GeneralLinear (r+1) F
local notation "O" => FML.ringOfIntegers F
local notation "K" => integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "L" => Set.univ.pi (fun _ : Fin (r+1) => (FML.ringOfIntegers F : Set F))
local notation "ι" => B.leviEmbedding F

attribute [local instance] HarmonicAnalysis.GeneralLocalField.secondCountableTopology
  HarmonicAnalysis.GeneralLocalField.pseudoMetrizableSpace HarmonicAnalysis.GeneralLocalField.t2Space
local instance meas : MeasurableSpace F := borel F
local instance bs : BorelSpace F := ⟨rfl⟩

/-- The column action on the ambient additive group. -/
def columnAction (g : G) : (J → F) ≃ₜ+ (J → F) :=
  Global.linearPiContinuousAddEquiv (Matrix.GeneralLinearGroup.toLin g).toLinearEquiv

private theorem columnAction_mul (g z : G) (x : J → F) :
    columnAction (g * z) x = columnAction g (columnAction z x) := by
  change (g.val * z.val) *ᵥ x = g.val *ᵥ z.val *ᵥ x
  rw [Matrix.mulVec_mulVec]

private theorem integral_box : Box (L) :=
  ⟨isCompact_univ_pi (fun _ => isCompact_integer F),
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_integer F),
    ⟨0,fun _ _ => (O).zero_mem⟩⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem integral_splits (s : Set J) : Splits s (L) := by
  intro x hx y hy i hi
  by_cases h : i ∈ s
  · simpa only [splice, ite_eq_left h] using hx i hi
  · simpa only [splice, ite_eq_right h] using hy i hi

private theorem integral_stable {k : G} (hk : k ∈ K) : columnAction k '' L = L := by
  have hh (u : G) (hu : u ∈ K) {v : J → F} (hv : v ∈ L) : columnAction u v ∈ L := by
    intro i _
    change (∑ j, u i j * v j) ∈ O
    exact (O).sum_mem fun j _ => (O).mul_mem ((mem_integralSubgroup _ _ _).mp hu |>.1 i j)
      (hv j (Set.mem_univ _))
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hh k hk hx
  · intro hv
    refine ⟨_,hh k⁻¹ ((K).inv_mem hk) hv,?_⟩
    rw [← columnAction_mul, mul_inv_cancel]
    exact Matrix.one_mulVec v

/-- The rows belonging to a set of blocks. -/
def rows (s : Finset I) : Set J := B.coordinateBlock ⁻¹' (s : Set I)

/-- The logarithmic volume of the projection of the column lattice to a
union of row blocks, relative to the standard integral lattice. -/
def latticeHeight (g : G) (s : Finset I) : ℝ :=
  relative Measure.addHaar (columnAction g '' L) (L) (rows B s)

/-- The volume of the convex hull of the height vectors over all orders. -/
def latticeWeight (o : I) (g : G) : ℂ := heightVolume o (latticeHeight B g)

theorem latticeHeight_right (g k : G) (hk : k ∈ K) : latticeHeight B (g * k) = latticeHeight B g := by
  have he : columnAction (g * k) '' L = columnAction g '' L := by
    rw [show ⇑(columnAction (g * k)) = (columnAction g) ∘ (columnAction k) from
      funext (columnAction_mul g k), Set.image_comp, integral_stable hk]
  funext s
  rw [latticeHeight, latticeHeight, he]

theorem latticeHeight_empty (g : G) : latticeHeight B g ∅ = 0 := by
  rw [latticeHeight, show rows B ∅ = ∅ by simp [rows]]
  exact relative_empty _ ((integral_box (r := r) (F := F)).map (columnAction g)).2.2 _

private theorem action_splice {g : G} {s : Finset I}
    (hg : ∀ i j : I, ∀ a b, g (B.index i a) (B.index j b) ≠ 0 → (i ∈ s ↔ j ∈ s))
    (x y : J → F) : columnAction g (splice (rows B s) x y) =
      splice (rows B s) (columnAction g x) (columnAction g y) := by
  have hh (a b : J) (h : g a b ≠ 0) : a ∈ rows B s ↔ b ∈ rows B s := by
    obtain ⟨⟨i,u⟩,rfl⟩ := B.indexEquiv.surjective a
    obtain ⟨⟨j,v⟩,rfl⟩ := B.indexEquiv.surjective b
    simpa only [rows,Set.mem_preimage,Finset.mem_coe,BlockShape.coordinateBlock,
      Equiv.symm_apply_apply] using hg i j u v h
  funext i
  change (∑ j, g i j * splice (rows B s) x y j) =
    if i ∈ rows B s then ∑ j, g i j * x j else ∑ j, g i j * y j
  split <;> rename_i hi <;> refine Finset.sum_congr rfl fun j _ => ?_
  · by_cases h : g i j = 0
    · rw [h,zero_mul,zero_mul]
    · simp [splice,(hh i j h).mp hi]
  · by_cases h : g i j = 0
    · rw [h,zero_mul,zero_mul]
    · simp [splice,mt (hh i j h).mpr hi]

theorem latticeHeight_split {g : G} {s : Finset I}
    (hg : ∀ i j : I, ∀ a b, g (B.index i a) (B.index j b) ≠ 0 → (i ∈ s ↔ j ∈ s))
    (t : Finset I) : latticeHeight B g t = latticeHeight B g (t ∩ s) + latticeHeight B g (t \ s) := by
  have hL := integral_box (F := F) (r := r)
  have hs := integral_splits (F := F) (rows B s)
  have he := relative_split Measure.addHaar (hL.map (columnAction g)) hL
    (hs.map (action_splice B hg)) hs (rows B t)
  simpa only [latticeHeight, rows, Finset.coe_inter, Finset.coe_sdiff, Set.preimage_inter,
    Set.preimage_sdiff] using he

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem levi_cut (l : B.Levi F) (s : Finset I) (i j : I) (a : Fin (B.size i))
    (b : Fin (B.size j)) (h : ι l (B.index i a) (B.index j b) ≠ 0) : i ∈ s ↔ j ∈ s := by
  have : i = j := by
    by_contra hn
    exact h (B.leviEmbedding_apply_ne F l a b hn)
  rw [this]

theorem latticeHeight_levi (l : B.Levi F) (s : Finset I) :
    latticeHeight B (ι l) s = ∑ i ∈ s, latticeHeight B (ι l) {i} := by
  induction s using Finset.induction_on with
  | empty => rw [latticeHeight_empty, Finset.sum_empty]
  | @insert i s hi ih =>
    have he := latticeHeight_split B (levi_cut B l {i}) (insert i s)
    rw [show insert i s ∩ ({i} : Finset I) = {i} by ext; simp,
      show insert i s \ ({i} : Finset I) = s by ext; simp; grind, ih] at he
    rw [he, Finset.sum_insert hi]

theorem latticeHeight_left (l : B.Levi F) (g : G) (s : Finset I) :
    latticeHeight B (ι l * g) s = latticeHeight B g s + latticeHeight B (ι l) s := by
  have hL := integral_box (F := F) (r := r)
  have hg := hL.map (columnAction g)
  have he := action_splice B (levi_cut B l s)
  have hs := (integral_splits (F := F) (rows B s)).map (e := columnAction (ι l)) he
  unfold latticeHeight
  rw [show ⇑(columnAction (ι l * g)) = (columnAction (ι l)) ∘ (columnAction g) from
    funext (columnAction_mul _ _), Set.image_comp,
    relative_trans _ (hg.map _) (hL.map _) hL hs, relative_map _ hg hL _ he]

/-- The lattice volume weight has all three properties required for the tame
comparison. The omitted coordinate may be chosen arbitrarily. -/
theorem isLeviWeight_latticeWeight (o : I) : IsLeviWeight B (latticeWeight B (F := F) o) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g k hk
    rw [latticeWeight, latticeWeight, latticeHeight_right B g k hk]
  · intro g S hS hSc hg
    obtain ⟨T,hT,ho,hg'⟩ : ∃ T : Set I, T.Nonempty ∧ o ∉ T ∧
        (∀ i j : I, ∀ a b, g (B.index i a) (B.index j b) ≠ 0 → (i ∈ T ↔ j ∈ T)) := by
      by_cases ho : o ∈ S
      · exact ⟨Sᶜ,hSc,fun h => h ho,fun i j a b he => not_congr (hg i j a b he)⟩
      · exact ⟨S,hS,ho,hg⟩
    have hsplit := latticeHeight_split B (s := T.toFinset) (g := g) (by simpa using hg')
    rw [latticeWeight, heightVolume_zero_of_split o T.toFinset (by simpa using hT)
      (by simpa using ho) (latticeHeight_empty B g) hsplit, Complex.ofReal_zero]
  · intro l g
    unfold latticeWeight
    congr 1
    apply heightVolume_translate o (fun i => latticeHeight B (ι l) {i})
    intro s
    rw [latticeHeight_left, latticeHeight_levi B l s]

open CharZeroLocalField (residueChar)
open NormalizedTwoCocycle.Extension (projection)
open JacquetLanglands (IsRegularSemisimple)
open BaseChange QuotientIntegration
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] glMeasurableSpace glBorelSpace leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable {n : ℕ} {c : ℤ} [NeZero n] [CharZero F]
  (hnF : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (ε : rootsOfUnity n F →* ℂˣ)

/-- Tame unit matching with the volume weight of the projected lattice heights. -/
theorem tame_lattice_weighted_unit (hD : D.base.toSubgroup = K) (hr : 1 < r+1)
    (hn : n.Coprime (residueChar F)) (hζ : (primitiveRoots n F).Nonempty)
    (h1 : KPMezoAssumptionOne n (r+1) c) {x : B.Levi F} (hx : KPPrimaryLevi B x)
    (hreg : IsRegularSemisimple ((ι x) ^ n)) (i o : I)
    (ν : Measure (LeftQuotient (glCentralizer ((ι x) ^ n)))) [IsFiniteMeasureOnCompacts ν] :
    (∀ b : relativeRoots B i n F, Integrable
      (fun q => weightedUnit (ι (translate B x b.val)) (latticeWeight B o) q.out) ν) ∧
    Integrable (fun q => weightedCoveredUnit hnF κ H D ε (ι x) (latticeWeight B o) q.out) ν ∧
    HasSum (fun b : relativeRoots B i n F =>
      ∫ q, weightedUnit (ι (translate B x b.val)) (latticeWeight B o) q.out ∂ν)
      (∫ q, weightedCoveredUnit hnF κ H D ε (ι x) (latticeWeight B o) q.out ∂ν) :=
  tame_weighted_unit B hnF κ H D ε hD hr hn hζ h1 hx hreg i (isLeviWeight_latticeWeight B o) ν

end Langlands.KazhdanPatterson.KPLeviClass
