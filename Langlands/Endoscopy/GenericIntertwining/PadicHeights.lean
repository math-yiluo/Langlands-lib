import Langlands.Endoscopy.GenericIntertwining.PadicTorus
import Langlands.Endoscopy.GenericIntertwining.LinearExponents
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockTwistsProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalSignedExponentStatement
import Langlands.Endoscopy.GenericIntertwining.RegularDirections

/-! # P-adic determinant heights and detection of restricted coroots -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight LocalFactor.PadicAbelian BlockModels
open EvenOrthogonal (Cuts StandardFlag)
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

/-- The same block weights both describe the unramified character on the
split center and separate each nonzero restricted coroot from zero. -/
structure PadicHeights {G : Type*} [Group G] [TopologicalSpace G] {κ : Kind} {n : ℕ}
    {k : Type*} [Field k] [TopologicalSpace k] (U : Frame κ n k G) (L : Levi κ n)
    {M : Subgroup G} {ι : Type*} [Fintype ι] (A : M →* Multiplicative (ι → ℤ))
    (q : ℝ) (wt : ι → Lattice n) : Prop where
  parameters : ∃ (qF : ℝ) (t : kˣ), PadicTorus U L M q qF t ∧ ExponentsMatch U L A q qF t wt
  detects : ∀ β ∈ (coroots κ n).image (restrict L), β ≠ 0 → ∃ i, β (wt i) ≠ 0

namespace PadicHeights

universe u v
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : PadicField.{v} p)
  {n : ℕ} (b : SplitBC.Family)
local notation "qF" => (F.canonicalTopologicalData.residueCardinality : ℝ)
local notation "qE" => (E.canonicalTopologicalData.residueCardinality : ℝ)
local notation "π₀" => uniformizerUnit F.canonicalTopologicalData

theorem linear (B : GeneralLinear.BlockShape n) :
    PadicHeights (Linear.frame F n) (Linear.level B) (blockHeight F B) qF
      (determinantWeights B) := by
  have h := linear_exponents F B π₀ (uniformizerUnit_ord _)
  refine ⟨⟨_, _, PadicTorus.linear F B, h⟩, detect_of_level h.1 (one_ne_zero : (1 : ℤ) ≠ 0) ?_⟩
  have he : (Linear.level B).level =
      ∑ j : Fin B.length, (-(j.val : ℤ)) • determinantWeights B j := by
    funext i
    rw [Finset.sum_apply]
    change -((B.coordinateBlock i).val : ℤ) =
      ∑ j : Fin B.length, (-(j.val : ℤ)) • (if B.coordinateBlock i = j then (1 : ℤ) else 0)
    simp
  rw [one_smul, he]
  exact AddSubgroup.sum_mem _ fun j _ =>
    AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _

variable (hs : ClassicalSignedExponentStatement.{u,v})
include hs

theorem splitBC (c : Cuts n) :
    ∃ wt, PadicHeights (BC.frame F b n) (BC.level b c) (splitBCBlockValuation F b c) qF wt := by
  obtain ⟨wt, h, hw, hd⟩ := classicalBlockTwists.{u,v}.1 b c
  exact ⟨wt, ⟨_, _, PadicTorus.splitBC F b c, hs.1 F b c π₀ (uniformizerUnit_ord _) wt h hw⟩, hd⟩

variable [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]

theorem unitary [Algebra.IsQuadraticExtension F.Carrier E.Carrier] (c : Cuts n) :
    ∃ wt, PadicHeights (Unitary.frame F E b n) (Unitary.level b c)
      (unitaryBlockValuation F E b c) qE wt := by
  obtain ⟨wt, h, hw, hd⟩ := classicalBlockTwists.{u,v}.2.1 b c
  exact ⟨wt, ⟨_, _, PadicTorus.unitary F E b c,
    hs.2.1 F E b c π₀ (uniformizerUnit_ord _) wt h hw⟩, hd⟩

attribute [local instance] SplitBC.padic_charZero
variable {m : ℕ} {d : F.Carrierˣ} {r : E.Carrier} (hr : r ^ 2 = algebraMap F.Carrier E.Carrier d.val)

theorem even (s : StandardFlag m d) :
    ∃ wt, PadicHeights (Even.frame m d r hr) (Even.level s r)
      (evenOrthogonalBlockValuation F s) qF wt := by
  obtain ⟨wt, h, hw, hd⟩ := (classicalBlockTwists.{u,v}.2.2 F E.Carrier r hr s).1
  exact ⟨wt, ⟨_, _, PadicTorus.even F E hr s,
    hs.2.2.1 F hr s π₀ (uniformizerUnit_ord _) wt h hw⟩, hd⟩

theorem even_full (hf : Even.FullParabolicStatement.{u}) (s : StandardFlag m d) :
    ∃ wt, PadicHeights (Even.fullFrame m d r hr) (Even.fullLevel s r)
      (fullOrthogonalBlockValuation hf F s) qF wt := by
  obtain ⟨wt, h, hw, hd⟩ := (classicalBlockTwists.{u,v}.2.2 F E.Carrier r hr s).2
  exact ⟨wt, ⟨_, _, PadicTorus.even_full F E hr s,
    hs.2.2.2 F hf hr s π₀ (uniformizerUnit_ord _) wt h hw⟩, hd⟩

end PadicHeights

theorem PadicHeights.dense {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {κ : Kind} {n : ℕ} {k : Type*} [Field k] [TopologicalSpace k]
    {U : Frame κ n k G} {L : Levi κ n} {K M : Subgroup G} {ι : Type*} [Fintype ι]
    {A : M →* Multiplicative (ι → ℤ)} {q : ℝ} {wt : ι → Lattice n}
    (h : PadicHeights U L A q wt) {S : Set (LeviParabolic M)} (hS : S.Countable)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ M V}
    {J : ∀ s, SameLeviFamily M (unramifiedTwist π A q s)}
    (hm : SameLeviFamily.MeromorphicOn K S (unramifiedTwist π A q) J)
    (hf : ∀ P ∈ S, P.HasFlatExtensions K (unramifiedTwist π A q))
    (hi : ∀ P ∈ S, ∀ g : G, ∃ (p : P.P) (k : K), g = p.val * k.val) :
    Dense {a | SameLeviFamily.RegularDirection K S (unramifiedTwist π A q) J wt
      (positiveWeights L) a} := by
  apply SameLeviFamily.dense_regularDirection hS hm hf hi
  intro β hb
  obtain ⟨hn, he⟩ := Finset.mem_erase.mp hb
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp he
  exact h.detects _ (Finset.mem_image.mpr ⟨r, Finset.mem_union_left _ hr, rfl⟩) hn

end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
