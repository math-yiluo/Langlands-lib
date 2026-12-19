import Langlands.Endoscopy.GenericIntertwining.BlockOrder
import Langlands.Endoscopy.GenericIntertwining.BlockWeylProduct
import Langlands.Endoscopy.GenericIntertwining.WeylReduction

/-! # Reduction to adjacent block exchanges on the integral domain -/

noncomputable section

open MeasureTheory

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

section Segments

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {U : Subgroup G} {D E P : Parabolic G}
  {a : Lift D E} {b : Lift E P} {w : Lift D P}

/-- An operator for a lift with its source and target Whittaker functionals. -/
structure Lift.Segment (w : Lift D P) (χ : U →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V] where
  π : Representation ℂ D.M V
  J : (D.ind π).IntertwiningMap (P.ind (w.act π))
  source : Whittaker.functionals U χ (D.ind π)
  target : Whittaker.functionals U χ (P.ind (w.act π))

variable {χ : U →* ℂˣ} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The two operators used in a split, together with the common functional
at the intermediate parabolic. The full operator is not assumed to factor. -/
structure LiftProduct.Split (p : LiftProduct a b w) (X : w.Segment χ V) where
  first : (D.ind X.π).IntertwiningMap (E.ind (a.act X.π))
  second : (E.ind (a.act X.π)).IntertwiningMap (P.ind (b.act (a.act X.π)))
  mid : Whittaker.functionals U χ (E.ind (a.act X.π))

variable {p : LiftProduct a b w} {X : w.Segment χ V}

def LiftProduct.Split.left (q : p.Split X) : a.Segment χ V :=
  ⟨X.π, q.first, X.source, q.mid⟩

def LiftProduct.Split.right (q : p.Split X) : b.Segment χ V :=
  ⟨a.act X.π, q.second, q.mid, Whittaker.functionalsComap (P.map (p.align X.π)) X.target⟩

/-- Smooth inducing action and the full integral formula for this segment. -/
def Lift.Segment.Integral (X : w.Segment χ V) [mw : MeasurableSpace w.domain] (μ : Measure w.domain) :
    Prop := IsSmooth X.π ∧ w.Realizes X.π μ X.J

variable [SecondCountableTopology G] [MeasurableSpace G]

abbrev Lift.Segment.Reduces (X : w.Segment χ V) (Cs : List ℂ) : Prop :=
  w.HasReduction X.π X.J X.source X.target Cs

/-- Compose two reductions along their common Whittaker functional. -/
theorem LiftProduct.Split.reduces (q : p.Split X)
    [ma : MeasurableSpace a.domain] [mb : MeasurableSpace b.domain] [mw : MeasurableSpace w.domain]
    {μ : Measure a.domain} {ν : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite ν] (hM : IsClosed (D.M : Set G))
    (d : WeylProductCoordinates a b) (hd : MeasurePreserving (d.chart w) (μ.prod ν) ξ)
    (hX : X.Integral ξ) (hl : q.left.Integral μ) (hr : q.right.Integral ν)
    {A B : List ℂ} (h₁ : q.left.Reduces A) (h₂ : q.right.Reduces B) : X.Reduces (A ++ B) := by
  obtain ⟨L, ⟨l⟩⟩ := h₁
  obtain ⟨R, ⟨r⟩⟩ := h₂
  exact ⟨_, ⟨WeylReduction.mul p X.π hM hX.1 d μ ν ξ hd
    (J₁ := q.first) (J₂ := q.second) hl.2 hr.2 hX.2 (Ω₁ := q.mid) l r⟩⟩

end Segments

namespace BlockModels

open GeneralLinear NormalizedIntertwining NormalizedIntertwining.Unnormalized

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance blockReduction_fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance blockReduction_fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance blockReduction_fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance blockReduction_fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance blockReduction_fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance blockReduction_glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance blockReduction_glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ}

local instance blockReduction_glSecondCountable (n : ℕ) :
    SecondCountableTopology (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearSecondCountableTopology n

variable [MeasurableSpace (GeneralLinear N F.Carrier)]
  {U : Subgroup (GeneralLinear N F.Carrier)} (χ : U →* ℂˣ)
  (V : Type v) [AddCommGroup V] [Module ℂ V]

/-- A class of block operators with coefficients in the incoming block labels. -/
abbrev SegmentFamily :=
  ∀ (B : BlockShape N) (w : Equiv.Perm (Fin B.length)),
    (weyl F B w).Segment χ V → (Fin B.length × Fin B.length → ℂ) → Prop

variable [MeasurableSpace F.Carrier] (μ : Measure F.Carrier)

/-- Closure hypotheses for a class of block operators in the convergence
region. Only adjacent exchanges need an inner reduction. -/
structure AdjacentSteps (S : SegmentFamily F χ V) : Prop where
  integral : ∀ {B w X C}, S B w X C →
    X.Integral (mw := borel (weyl F B w).domain) (weylMeasure F B w μ)
  adjacent : ∀ {B : BlockShape N} {i j : Fin B.length} {X C},
    i.val + 1 = j.val → S B (Equiv.swap i j) X C → X.Reduces [C (i, j)]
  split : ∀ {B : BlockShape N} {i j : Fin B.length} {w : Equiv.Perm (Fin B.length)} {X C},
    i.val + 1 = j.val → w ≠ 1 →
    ∀ h : permutationInversionCount B.length (w * Equiv.swap i j) =
        permutationInversionCount B.length w + permutationInversionCount B.length (Equiv.swap i j),
    S B (w * Equiv.swap i j) X C →
    ∃ q : (weylMul F B (Equiv.swap i j) w h).Split X,
      S B (Equiv.swap i j) q.left C ∧
      S (permutedShape B (Equiv.swap i j)) w q.right (C ∘ permutationOnPairs (Equiv.swap i j).symm)

variable {F χ V μ} [BorelSpace F.Carrier] [SigmaFinite μ]
  [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {S : SegmentFamily F χ V}

/-- Every nonidentity member has a reduction for each reduced block order. -/
theorem AdjacentSteps.reduces (H : AdjacentSteps F χ V μ S)
    {B : BlockShape N} {w : Equiv.Perm (Fin B.length)} {l : List (Fin B.length × Fin B.length)}
    {X C} (hX : S B w X C) (hw : w ≠ 1) (hl : BlockOrder w l) : X.Reduces (l.map C) := by
  generalize hn : l.length = n
  induction n using Nat.strong_induction_on generalizing B with
  | h n ih =>
    cases hl with
    | nil => exact (hw rfl).elim
    | @step i j w l hij hlen tail =>
      by_cases ht : w = 1
      · subst w
        have hempty : l.toFinset = ∅ := tail.enumeration.2.trans
          (BlockOrder.nil (m := B.length)).enumeration.2.symm
        have he : l = [] := by
          cases l with
          | nil => rfl
          | cons a l => simp at hempty
        subst l
        exact H.adjacent hij hX
      obtain ⟨q, h₁, h₂⟩ := H.split hij ht hlen hX
      have left := H.adjacent hij h₁
      have hlt : l.length < n := by simp only [List.length_cons, List.length_map] at hn; omega
      have right := ih _ hlt h₂ ht tail rfl
      let _ : MeasurableSpace (weyl F B (Equiv.swap i j)).domain := borel _
      let _ : MeasurableSpace (weyl F (permutedShape B (Equiv.swap i j)) w).domain := borel _
      have := sigmaFinite_weylMeasure F B (Equiv.swap i j) μ
      have := sigmaFinite_weylMeasure F (permutedShape B (Equiv.swap i j)) w μ
      obtain ⟨d, _, _, hd⟩ := exists_weylProductCoordinates F B (Equiv.swap i j) w hlen μ
      rw [List.map_cons, List.map_map]
      exact q.reduces (ma := borel (weyl F B (Equiv.swap i j)).domain)
        (mb := borel (weyl F (permutedShape B (Equiv.swap i j)) w).domain)
        (mw := borel (weyl F B (w * Equiv.swap i j)).domain)
        (B.isClosed_leviSubgroup F.Carrier) d hd (H.integral hX) (H.integral h₁) (H.integral h₂)
        left right

/-- The coefficient equation is independent of the order of adjacent exchanges. -/
theorem AdjacentSteps.coefficient (H : AdjacentSteps F χ V μ S)
    {B : BlockShape N} {w : Equiv.Perm (Fin B.length)} {X C} (hX : S B w X C) (hw : w ≠ 1)
    (f : (standard F B).sections X.π) :
    (∏ a ∈ permutationInversions B.length w, C a) * X.target.val (X.J f) = X.source.val f := by
  obtain ⟨l, hl⟩ := BlockOrder.exists_order w
  rw [← hl.prod C]
  exact Lift.HasReduction.coefficient (H.reduces hX hw hl) f

end BlockModels
end Langlands.Endoscopy.GenericIntertwining
