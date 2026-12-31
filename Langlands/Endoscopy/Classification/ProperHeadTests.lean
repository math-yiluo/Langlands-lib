import Langlands.Endoscopy.Classification.ProperHeadLevel

/-! # Fixed finite double-coset tests for inducing labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Classification Langlands.Correspondence Langlands.Weil.Local
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u v w i f h o g r

namespace LocalGroup
open Hecke HeckeAlgebra HarmonicAnalysis
variable {L : LocalGroup.{g}} (d : L.Irr.{g,r})

/-- Finite double-coset tests chosen before the label to be compared. -/
structure LabelTests where
  level : DetectingLevel d
  generators : level.Generators
  points : Finset L.X
  covers : ∀ a ∈ generators.words, a ∈ Submodule.span ℂ
    (Corner.doubleCoset level.K level.compact L.haar '' (points : Set L.X))

namespace LabelTests

theorem of_generators {P : DetectingLevel d} (C : P.Generators) : Nonempty (LabelTests d) := by
  let D := Corner.doubleCoset P.K P.compact L.haar
  have hs : (C.words : Set (Corner L.haar P.K P.compact)) ⊆ Submodule.span ℂ (Set.range D) := by
    rw [show Submodule.span ℂ (Set.range D) = ⊤ from
      Corner.span_range_doubleCoset P.K P.compact L.haar]
    exact fun _ _ => Submodule.mem_top
  obtain ⟨T,hT,h⟩ := Submodule.subset_span_finite_of_subset_span hs
  have hpre : ∀ y : T, ∃ x, D x = y.val := fun y => hT y.property
  choose x hx using hpre
  refine ⟨P,C,Finset.univ.image x,fun a ha => Submodule.span_mono ?_ (h ha)⟩
  intro y hy
  exact ⟨x ⟨y,hy⟩,Finset.mem_image_of_mem x (Finset.mem_univ _),hx ⟨y,hy⟩⟩

theorem of_matrix {k : Type f} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} (ι : L.X ≃ₜ* Langlands.GeneralLinear n k) :
    Nonempty (LabelTests d) := by
  obtain ⟨_,⟨C⟩⟩ := MatrixLevel.detecting_generators ι d
  exact of_generators d C

variable {d} (S : LabelTests d) (d' : L.Irr.{g,r})

def test (x : L.X) : SchwartzBruhat L.X :=
  Character.cornerTestFunction L.haar S.level.K S.level.compact
    (Corner.doubleCoset S.level.K S.level.compact L.haar x)

theorem test_apply (x y : L.X) : S.test x y =
    (L.haar.real (S.level.K : Set L.X) : ℂ)⁻¹ *
    (TestFunction.doubleCosetSet S.level.K x).indicator (fun _ => (1 : ℂ)) y := rfl

def Matches : Prop := ∀ x ∈ S.points, L.theta d' (S.test x) = L.theta d (S.test x)

theorem matches_iff : S.Matches d' ↔ d' = d := by
  refine ⟨fun h => Eq.symm ((S.generators.eq_iff d').mpr ?_),by rintro rfl; exact fun _ _ => rfl⟩
  have hs : Submodule.span ℂ (Corner.doubleCoset S.level.K S.level.compact L.haar ''
      (S.points : Set L.X)) ≤ LinearMap.ker
      (levelTrace d S.level.K S.level.compact - levelTrace d' S.level.K S.level.compact) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,sub_eq_zero,levelTrace_theta,levelTrace_theta]
    exact (h x hx).symm
  exact fun a ha => sub_eq_zero.mp (LinearMap.mem_ker.mp (hs (S.covers a ha)))

end LabelTests
end LocalGroup

namespace PacketTable.GeneralLinear
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{f} p}
    {e : ReciprocityCandidate F} {c : SupercuspidalMap.{f,0,max f h} F}
    {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,f,max f h,o} K)
    (R : ∀ b, WeilRow F (B.C.lDim b)) (L : ℕ → LocalGroup.{f})
local instance testTopology (F : PadicField.{f} p) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
variable (ι : ∀ n, (L n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier)
    (hc : SupercuspidalDeterminantCompatibility F e c)

/-- The entire family is specified from the groups and Weil rows, without a choice of labels. -/
structure HeadTests where
  block : ∀ b, LocalGroup.LabelTests (headLabels B R L ι hc b)

def headTests : HeadTests B R L ι hc := by
  let := F.canonicalTopologicalData.valuativeRel
  let := F.canonicalTopologicalData.localField
  exact ⟨fun b => (LocalGroup.LabelTests.of_matrix (headLabels B R L ι hc b) (ι _)).some⟩

namespace HeadTests
variable {B R L ι hc} (S : HeadTests B R L ι hc)
    (a : ∀ b, LocalGroup.Irr.{f,max f h} (L (B.C.dim b)))

def Matches : Prop := ∀ b, (S.block b).Matches (a b)

theorem matches_iff : S.Matches a ↔ a = headLabels B R L ι hc :=
  ⟨fun H => funext fun b => ((S.block b).matches_iff (a b)).mp (H b),
   fun H b => ((S.block b).matches_iff (a b)).mpr (congrFun H b)⟩

theorem coherent_iff : (show B.GeneralLinear from ⟨L,a⟩).CoherentRows c R ι ↔ S.Matches a :=
  (coherent_iff_labels B R L ι hc a).trans (S.matches_iff a).symm

theorem unique : ∃! a, S.Matches a :=
  ⟨_,(S.matches_iff _).mpr rfl,fun a => (S.matches_iff a).mp⟩

end HeadTests
end PacketTable.GeneralLinear
end Langlands.Endoscopy.Classification
