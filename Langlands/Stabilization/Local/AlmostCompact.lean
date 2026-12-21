import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Almost compact tests on a nonarchimedean twisted group in a chart -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local
open HarmonicAnalysis HarishChandraSchwartz

universe u v

/-- The height after choosing an origin in the twisted space. -/
structure HeightChart (G : Type u) [Group G] [TopologicalSpace G]
    (A : Type v) [AddCommGroup A] where
  linear : Additive G →+ A
  origin : A
  loc : IsLocallyConstant fun g => linear (Additive.ofMul g)

namespace HeightChart

variable {G : Type u} [Group G] [TopologicalSpace G]
    {A : Type v} [AddCommGroup A] (D : HeightChart G A)

def height (g : G) : A := D.origin + D.linear (Additive.ofMul g)

def kernel : OpenSubgroup G := ⟨D.linear.ker.toSubgroup, D.loc {0}⟩

/-- Multiplication by a function of height. -/
def cut (b : A → ℂ) : Module.End ℂ (G → ℂ) where
  toFun f g := b (D.height g) * f g
  map_add' f h := by ext g; exact mul_add _ _ _
  map_smul' c f := by ext g; exact mul_left_comm _ _ _

def compactCut (b : A → ℂ) : Module.End ℂ (SchwartzBruhat G) :=
  Distribution.multiplyTest ⟨_, D.loc.comp fun x => b (D.origin + x)⟩

def point (y : A) (x : A) : ℂ := if x = y then 1 else 0

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G]

/-- Almost compact functions have one level for the entire function and
are compactly supported on every height slice. -/
def ac : Submodule ℂ (G → ℂ) where
  carrier := {f | (∃ K : CompactOpenSubgroup G, IsBiInvariant K.toSubgroup f) ∧
    ∀ y, D.cut (point y) f ∈ schwartzBruhatSubmodule G}
  zero_mem' := by
    obtain ⟨K, -, hc, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅ ⊤
    exact ⟨⟨⟨K, hc⟩, isBiInvariant_zero _⟩, fun y => by rw [map_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro f g ⟨⟨K, hf⟩, sf⟩ ⟨⟨L, hg⟩, sg⟩
    refine ⟨⟨K.inf L, (hf.mono (K.inf_le_left L)).add (hg.mono (K.inf_le_right L))⟩, ?_⟩
    intro y
    rw [map_add]
    exact Submodule.add_mem _ (sf y) (sg y)
  smul_mem' := by
    rintro c f ⟨⟨K, hf⟩, sf⟩
    refine ⟨⟨K, hf.smul c⟩, fun y => ?_⟩
    rw [map_smul]
    exact Submodule.smul_mem _ _ (sf y)

/-- A compact test as an almost compact test. -/
def includeTest : SchwartzBruhat G →ₗ[ℂ] D.ac where
  toFun f := ⟨f, by
    obtain ⟨K, -, hc, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
    have hb := hK f (by simp)
    refine ⟨⟨⟨K, hc⟩, fun k hk l hl g => ?_⟩, fun y => (D.compactCut (point y) f).property⟩
    exact (hb.2 ⟨l, hl⟩ _).trans (hb.1 ⟨k, hk⟩ _)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The compact component of a test at one height. -/
def slice (y : A) : D.ac →ₗ[ℂ] SchwartzBruhat G where
  toFun f := ⟨_, f.property.2 y⟩
  map_add' _ _ := Subtype.ext (map_add (D.cut (point y)) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (D.cut (point y)) _ _)

/-- The finite cutoff criterion, stability under arbitrary multipliers,
uniform level of all slices and reconstruction from a family at one level. -/
def AlmostCompactStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    {A : Type v} [AddCommGroup A] (D : HeightChart G A),
    (∀ f : G → ℂ, f ∈ D.ac ↔ (∃ K : CompactOpenSubgroup G, IsBiInvariant K.toSubgroup f) ∧
      ∀ b : A → ℂ, (Function.support b).Finite → D.cut b f ∈ schwartzBruhatSubmodule G) ∧
    (∀ f : D.ac, ∃ K : CompactOpenSubgroup G, ∀ b : A → ℂ,
      D.cut b f ∈ D.ac ∧ IsBiInvariant K.toSubgroup (D.cut b f)) ∧
    (∀ F : A → SchwartzBruhat G, (∃ K : CompactOpenSubgroup G,
      ∀ y, IsBiInvariant K.toSubgroup (F y)) →
      ∃! f : D.ac, ∀ y, D.slice y f = D.compactCut (point y) (F y))

end HeightChart
end Langlands.Stabilization.Local
