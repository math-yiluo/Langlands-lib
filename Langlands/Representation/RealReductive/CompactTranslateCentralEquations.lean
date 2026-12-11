import Langlands.Representation.RealReductive.ChamberRadialEvaluation
import Langlands.Representation.RealReductive.CoefficientCentralAnnihilator

/-! Central differential equations on the compact translate model. -/

open UniversalEnvelopingAlgebra
open scoped ContDiff Manifold

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {f : G → ℂ}

local instance compactCentralNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactCentralNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance compactCentralExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "W" => compactTranslateSpace R f
local notation "S" => R.smoothScalarFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "D" => R.smoothScalarRightEnveloping

variable (hf : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)

local notation "B" => compactTranslateSmoothInclusion (R := R) (f := f) hf

/-- The ideal annihilating the compact translates under the smooth right action. -/
def compactTranslateSmoothAnnihilator : Ideal R.envelopingCenter where
  carrier := {z | ∀ w : W, D (z : U) (B w) = 0}
  zero_mem' := by intro w; simp
  add_mem' := by
    intro x y hx hy w
    change D ((x : U) + (y : U)) (B w) = 0
    rw [map_add, LinearMap.add_apply, hx w, hy w, add_zero]
  smul_mem' := by
    intro x y hy w
    change D ((x : U) * (y : U)) (B w) = 0
    rw [map_mul, Module.End.mul_apply, hy w, map_zero]

@[simp] theorem mem_compactTranslateSmoothAnnihilator (z : R.envelopingCenter) :
    z ∈ compactTranslateSmoothAnnihilator hf ↔ ∀ w : W, D (z : U) (B w) = 0 :=
  Iff.rfl

theorem finiteDimensional_quotient_compactTranslateSmoothAnnihilator
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f) :
    FiniteDimensional ℂ (R.envelopingCenter ⧸ compactTranslateSmoothAnnihilator hf) := by
  obtain ⟨I, hI, htrans⟩ := exists_commonCentralAnnihilator hR hz
  have htransfer (a b : G) (z : R.envelopingCenter) (w : W)
      (hw : (w : G → ℂ) = biTranslate a b f) : D (z : U) (B w) = 0 ↔ z ∈ I := by
    obtain ⟨V, d, x, hx, hs, hd, hIx⟩ := htrans a b
    let hV : V ≤ S := fun q hq => hs ⟨q, hq⟩
    have hB : B w = Submodule.inclusion hV x := Subtype.ext (hw.trans hx.symm)
    rw [hB, ← R.smoothScalarRightEnveloping_inclusion hV d hd, ← hIx, mem_centralAnnihilator]
    constructor
    · intro he
      exact Subtype.ext (congrArg (fun q : S => (q : G → ℂ)) he)
    · intro he
      rw [he, map_zero]
  have he : compactTranslateSmoothAnnihilator hf = I := by
    ext z
    rw [mem_compactTranslateSmoothAnnihilator]
    constructor
    · intro hz
      let w : W := ⟨f, mem_compactTranslateSpace f⟩
      exact (htransfer 1 1 z w (by funext g; simp [w])).1 (hz w)
    · intro hz w
      have hW : W ≤ (LinearMap.ker (D (z : U))).map (S).subtype := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨k, rfl⟩
        let w' : W := ⟨_, Submodule.subset_span ⟨k, rfl⟩⟩
        exact ⟨B w', (htransfer (k.1 : G) (k.2 : G) z w' rfl).2 hz, rfl⟩
      obtain ⟨q, hq, hqw⟩ := hW w.property
      have hw : q = B w := Subtype.ext hqw
      exact hw ▸ hq
  rw [he]
  exact hI

namespace ParabolicPair

theorem chamberRadialEvaluation_eq_zero_of_mem_annihilator (P : ParabolicPair R)
    {z : R.envelopingCenter} (hz : z ∈ compactTranslateSmoothAnnihilator hf) :
    P.chamberRadialEvaluation hf (fun _ => (z : U)) = 0 := by
  funext H
  apply LinearMap.ext
  intro w
  simp [chamberRadialEvaluation_apply, (mem_compactTranslateSmoothAnnihilator hf z).mp hz w]

end ParabolicPair
end Langlands.RealReductive
