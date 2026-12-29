import Langlands.Endoscopy.GenericIntertwining.ArchimedeanIntrinsicShifts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitShape
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLevelScalar

/-! # The three scalar functions on their full parameter spaces -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal

variable {n : ℕ} {κ : Kind} {L M N : Levi κ n} {p q : Signed n}
  {P : Path (Weight n)} {x : L.splitCenter} {c : Weight n → L.splitCenter}
  {A T : Path (Lattice n)}

/-- Multiplier of one normalized integral, in original weight coordinates. -/
def spectralProduct (P : Path (Weight n)) (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock)
    (I : Finset (Lattice n)) (J : Finset (Weight n)) (s : Weight n →+ ℂ) : ℂ :=
  ((∏ α ∈ I, (lam α)⁻¹ : ℂˣ) : ℂ) * ∏ β ∈ J, RelativeGrading.signedPinned P B s β

variable {K : Type*} [RCLike K] [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}

/-- Scalar formulas with the second inversion set pulled back to the first centre. -/
structure SpectralProducts (P : Path (Weight n)) (T : Path (Lattice n))
    (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock) (s : S.ComplexDual → Weight n →+ ℂ)
    (I : a.IntegralData) (J : b.IntegralData) (H : w.IntegralData) : Prop where
  first : I.scalar = fun ν => spectralProduct P lam B T.first P.first (s ν)
  second : J.scalar = fun μ => spectralProduct P lam B T.second P.second
    (s (a.inverseLift.parameter μ))
  direct : H.scalar = fun ν => spectralProduct P lam B T.direct P.direct (s ν)

namespace RootModel

variable (h : RootModel L S) (hs : SplitShape L S)
  (hm : AtLevel M U) (hn : AtLevel N V) (hP : ClassicalWeight.Realizes L M N p q P x c)
  (hT : ClassicalFold.Realizes L M N p q A T)
  (hL : L.Standard) (hM : M.Standard) (hN : N.Standard)
  (hp : L.Relative M p) (hq : M.Relative N q)
  (ha : a.rep ∈ R.maximalCompact) (hb : b.rep ∈ R.maximalCompact)
  (hw : w.rep ∈ R.maximalCompact)
  (ha' : ActsOnCenter L p (R.toUnits a.rep).val)
  (hb' : ActsOnCenter M q (R.toUnits b.rep).val)
  (hw' : ActsOnCenter L (q.comp p) (R.toUnits w.rep).val)
  (e : ℝˣ) (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock)
  (Y : RootBases S) {r : ℝ≥0} (hr : r ≠ 0)

local notation "D" => h.levelGrading hm hn hP hL hM hN ha hb ha' hb' e
local notation "Ξ" => RelativeGrading.spectrum D B
local notation "C" => RelativeGrading.constants D L lam

theorem spectral_axis (ν : S.ComplexDual) (i : CompactLabel S)
    {β : Weight n} (hβ : β ∈ P.support) :
    (((D).degree β).val : ℂ) * i.lift.parameter ν ((Ξ).axisAt i ((D).weights.dir β)) =
      (h.spans hs).shift e ν β := by
  have he := h.levelGrading_axisAt hm hn hP hL hM hN ha hb ha' hb' e B
    ((h.spans hs).lift e ν) i hβ
  rw [(h.spans hs).twist_lift] at he
  exact he

include hT hp hq hw' in
theorem spectral_products :
    SpectralProducts P T lam B ((h.spans hs).shift e)
      ((Ξ).pinnedAt C Y hr a ha) ((Ξ).pinnedAfter C Y hr a ha b hb)
      ((Ξ).pinnedAt C Y hr w hw) := by
  have aux (ν : S.ComplexDual) := by
    have he := h.integral_scalars (hm := hm) (hn := hn) (hP := hP) (hT := hT)
      (hL := hL) (hM := hM) (hN := hN) (hp := hp) (hq := hq)
      (ha := ha) (hb := hb) (hw := hw) (ha' := ha') (hb' := hb') (hw' := hw')
      e lam B Y hr ((h.spans hs).lift e ν)
    rw [(h.spans hs).twist_lift] at he
    exact he
  refine ⟨funext fun ν => (aux ν).1, funext fun μ => ?_, funext fun ν => (aux ν).2.2⟩
  have he := (aux (a.inverseLift.parameter μ)).2.1
  rw [show a.parameter (a.inverseLift.parameter μ) = μ from
    a.parameterEquiv.apply_symm_apply μ] at he
  exact he

end RootModel
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
