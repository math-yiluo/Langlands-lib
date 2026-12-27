import Langlands.Endoscopy.GenericIntertwining.ArchimedeanProductProof
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitApplication

/-! # Induction to the real ground field in the pinned product -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.Archimedean
open scoped NNReal

namespace ArchimedeanFactors

variable (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c)

/-- The modified gamma factor of a real induction, including the full phase
from the additive character. No division by a gamma value is needed. -/
theorem ComplexBlocks.pinned_induction (X : ComplexBlocks) (z : ℂ) :
    ((X.downstairs a c hc).inverseArthur z)⁻¹ =
      (X.correction a c hc : ℂ) * ((X.upstairs a c hc).inverseArthur z)⁻¹ := by
  rw [GradedFactor.inverseArthur, GradedFactor.inverseArthur, X.direct_eq,
    X.epsilon_eq a c hc archimedeanProduct, Units.val_mul, inv_div, inv_div,
    mul_assoc, mul_div_assoc]

/-- Real presentation of the summands of a split wall, inducing each complex
character to the real Weil group. -/
def WallBlock.overReal : WallBlock → WallBlock
  | .real _ _ _ X => .real a c hc X
  | .complex _ _ _ X => .real a c hc X.induced

def WallBlock.rootField : WallBlock → RootField
  | .real .. => .real
  | .complex .. => .complex

namespace WallSpectrum

def overReal (L : WallSpectrum) : WallSpectrum :=
  ⟨L.terms.map fun p => (p.1, p.2.overReal a c hc)⟩

/-- One extension constant per split root term. -/
def realWeyl (L : WallSpectrum) : ℂˣ :=
  (L.terms.map fun p => constants a c hc p.2.rootField).prod

/-- A split character with the ground character and measure, or their
trace-compatible complex counterparts. -/
inductive RealTrace : WallSpectrum → Prop where
  | real (d : RealCharacterData) (hd : d.exponent.re = 0) :
    RealTrace ⟨[(1, .real a c hc (RealBlocks.singleCharacter d hd))]⟩
  | complex (d : ComplexCharacterData) (hd : d.exponent.re = 0) :
    RealTrace ⟨[(1, .complex (realToComplex a) (c ^ 2) (pow_pos hc _)
      (ComplexBlocks.singleCharacter d hd))]⟩

variable {a c hc}

theorem RealTrace.pinned_eq {L : WallSpectrum} (h : RealTrace a c hc L) (z : ℂ) :
    (L.overReal a c hc).pinned z = (L.realWeyl a c hc : ℂ) * L.pinned z := by
  cases h with
  | real d hd =>
    simp [overReal, WallBlock.overReal, realWeyl, WallBlock.rootField, constants]
  | complex d hd =>
    let X := ComplexBlocks.singleCharacter d hd
    have he : X.correction a c hc = complexRealLambda a c hc := by
      change complexRealLambda a c hc ^ 1 = _
      rw [pow_one]
    simp only [overReal, List.map_cons, List.map_nil, WallBlock.overReal, pinned_single,
      realWeyl, WallBlock.rootField, constants, List.prod_cons, List.prod_nil, mul_one]
    rw [← he]
    exact X.pinned_induction a c hc z

end WallSpectrum
end ArchimedeanFactors

namespace SmoothModel.RootSpectrum

open Langlands.RealReductive WeylLift WeylLift.CompactLabel ArchimedeanFactors

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} (D : RootSpectrum S) (a : ℝˣ) (c : ℝ≥0) (hc : 0 < c) (j : CompactLabel S)

/-- Ground-field compatibility is required only at the crossed roots. -/
def RealTrace : Prop :=
  ∀ α ∈ (labeling S).crossings (baseLabel S) j, (D.blocks α).RealTrace a c hc

/-- Langlands constants of the crossed split root groups over the reals. -/
def realWeyl : ℂˣ :=
  ∏ α ∈ (labeling S).crossings (baseLabel S) j, (D.blocks α).realWeyl a c hc

/-- Multiplier of the unnormalized operator, evaluated over the real ground field. -/
def groundProduct (t : S.ComplexDual) : ℂ :=
  (D.realWeyl a c hc j : ℂ)⁻¹ * ∏ α ∈ (labeling S).crossings (baseLabel S) j,
    ((D.blocks α).overReal a c hc).pinned (t (D.axis α))

variable {D a c hc j}

theorem RealTrace.groundProduct_eq (h : D.RealTrace a c hc j) :
    D.groundProduct a c hc j = D.pinnedProduct 1 j := by
  funext t
  unfold groundProduct pinnedProduct
  rw [Finset.prod_congr rfl (fun α ha => (h α ha).pinned_eq (t (D.axis α))),
    Finset.prod_mul_distrib, realWeyl, Units.coe_prod, inv_mul_cancel_left₀]
  · simp [pinnedFactor]
  · exact Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

end SmoothModel.RootSpectrum
end Langlands.Endoscopy.GenericIntertwining
