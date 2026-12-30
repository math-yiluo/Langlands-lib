import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRealization
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergBracket
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergMixed
import Langlands.Representation.Archimedean.UnitaryCommutant

/-! # The inducing character on the special unitary torus -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.LinearLieGroup WeylLift ArchimedeanFactors
open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.RealBlockFourierFinite
open ComplexKernel (SU)
open scoped ComplexKernel NNReal

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}
  {ι : U₃ →ₜ* G} {χ : ComplexCharacterData} {η : RealCharacterData}

/-- Restriction of the inducing representation to the compact part of the
multiplicative coordinate on the special unitary diagonal. -/
def TorusAction (ι : U₃ →ₜ* G) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (χ : ComplexCharacterData) : Prop :=
  ∀ z : ℂˣ, ‖z.val‖ = 1 → ι (SU21.m ℝ ℂ z) ∈ R.maximalCompact ∧
    ∃ j : P.zeroLeviSubgroup, ι (SU21.m ℝ ℂ z) = j ∧
      ∀ v, σ.action j v = (χ.character z : ℂ) • v

namespace TorusAction

/-- At central compact elements the angular weight seen by one nonzero form
identifies the action on the entire irreducible unitary space. -/
theorem of_eigen (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    {ω : Module.Dual ℂ σ.Space} (hω : ω ≠ 0)
    (h : ∀ z : ℂˣ, ‖z.val‖ = 1 → ι (SU21.m ℝ ℂ z) ∈ R.maximalCompact ∧
      ∃ j : P.zeroLeviSubgroup, ι (SU21.m ℝ ℂ z) = j ∧ (∀ k, Commute j k) ∧
        ∀ v, ω (σ.action j v) = (z : ℂ) ^ χ.weight * ω v) : TorusAction ι σ χ := by
  intro z hz
  obtain ⟨hk,j,hj,hc,he⟩ := h z hz
  obtain ⟨c,hs⟩ := exists_eq_scalar_of_unitary_commute σ.action hu hi (σ.action j)
    (fun k => (hc k).map σ.action)
  obtain ⟨v,hv⟩ : ∃ v, ω v ≠ 0 := by
    by_contra! h0
    exact hω (LinearMap.ext h0)
  have e := he v
  rw [hs, smul_apply, ContinuousLinearMap.id_apply, map_smul, smul_eq_mul] at e
  refine ⟨hk,j,hj,fun u => ?_⟩
  rw [hs, smul_apply, ContinuousLinearMap.id_apply, mul_right_cancel₀ hv e, χ.character_eq,
    hz, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]

variable (h : TorusAction ι σ χ)

include h in
theorem phase (δ : ℝ) : ι (phaseMatrix δ) ∈ R.maximalCompact ∧
    ∃ j : P.zeroLeviSubgroup, ι (phaseMatrix δ) = j ∧
      ∀ v, σ.action j⁻¹ v = expMode χ.weight δ • v := by
  let z : ℂˣ := Units.mk0 (expMode (-1) δ) (Complex.exp_ne_zero _)
  have hz : ‖z.val‖ = 1 := by simp [z, expMode, Complex.norm_exp, Complex.mul_re]
  obtain ⟨hk,j,hj,ha⟩ := h z hz
  refine ⟨hk,j,hj,fun v => ?_⟩
  have he : (χ.character z : ℂ) * expMode χ.weight δ = 1 := by
    rw [χ.character_eq, hz, Complex.ofReal_one, div_one, Complex.one_cpow, mul_one]
    change expMode (-1) δ ^ χ.weight * expMode χ.weight δ = 1
    rw [expMode, expMode, ← Complex.exp_int_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hc : σ.action j⁻¹ (σ.action j (expMode χ.weight δ • v)) = expMode χ.weight δ • v := by
    change (σ.action j⁻¹ * σ.action j) _ = _
    rw [← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rwa [ha, smul_smul, he, one_smul] at hc

/-- Combine the compact action, exponential coordinates and the graded bracket
at the standardization of the given real spectrum. -/
def rootData (h : TorusAction ι σ χ) (n : ℕ+) (hχ : χ.exponent = 0) (A : WeilBracket χ η)
    {X Y : RealBlocks} (hx : X.blocks = [.induced χ]) (hy : Y.blocks = [.character η])
    {ψ : ℝˣ} {c : ℝ≥0} {hc : 0 < c}
    (hD : D = WallSpectrum.real ψ c hc [(n, X), (2 * n, Y)])
    (hw : w.rep = 1) (hk : ∀ k : SU, ι (compactBlock k) ∈ R.maximalCompact)
    (l : Frame w) (r : Frame w.inverseLift)
    (hl : ∀ x, ι (lowerMatrix x) = (l.rep B b x : G))
    (hr : ∀ x, ι (upperMatrix x) = (r.rep B a x : G))
    (hs : ∀ t : ℝ, ι (splitMatrix t) = P.splitPartExp (t • ((2 * (n.val : ℝ)) • H))) :
    HeisenbergRootData w B a b σ D.standard H :=
  Realization.rootData n η.parity A.even (by rw [hD]; exact A.spectrum_eq n hχ hx hy)
    ⟨hw, ι, hk, l, r, hl, hr, hs, h.phase⟩

end TorusAction

/-- The multipliable alternative in the mixed wall criterion. -/
theorem mixed (c : HeisenbergRootData w B a b σ D H) :
    MixedRootWithHeisenberg w B a b σ D H := Or.inr (Or.inr ⟨c⟩)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
