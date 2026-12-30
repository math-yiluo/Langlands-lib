import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergRoot

/-! # A multipliable wall from a map of the special unitary rank-one group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.LinearLieGroup WeylLift ArchimedeanFactors
open Langlands.Archimedean.RealBlockFourierFinite
open ComplexKernel (SU)
open scoped ComplexKernel Real

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

/-- Realization of the special unitary matrix model in exponential frames, together with
its phase action on the inducing space. The split vector is parametrized by log scale. -/
structure Realization (w : WeylLift P Q) (B : RootBases S) (a : WeylLift S P) (b : WeylLift S Q)
    (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup) (J : P.splitPart) (m : ℤ) where
  rep : w.rep = 1
  hom : U₃ →ₜ* G
  compact : ∀ k : SU, hom (compactBlock k) ∈ R.maximalCompact
  lower : Frame w
  upper : Frame w.inverseLift
  lower_eq : ∀ x, hom (lowerMatrix x) = (lower.rep B b x : G)
  upper_eq : ∀ x, hom (upperMatrix x) = (upper.rep B a x : G)
  split : ∀ t : ℝ, hom (splitMatrix t) = P.splitPartExp (t • J)
  phase : ∀ δ : ℝ, hom (phaseMatrix δ) ∈ R.maximalCompact ∧
    ∃ j : P.zeroLeviSubgroup, hom (phaseMatrix δ) = j ∧
      ∀ v, σ.action j⁻¹ v = expMode m δ • v

namespace Realization

variable {J : P.splitPart} {m : ℤ} (c : Realization w B a b σ J m)

/-- Restriction along the negative block with codomain the ambient compact group. -/
def compactMap : SU →ₜ* R.maximalCompact where
  toFun k := ⟨c.hom (compactBlock k), c.compact k⟩
  map_one' := Subtype.ext (by change c.hom (compactBlock 1) = 1; rw [map_one, map_one])
  map_mul' k l := Subtype.ext (by
    change c.hom (compactBlock (k * l)) = c.hom (compactBlock k) * c.hom (compactBlock l)
    rw [map_mul, map_mul])
  continuous_toFun := (c.hom.continuous.comp compactBlock.continuous).subtype_mk _

theorem cover (t : ℝ) : c.hom (splitMatrix t) = P.coverA (MonoidHom.id G) (t • J) := by
  rw [c.split, P.coverA_id, P.coe_splitPartExp]

theorem cover_opposite (t : ℝ) : c.hom (splitMatrix (-t)) =
    Q.coverA (MonoidHom.id G) (t • -w.split.symm J) := by
  rw [c.cover, neg_smul, ← w.split.apply_symm_apply J, ← map_smul, ← map_neg, w.conjA,
    c.rep, inv_one, one_mul, mul_one, smul_neg, LinearEquiv.symm_apply_apply]

theorem source : c.lower.Factors B b c.compactMap J σ m := by
  intro x hx
  obtain ⟨y,hy⟩ := lower_factor hx
  obtain ⟨hk,j,hj,hact⟩ := c.phase (x.2 - π / 2)
  refine ⟨⟨_,hk⟩, c.upper.rep B a y, j, ?_, hj, hact⟩
  change _ = c.hom (compactBlock (chart x)) * c.hom (phaseMatrix (x.2 - π / 2)) * _ * _
  rw [c.rep, mul_one, ← c.lower_eq, ← map_inv, hy, map_mul, map_mul, map_mul,
    c.cover, c.upper_eq]

theorem target : c.upper.Factors B a c.compactMap (-w.split.symm J) (w.act σ) m := by
  intro x hx
  obtain ⟨y,hy⟩ := upper_factor hx
  obtain ⟨hk,j,hj,hact⟩ := c.phase (x.2 - π / 2)
  refine ⟨⟨_,hk⟩, c.lower.rep B b y, w.levi.symm j, ?_, hj.trans ?_, fun v => ?_⟩
  · change (_ : G)⁻¹ * w.rep⁻¹ =
      c.hom (compactBlock (chart x)) * c.hom (phaseMatrix (x.2 - π / 2)) * _ * _
    rw [c.rep, inv_one, mul_one, ← c.upper_eq, ← map_inv, hy, map_mul, map_mul, map_mul,
      c.cover_opposite, c.lower_eq]
  · simpa [c.rep] using w.conjM (w.levi.symm j)
  · change σ.action (w.levi (w.levi.symm j)⁻¹) v = _
    rw [map_inv, w.levi.apply_symm_apply, hact]

theorem dilates : c.upper.Dilates B a J := by
  intro x
  have he : c.hom (splitMatrix 1) = P.coverA (MonoidHom.id G) J := by rw [c.cover, one_smul]
  rw [← he, ← c.upper_eq, ← map_inv, ← map_mul, ← map_mul, splitMatrix_dilates, c.upper_eq]

/-- Convert the matrix realization at the graded split vector into the geometric data
for the two-grade line tests and measured normalization. -/
def rootData (n : ℕ+) (e : Fin 2) (he : Even (m + 1 - (e.val : ℤ)))
    (hD : D = spectrum n m e) (c : Realization w B a b σ ((2 * (n.val : ℝ)) • H) m) :
    HeisenbergRootData w B a b σ D H where
  rep := c.rep
  grade := n
  weight := m
  parity := e
  even := he
  spectrum := hD
  compact := c.compactMap
  lower := c.lower
  upper := c.upper
  source := c.source
  target := c.target
  dilates := c.dilates

end Realization
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
