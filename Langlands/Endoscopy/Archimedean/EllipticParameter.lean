import Langlands.Endoscopy.Archimedean.LiftTwist
import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationStatement
import Langlands.Representation.RealReductive.RefinedStandardInductionStatement

/-! # Elliptic inducing data and their split central characters -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

universe u v w d

variable {G : Type u} {X : Type v} [Group G] [TopologicalSpace G]

/-- The bounded commutant of a Hilbert representation. -/
def commutingOperators (π : HilbertRepresentation.{u,w} G) :
    Submodule ℂ (π.Space →L[ℂ] π.Space) where
  carrier := {T | ∀ g x, T (π.action g x) = π.action g (T x)}
  zero_mem' := by intro g x; simp
  add_mem' := by intro T S hT hS g x; simp [hT g x, hS g x]
  smul_mem' := by intro c T hT g x; simp [hT g x]

/-- The stabilizer of the isomorphism class of `σ` in `N_G(M)/M`, as a set
of cosets in `G/M`. -/
def weylStabilizer (M : Subgroup G) (σ : HilbertRepresentation.{u,w} M) : Set (G ⧸ M) :=
  {c | ∃ (g : G) (e : M ≃* M) (U : σ.Space ≃ₗᵢ[ℂ] σ.Space),
    (g : G ⧸ M) = c ∧
    (∀ a : M, (e a : G) * g = g * (a : G)) ∧
    ∀ (a : M) x, U (σ.action a x) = σ.action (e a) (U x)}

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ}

/-- The split central subgroup fixed by the twist. -/
def fixedSplit (R : RealReductiveGroup 𝔸 G) (B : TwistedSpace G X) : Subgroup G where
  carrier := {a | a ∈ R.splitComponent ∧ a ∈ Subgroup.center G ∧ ∀ γ, B.ad γ a = a}
  one_mem' := ⟨R.splitComponent.one_mem, (Subgroup.center G).one_mem, by simp⟩
  mul_mem' {a b} ha hb := ⟨R.splitComponent.mul_mem ha.1 hb.1,
    (Subgroup.center G).mul_mem ha.2.1 hb.2.1, fun γ => by rw [map_mul, ha.2.2, hb.2.2]⟩
  inv_mem' {a} ha := ⟨R.splitComponent.inv_mem ha.1,
    (Subgroup.center G).inv_mem ha.2.1, fun γ => by rw [map_inv, ha.2.2]⟩

/-- The group height gives real coordinates on the fixed split subgroup. -/
def Height.SplitCoordinates (H : Height B n) (R : RealReductiveGroup 𝔸 G) : Prop :=
  Set.BijOn H.group (fixedSplit R B) {x | PW.realPart x = x}

/-- The commutant dimension test for triviality of `W₀(σ)`, for induction
from a discrete series with split exponent `ν`. -/
def FullCommutant (P : ParabolicPair R) (σ : HilbertRepresentation.{u,w} P.leviSubgroup)
    (ν : P.ComplexDual) : Prop :=
  (weylStabilizer P.leviSubgroup σ).Finite ∧
  Nonempty (Module.Basis (weylStabilizer P.leviSubgroup σ) ℂ
    (commutingOperators (P.normalizedInduction (σ.restrictToZeroLevi P) ν)))

/-- Given a commutant basis indexed by a quotient of the finite stabilizer,
the dimension test says precisely that the quotient map is injective. -/
theorem FullCommutant.iff_injective {P : ParabolicPair R}
    {σ : HilbertRepresentation.{u,w} P.leviSubgroup} {ν : P.ComplexDual}
    {Q : Type*} (f : weylStabilizer P.leviSubgroup σ → Q)
    (hw : (weylStabilizer P.leviSubgroup σ).Finite) (hf : Function.Surjective f)
    (b : Module.Basis Q ℂ
      (commutingOperators (P.normalizedInduction (σ.restrictToZeroLevi P) ν))) :
    FullCommutant P σ ν ↔ Function.Injective f := by
  classical
  let := hw.fintype
  let := Fintype.ofSurjective f hf
  constructor
  · rintro ⟨_, ⟨c⟩⟩
    exact hf.injective_of_finite (Fintype.equivOfCardEq
      ((Module.finrank_eq_card_basis c).symm.trans (Module.finrank_eq_card_basis b)))
  · exact fun hi => ⟨hw, ⟨b.reindex (Equiv.ofBijective f ⟨hi, hf⟩).symm⟩⟩

namespace NormalizerLift

variable (p : NormalizerLift.{u,v,w} B ω)

/-- Read the representation on the full Levi of the parabolic pair. -/
abbrev onLevi (P : ParabolicPair R) (h : P.leviSubgroup = p.levi) :
    HilbertRepresentation.{u,w} P.leviSubgroup where
  Space := p.rep.Space
  action := p.rep.action.comp (Subgroup.inclusion h.le)
  continuous_action := by
    have hc : Continuous (Subgroup.inclusion h.le) := continuous_subtype_val.subtype_mk _
    exact p.rep.continuous_action.comp ((hc.comp continuous_fst).prodMk continuous_snd)

/-- The fixed points on the Levi split component are exactly the split
central elements fixed by the twist. -/
def Regular (P : ParabolicPair R) : Prop :=
  {a : G | (∃ Y, (P.splitPartExp Y : G) = a) ∧ B.ad p.point a = a} =
    (fixedSplit R B : Set G)

/-- A lifted essential elliptic triple with a semi-standard Levi.
The exponent in the normalized induction is read from the actual Levi action. -/
def IsElliptic (P₀ : ParabolicPair R) : Prop :=
  P₀.IsMinimal ∧ p.Essential ∧
  ∃ (P : ParabolicPair R) (h : P.leviSubgroup = p.levi) (ν : P.ComplexDual),
    P₀.leviSubgroup ≤ P.leviSubgroup ∧ p.Regular P ∧
    (p.onLevi P h).IsUnitary ∧ P.leviGroup.IsIrreducibleDiscreteSeries (p.onLevi P h) ∧
    (∀ Y, (ν Y).re = 0) ∧
    (∀ Y x, (p.onLevi P h).action (P.splitPartExp Y) x = Complex.exp (ν Y) • x) ∧
    FullCommutant P (p.onLevi P h) ν

/-- Trivial restriction of the inducing character to the fixed split subgroup. -/
def TrivialOnSplit (R : RealReductiveGroup 𝔸 G) : Prop :=
  fixedSplit R B ≤ p.levi ∧
  ∀ a : p.levi, (a : G) ∈ fixedSplit R B → ∀ x, p.rep.action a x = x

/-- The lifted parameters at zero split central character. -/
def IsEllipticZero (P₀ : ParabolicPair R) : Prop :=
  p.IsElliptic P₀ ∧ p.TrivialOnSplit R

end NormalizerLift

/-- Separation of the imaginary twist and the phase on elliptic parameters. -/
def EllipticTwistSeparationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} {B : TwistedSpace G X} {ω : G →* ℂ} {n : ℕ} (H : Height B n),
    H.SplitCoordinates R → ∀ p q : NormalizerLift.{u,v,w} B ω,
    p.IsEllipticZero P₀ → q.IsEllipticZero P₀ →
    ∀ (a b : Circle) (z t : PW.imaginary n),
      (((p.phase a).twist H z).Conjugate ((q.phase b).twist H t) ↔
        z = t ∧ (p.phase a).Conjugate (q.phase b)) ∧
      (((p.phase a).twist H z).Conjugate ((p.phase b).twist H t) ↔ z = t ∧ a = b)

end Langlands.Endoscopy.Archimedean
