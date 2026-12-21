import Langlands.Endoscopy.TwistedTransferFactor.Absolute
import Langlands.Endoscopy.TwistedTransferFactor.RestrictedRoots

/-! # Reduction of χ-independence to parameter comparison on the endpoint tori -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor

open Principal SimultaneousTransfer TransferFactor

universe u v

variable (F : Type u) [Field F]

/-- A change of χ-data with auxiliary choices for evaluating the root characters. -/
structure ChiChange where
  roots : RestrictedRoots F
  χ : roots.X → roots.Kˣ → ℂˣ
  χ' : roots.X → roots.Kˣ → ℂˣ
  initial : IsChiDatum roots.ρ roots.R χ
  final : IsChiDatum roots.ρ roots.R χ'
  P : roots.Orbit → Prop
  t : roots.Orbit → roots.Kˣ
  selects : roots.Selects P
  lifts : roots.Lifts t

variable {F}

def ChiChange.multiplier (c : ChiChange F) : ℂˣ := c.roots.multiplier c.P c.t c.χ c.χ'

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The projection to one endpoint, its dual inclusion and the parameter
for the character quotient at each selected orbit. -/
structure Endpoint (p : PairingTerm F) (c : ChiChange F) where
  T : Type u
  dual : Type u
  [pointsGroup : CommGroup T]
  [dualGroup : CommGroup dual]
  [top : TopologicalSpace dual]
  [continuous : IsTopologicalGroup dual]
  action : GaloisSide F →* MulAut T
  dualAction : WeilSide F →* MulAut dual
  project : p.X.Map (TorusComplex.points action)
  includeDual : (TorusComplex.parameters dualAction).Map p.Y
  pairing : TorusComplex.Pairing (TorusComplex.points action) (TorusComplex.parameters dualAction)
  natural : TorusComplex.Natural project includeDual p.pairing pairing
  norm : c.roots.Orbit → T →* c.roots.Kˣ
  norm_value : ∀ O, norm O (project.f₁ p.geometric.2) = c.roots.z (c.roots.rep O)
  parameter : {O // c.P O} → WeilSide F → dual
  cycle : ∀ i, (TorusComplex.parameters dualAction).IsCycle (parameter i, 1)
  character : ∀ (i : {O // c.P O}) (d : T), (∀ σ, action σ d = d) → ∀ t,
    IsOrbitLift c.roots.ρ (c.roots.rep i) (norm i d) t →
    pairing.pair (1, d) (parameter i, 1) = c.χ' (c.roots.rep i) t / c.χ (c.roots.rep i) t

attribute [instance] Endpoint.pointsGroup Endpoint.dualGroup Endpoint.top Endpoint.continuous

variable {p : PairingTerm F} {c : ChiChange F}

open Classical in
/-- The orbit parameters with their KS exponents, on the dual endpoint torus. -/
def Endpoint.total (E : Endpoint p c) : (WeilSide F → E.dual) × PUnit.{1} :=
  ∏ i : {O // c.P O}, (E.parameter i, (1 : PUnit.{1})) ^
    normExponent (c.roots.b (c.roots.rep i)) (c.roots.s (c.roots.rep i))

/-- The image in the dual complex of the ordered pair. -/
def Endpoint.push (E : Endpoint p c) := E.includeDual.push E.total

/-- Comparison of the dual representatives up to a boundary. The relative sign
is encoded by putting the two endpoint contributions on opposite sides. -/
structure ParameterChange (p : PairingTerm F) (c d : ChiChange F) where
  left : Endpoint p c
  right : Endpoint p d
  dual : (WeilSide F → p.Sdual) × p.Udual
  dual_cycle : p.Y.IsCycle dual
  left_cycle : p.Y.IsCycle (p.dual * left.push)
  right_cycle : p.Y.IsCycle (dual * right.push)
  u : p.Sdual
  compare : dual * right.push = p.dual * left.push * p.Y.boundary u

variable {d : ChiChange F}

/-- Change just the dual representative. -/
def ParameterChange.result (A : ParameterChange p c d) : PairingTerm F :=
  { p with dual := A.dual, dual_cycle := A.dual_cycle }

variable [CharZero F] {X : Type v}

/-- Assemble the three inputs on the entire matching locus. -/
def initialTerms (s : X → SplittingTerm F) (C : X → ChiChange F) (B : X → X → PairingTerm F) :
    RelativeTerms F X where
  splitting := s
  data := ⟨fun x => RestrictedRoots.product (D := (C x).roots) (C x).initial, B⟩

def finalTerms (s : X → SplittingTerm F) (C : X → ChiChange F) (B : X → X → PairingTerm F)
    (A : ∀ x y, ParameterChange (B x y) (C x) (C y)) : RelativeTerms F X where
  splitting := s
  data := ⟨fun x => RestrictedRoots.product (D := (C x).roots) (C x).final,
    fun x y => (A x y).result⟩

/-- The exponents of II and III in the uncorrected product. `k` collects
the factors unchanged by a change of χ-data. -/
def uncorrected (R : RelativeTerms F X) (k : X → X → ℂˣ) (x y : X) : ℂˣ :=
  k x y * (R.II x / R.II y) * R.III x y

/-- On toral comparison data, the two corrected ratios and the spaces of
absolute solutions do not change. The uncorrected ratio acquires a square. -/
def ChiVariationStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : Type v}
    (s : X → SplittingTerm F) (C : X → ChiChange F) (B : X → X → PairingTerm F)
    (A : ∀ x y, ParameterChange (B x y) (C x) (C y)),
    let R := initialTerms s C B
    let S := finalTerms s C B A
    (∀ x, S.II x / R.II x = (C x).multiplier) ∧
    (∀ x y, S.III x y / R.III x y = (C x).multiplier / (C y).multiplier) ∧
    (∀ n, S.relative n = R.relative n ∧ (∀ iv, S.rawRelative n iv = R.rawRelative n iv) ∧
      ∀ Δ, IsAbsolute S n Δ ↔ IsAbsolute R n Δ) ∧
    (∀ k x y, uncorrected S k x y / uncorrected R k x y =
      ((C x).multiplier / (C y).multiplier) ^ 2) ∧
    (∀ k, uncorrected S k = uncorrected R k ↔
      ∀ x y, ((C x).multiplier / (C y).multiplier) ^ 2 = 1)

end Langlands.Endoscopy.TwistedTransferFactor
