import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The denominator of a rank-one factor after cancellation. -/
def RootData.factorDen (i : Fin R.count) (z : ℂ) : ℂ :=
  match R.kind i with
  | .reduced _ => 1 - z
  | .multipliable _ => 1 - z ^ 2

/-- The numerator of a rank-one factor after cancellation. -/
def RootData.factorNum (i : Fin R.count) (z : ℂ) : ℂ :=
  let qβ : ℂ := ((R.kind i).qRoot T.q : ℂ)
  match R.kind i with
  | .reduced _ => 1 - qβ⁻¹ * z
  | .multipliable _ =>
    let b : ℂ := ((Real.sqrt ((R.kind i).qHalf T.q : ℝ))⁻¹ : ℝ)
    (1 - qβ⁻¹ * b * z) * (1 + b * z)

def RootData.cDen (χ : B.UnramifiedCharacter) (w : B.W) : ℂ :=
  ∏ i ∈ R.inversions w, R.factorDen i (R.z χ i)

def RootData.cNum (χ : B.UnramifiedCharacter) (w : B.W) : ℂ :=
  ∏ i ∈ R.inversions w, R.factorNum i (R.z χ i)

abbrev WeylIntertwiner (χ ψ : B.UnramifiedCharacter) :=
  (B.principalSeries χ).representation.IntertwiningMap (B.principalSeries ψ).representation

/-- The standard integral multiplied by the product of the rank-one denominators,
with Laurent polynomial rows on each fixed level and the spherical numerator. -/
def IsPolynomialIntertwiningFamily (w : B.W)
    (D : ∀ χ ψ : B.UnramifiedCharacter, ψ.toMonoidHom = χ.weylCharacter w →
      WeylIntertwiner χ ψ) : Prop :=
  (∀ (J : OpenSubgroup G) (κ : B.level.subgroup),
    ∃ (m : ℕ) (a : Fin m → ℂ) (t : Fin m → B.borel.M) (x : Fin m → B.level.subgroup),
    ∀ χ ψ h (f : B.principalSeries χ),
      f ∈ fixedVectors (B.principalSeries χ).representation J.toSubgroup →
      B.eval ψ (D χ ψ h f) κ =
        ∑ i, a i * (χ.toMonoidHom (t i) : ℂ) * B.eval χ f (x i)) ∧
  (∀ χ ψ h (f : B.principalSeries χ), B.IsStandardSphericalVector χ f →
    ∀ κ : B.level.subgroup, B.eval ψ (D χ ψ h f) κ = R.cNum χ w) ∧
  ∀ (n : B.WeylRepresentative), n.classOf = w →
    let U := B.intertwiningRadical n
    letI : MeasurableSpace U := _root_.borel U
    letI : BorelSpace U := ⟨rfl⟩
    haveI : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
    let du := BorelData.compactOpenHaar
      (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
    ∀ χ ψ h (f : B.principalSeries χ), R.InConvergenceCone χ w → ∀ g : G,
      let F := fun x : U => B.eval χ f ((n.element : G)⁻¹ * x * g)
      Integrable F du ∧ B.eval ψ (D χ ψ h f) g = R.cDen χ w * ∫ x, F x ∂du

/-- Polynomial form of the standard intertwining integral for unramified principal series. -/
def UnramifiedPolynomialIntertwining (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∀ w : B.W, ∃ D, IsPolynomialIntertwiningFamily R w D

end Langlands.BaseChange.Unitary.PrincipalSeries
