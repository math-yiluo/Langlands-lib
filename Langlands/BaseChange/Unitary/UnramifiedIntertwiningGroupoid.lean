import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining

noncomputable section

open MeasureTheory Filter Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
variable [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- The normalized intertwining integral along all positive deformations between
Weyl-related principal series. -/
def HasUniformIntertwiningLimit (w : B.W) (χ ψ : B.UnramifiedCharacter)
    (A : WeylIntertwiner χ ψ) : Prop :=
  ∀ (n : B.WeylRepresentative) (ν : T.Lattice →+ ℝ), n.classOf = w →
    (∀ i, 0 < ν (R.coroot i)) →
    let U := B.intertwiningRadical n
    letI : MeasurableSpace U := _root_.borel U
    letI : BorelSpace U := ⟨rfl⟩
    haveI : LocallyCompactSpace U := (B.isClosed_intertwiningRadical n).locallyCompactSpace
    let du := BorelData.compactOpenHaar
      (BorelData.restrictLevel B.level U (B.isClosed_intertwiningRadical n))
    let χs := T.radialTwist χ ν
    ∀ (f : B.principalSeries χ) (fs : ∀ s : ℝ, B.principalSeries (χs s)),
      (∀ (s : ℝ) (k : B.level.subgroup), B.eval (χs s) (fs s) k = B.eval χ f k) →
      (∀ s : ℝ, 0 < s → ∀ k : B.level.subgroup,
          Integrable (fun x : U => B.eval (χs s) (fs s) ((n.element : G)⁻¹ * x * k)) du) ∧
      ∀ k : B.level.subgroup, Tendsto (fun s : ℝ =>
          (R.c (χs s) w)⁻¹ *
            ∫ x : U, B.eval (χs s) (fs s) ((n.element : G)⁻¹ * x * k) ∂du)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.eval ψ (A f) k))

/-- Normalized operators on the action groupoid of the Weyl group on unitary unramified
characters. Only the values at unitary source characters are constrained. -/
def UnramifiedIntertwiningGroupoid (M : RationalBorelModel k B)
    (_ : RationalRootModel M R) : Prop :=
  ∃ A : ∀ (w : B.W) (χ ψ : B.UnramifiedCharacter), ψ.toMonoidHom = χ.weylCharacter w →
      WeylIntertwiner χ ψ,
    (∀ w χ ψ h, χ.IsUnitary → HasUniformIntertwiningLimit R w χ ψ (A w χ ψ h)) ∧
    (∀ w χ ψ h, χ.IsUnitary → ∀ f, B.IsStandardSphericalVector χ f →
      B.IsStandardSphericalVector ψ (A w χ ψ h f)) ∧
    (∀ χ h, χ.IsUnitary → A 1 χ χ h = Representation.IntertwiningMap.id _) ∧
    ∀ w v χ ψ ξ hw hv hwv, χ.IsUnitary →
      A (w * v) χ ξ hwv = (A w ψ ξ hw).comp (A v χ ψ hv)

end Langlands.BaseChange.Unitary.PrincipalSeries
