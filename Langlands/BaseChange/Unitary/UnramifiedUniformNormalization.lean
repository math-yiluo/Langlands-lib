import Langlands.BaseChange.Unitary.SimilitudeUnitaryIrreducibility

/-! # Self-intertwiners normalized along every radial deformation -/

noncomputable section

open Filter MeasureTheory Topology

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

/-- A normalized self-intertwiner for `w` that is the limit of Casselman's intertwining integral,
divided by its spherical scalar `R.c`, along every admissible deformation: for every
representative `n` of `w` in the level, every real functional `ν` positive on all coroots, every
vector `f` and every family `fs` of vectors of the deformed principal series with the same
values as `f` on the level, the integrals converge absolutely for `s > 0` and the normalized
integrals tend to the value of `A f` as `s → 0⁺`. -/
def IsUniformlyNormalizedSelfIntertwiner {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] {B : BorelData G} {T : TorusCoordinates B}
    (R : RootData T) (χ : B.UnramifiedCharacter) (w : B.W) (A : Endomorphism χ) : Prop :=
  IsNormalizedSelfIntertwiner R χ w A ∧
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
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (B.eval χ (A f) k))

end Langlands.BaseChange.Unitary.PrincipalSeries
