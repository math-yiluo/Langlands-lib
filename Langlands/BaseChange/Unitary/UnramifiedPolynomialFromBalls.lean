import Langlands.BaseChange.Unitary.UnramifiedHyperspecialChamberProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleRetraction
import Langlands.BaseChange.Unitary.UnramifiedPolynomialReductionProof
import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBallsProof

/-! # Polynomial continuation from the integral simple root data -/

noncomputable section

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

section

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} {D : RationalRootModel M R}
  [IsTopologicalGroup G] [LocallyCompactSpace G]

theorem polynomial_of_balls
    (hb : UnramifiedSimpleRootBalls R M D) : UnramifiedPolynomialIntertwining R M D := by
  let := CompactSections.nonarch M
  have hc := unramifiedHyperspecialChamber R M D
  have hB := CompactSections.isIwasawa (unramifiedBorelIwasawaDecomposition M) hc
  obtain ⟨hd, hm⟩ := unramifiedSimpleRootGeometry R M D hB hb
  exact unramifiedPolynomialReduction R M D hc hb hm hd

end

theorem unramifiedPolynomialIntertwining
    {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) :
    UnramifiedPolynomialIntertwining R M D :=
  polynomial_of_balls (unramifiedSimpleRootBalls R M D)

end Langlands.BaseChange.Unitary.PrincipalSeries
