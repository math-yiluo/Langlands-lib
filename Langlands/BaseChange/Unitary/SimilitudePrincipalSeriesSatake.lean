import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.BaseChange.Unitary.SimilitudeLocalTopology
import Langlands.Representation.Hecke.IntegratedAction

/-! # The eigenvalue on the spherical line of a similitude principal series -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open HarmonicAnalysis

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

/-- The action of a spherical function on level-fixed vectors in a normalized unramified
principal series is scalar multiplication by its normalized Satake transform. -/
def PrincipalSeriesSatake {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [T2Space S] {n : ℕ} [NeZero n] (C : SimilitudeModel S n) : Prop :=
  IsUnit (2 : S) → ∀ (χ : C.principalSeriesBorel.UnramifiedCharacter) (f : SchwartzBruhat C.G),
    f ∈ Hecke.TestFunction.biInvariant C.K.subgroup C.K.subgroup →
    let V := C.principalSeriesBorel.principalSeries χ
    ∀ v ∈ fixedVectors V.representation C.K.subgroup,
      Hecke.integratedAction C.normalizedHaar V.representation V.2 f v =
        C.satakeTransform f χ.toMonoidHom • v

end Langlands.BaseChange.Unitary.SimilitudeModel
