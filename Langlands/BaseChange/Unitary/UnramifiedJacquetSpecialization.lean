import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Jacquet.LocalizationExactnessStatement

/-! # Specializing Jacquet relations on the unitary unramified torus -/

noncomputable section
set_option maxHeartbeats 800000

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}

/-- The parameter set of unitary unramified characters. -/
abbrev BorelData.UnitaryParameters (B : BorelData G) :=
  {χ : B.UnramifiedCharacter // χ.IsUnitary}

/-- Restrictions of Laurent polynomials to the unitary unramified torus. -/
def BorelData.laurentRows (B : BorelData G) : Submodule ℂ (B.UnitaryParameters → ℂ) :=
  Submodule.span ℂ (Set.range fun t : B.borel.M =>
    fun χ : B.UnitaryParameters => (χ.val.toMonoidHom t : ℂ))

/-- For a Laurent family of sections of common level, vanishing of the unipotent
coinvariant class at the characters with free Weyl orbit implies vanishing everywhere. -/
def UnramifiedJacquetSpecialization {T : TorusCoordinates B} (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] : Prop :=
  Finite B.W → Function.Injective R.action →
  Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U →
  ∀ (J : OpenSubgroup G) (f : ∀ χ : B.UnitaryParameters, B.principalSeries χ.val),
    (∀ χ : B.UnitaryParameters, f χ ∈ fixedVectors (B.principalSeries χ.val).representation J.toSubgroup) →
    (∀ g : G, (fun χ : B.UnitaryParameters => B.eval χ.val (f χ) g) ∈ B.laurentRows) →
    (∀ χ : B.UnitaryParameters, Function.Injective χ.val.weylCharacter →
      f χ ∈ Jacquet.Localization.relations (B.principalSeries χ.val).representation B.borel.U 1) →
    ∀ χ : B.UnitaryParameters, f χ ∈ Jacquet.Localization.relations (B.principalSeries χ.val).representation B.borel.U 1

end Langlands.BaseChange.Unitary.PrincipalSeries
