import Langlands.BaseChange.Unitary.SimilitudeIwahoriJacquetEquiv
import Langlands.BaseChange.Unitary.PrincipalSeriesJacquetDetectionProof
import Langlands.BaseChange.Unitary.PrincipalSeriesModel
import Langlands.BaseChange.Unitary.PrincipalSeriesChamberDescent
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology

/-! # Antidominant principal series models of spherical representations -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open PrincipalSeries

namespace PrincipalSeries.BorelData

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : BorelData G} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {χ : B.UnramifiedCharacter} {W : SmoothRep.{0,uG,uG} ℂ G}
  {T : TorusCoordinates B} {R : RootData T}

/-- An irreducible model on a space in the group universe at an antidominant parameter. -/
def HasAntidominantModel (R : RootData T) (ρ : Representation ℂ G V) : Prop :=
  ∃ (χ : B.UnramifiedCharacter) (W : SmoothRep.{0,uG,uG} ℂ G),
    R.IsAntidominant χ ∧ B.IsPrincipalSeriesModel χ ρ W


theorem IsPrincipalSeriesModel.hasAntidominantModel [T2Space G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (hm : B.IsPrincipalSeriesModel χ ρ W)
    (hv : Nontrivial (fixedVectors ρ B.level.subgroup))
    (hd : R.HasReflectionDescent) {τ : T.Lattice} (hp : R.IsRegularPositive τ)
    (hw : ElementaryTraceWeights R) (hcomm : ∀ a b : B.borel.M, a * b = b * a)
    (hdim : ∀ ψ, Module.finrank ℂ (fixedVectors (B.principalSeries ψ).representation
      B.level.subgroup) = 1) (hc : B.SphericalCFunctionStatement R) :
    HasAntidominantModel R ρ := by
  obtain ⟨_, S, hS, -⟩ := hw χ W hm.isSubquotient
  have hW : Nontrivial (fixedVectors W.representation B.level.subgroup) := by
    obtain ⟨e⟩ := hm.2.2
    exact (fixedVectorsEquiv e B.level.subgroup).injective.nontrivial
  obtain ⟨η, hη, hi⟩ := hd.hasAntidominantEmbedding hp hm.1 hW hm.2.1 hS hcomm hdim hc
  exact ⟨η, W, hη, hm.1, hi, hm.2.2⟩

end PrincipalSeries.BorelData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ C.G V)

/-- Iwahori invariants give a model in the principal series via the Jacquet quotient. -/
theorem exists_principalSeriesModel_of_iwahori (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (hv : fixedVectors ρ C.iwahori ≠ ⊥) :
    ∃ χ W, C.principalSeriesBorel.IsPrincipalSeriesModel χ ρ W := by
  obtain ⟨hf, hn⟩ := C.jacquetLevel_of_iwahori ρ hρ hv
  obtain ⟨χ, i, hi⟩ := C.principalSeriesBorel.jacquetDetection
    (fun a ha b hb => (C.torus_commute ⟨a, ha⟩ ⟨b, hb⟩).eq) V ρ hρ.1 hirr hf hn
  exact ⟨χ, BorelData.exists_principalSeriesModel hirr i hi⟩

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

/-- For a spherical representation the parameter can be chosen antidominant. -/
theorem hasAntidominantModel_of_spherical (h2 : IsUnit (2 : S))
    {T : TorusCoordinates C.principalSeriesBorel} {R : RootData T}
    (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (hw : PrincipalSeries.ElementaryTraceWeights R)
    (hc : C.principalSeriesBorel.SphericalCFunctionStatement R)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible)
    (hv : Nontrivial (fixedVectors ρ C.K.subgroup)) :
    BorelData.HasAntidominantModel R ρ := by
  have hi : fixedVectors ρ C.iwahori ≠ ⊥ := by
    apply ne_bot_of_le_ne_bot (Submodule.nontrivial_iff_ne_bot.mp hv)
    intro x hx k
    exact hx ⟨k.val, C.iwahori_le_K k.property⟩
  obtain ⟨χ, W, hm⟩ := C.exists_principalSeriesModel_of_iwahori ρ hρ hirr hi
  obtain ⟨τ, hτ⟩ := (C.fullMatrixChart h2).exists_regularPositive hR
  exact hm.hasAntidominantModel hv (C.hasReflectionDescent h2 hR) hτ hw
    (fun a b => Subtype.ext (C.torus_commute a b).eq)
    (C.principalSeriesBorel_isIwasawa h2).finrank_fixedVectors_principalSeries hc

end SimilitudeModel
end Langlands.BaseChange.Unitary
