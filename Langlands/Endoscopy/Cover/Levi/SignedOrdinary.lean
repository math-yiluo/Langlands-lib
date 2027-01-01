import Langlands.Endoscopy.Cover.Levi.SplittingReciprocity
import Langlands.Endoscopy.TorusLLC.Laws
import Langlands.HarmonicAnalysis.CharacterSeparation
import Langlands.Topology.LocallyProfiniteProof

/-! # The ordinary inputs to the signed-set correspondence over local fields -/

namespace Langlands.Endoscopy.Cover

open TorusLLC SplittingCorrespondence

universe u v

/-- The character separation input to stabilizer reciprocity for a totally disconnected field. -/
theorem unitCharactersSeparate {K : Type u} [NormedField K] [LocallyCompactSpace K]
    [TotallyDisconnectedSpace K] (x y : Kˣ) (h : ∀ χ : Kˣ →ₜ* ℂˣ, χ x = χ y) : x = y := by
  by_contra hxy
  have hn : x / y ≠ 1 := mt div_eq_one.mp hxy
  let : TotallyDisconnectedSpace Kˣ := Units.isEmbedding_val₀.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have ht := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig Kˣ).mp
    Langlands.Topology.isLocallyProfinite_of_mathlib).2
  obtain ⟨V, -, hV⟩ := ht {x / y}ᶜ (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hn))
  let H := V.toSubgroup
  let : DiscreteTopology (Kˣ ⧸ H) := QuotientGroup.discreteTopology V.isOpen
  let f : Kˣ →ₜ* Kˣ ⧸ H :=
    { QuotientGroup.mk' H with continuous_toFun := QuotientGroup.continuous_mk }
  have hf : f (x / y) ≠ 1 := fun he => hV ((QuotientGroup.eq_one_iff (N := H) _).mp he) rfl
  obtain ⟨χ, hc⟩ := HarmonicAnalysis.CharacterSeparation.exists_discrete_character _ hf
  apply hc
  change (χ.comp f) (x / y) = 1
  rw [map_div, div_eq_one]
  exact h (χ.comp f)

/-- The full finite-coordinate inputs, in any embedding of the splitting field.
The same field, Weil projection, reciprocity and ordinary law serve all the signed sets. -/
def SignedOrdinaryAt {F : Type} [NontriviallyNormedField F] [CharZero F]
    {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (ρ : W →ₜ* Gal(AlgebraicClosure F/F)) {r : Reciprocity ρ} (A : NormalizedFamily ρ r) : Prop :=
  ∀ (K : Type) [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K],
    Nonempty (K →ₐ[F] AlgebraicClosure F) ∧
    ∀ (j : K →ₐ[F] AlgebraicClosure F),
      letI := j.toAlgebra
      letI : IsScalarTower F K (AlgebraicClosure F) :=
        IsScalarTower.of_algebraMap_eq fun x => (j.commutes x).symm
      let q := projection K ρ
      let art := artin K ρ r
      let L := ofAbsolute K ρ A.correspondence
      IsEmbeddedReciprocity K ρ r ∧ IsStabilizerAbelianization q art ∧
      IsSplittingInduced q art L ∧ IsOrbitNormalized q art L ∧
      IsSignedOrdinaryFamily.{0,v,0} q art L

/-- Geometric Frobenius on the nonarchimedean side and the usual real and
complex reciprocity maps, with the corresponding normalized torus families. -/
def SignedOrdinaryStatement : Prop :=
  (∀ (F : Type) [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F], IsGeometricReciprocity F (geometricReciprocity F) ∧
      SignedOrdinaryAt.{v} (nonarchProjection F) (geometricFamily F)) ∧
  SignedOrdinaryAt.{v} MW.realWeilProjection realFamily ∧
  SignedOrdinaryAt.{v} complexProjection complexFamily

end Langlands.Endoscopy.Cover
