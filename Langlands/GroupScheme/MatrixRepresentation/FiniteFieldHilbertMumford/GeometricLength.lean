import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.TorusMetric
import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ConjugacyLength
import Langlands.GroupScheme.Absolute.FixedTorusDynamicGalois
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear
import Mathlib.FieldTheory.AlgebraicClosure

/-! # A Galois-invariant length on geometric cocharacters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme

open Langlands.Analysis

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

local notation "K" => AlgebraicClosure k
local notation "S" => Spec (CommRingCat.of K)
local notation "b" => algebraBaseMap k K
local notation "GK" => Functor.obj (GroupScheme.baseChange b) G
local notation "TK" => Functor.obj (CommGroupScheme.baseChange b)

private def geometricInclusion {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) : (TK T).toGrp ⟶ GK :=
  (GroupScheme.baseChange b).map i

local notation "iK" => geometricInclusion

/-- A maximal torus defined over the ground field admits a rational coordinate
metric whose extension to all geometric cocharacters is invariant under
inner conjugation and coefficient automorphisms. -/
theorem exists_geometric_cocharacterLength (hG : IsConnectedReductive G) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
      (I : Type u) (fI : Fintype I) (coordinates : cocharacterLattice (TK T) ≃ₗ[ℤ] (I → ℤ))
      (J : Type u) (fJ : Fintype J) (A : J → I → ℚ)
      (length : ((Gm S).toGrp ⟶ GK) → ℝ),
      let _ : Fintype I := fI
      let _ : Fintype J := fJ
      IsMaximalSplitTorus (T := TK T) (iK i) ∧
      (∀ χ, ∃ ν : cocharacterLattice (TK T),
        HomConjugate χ (CommGroupScheme.groupHom ν ≫ iK i)) ∧
      (∀ χ ν, HomConjugate χ (CommGroupScheme.groupHom ν ≫ iK i) →
        length χ = ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖) ∧
      (∀ {χ ψ}, HomConjugate χ ψ → length χ = length ψ) ∧
      (∀ (σ : K ≃ₐ[k] K) χ, length
        (transportCocharacter b (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) G χ) =
        length χ) := by
  classical
  let _ : IsAffineHom G.X.hom := hG.isAffineHom
  let _ : Smooth G.X.hom := hG.smooth
  obtain ⟨T, i, hi⟩ := maximalTorusExistence k G
  obtain ⟨E, _, _, hEfin, hEgal, hE⟩ := torusFiniteGaloisSplitting k T.toGrp hi.1
  let _ : FiniteDimensional k E := hEfin
  let _ : IsGalois k E := hEgal
  let embedding : E →ₐ[k] K := IsAlgClosed.lift
  let _ : Algebra E K := embedding.toRingHom.toAlgebra
  let _ : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun x =>
    (embedding.commutes x).symm
  have hT : IsSplitTorus (TK T).toGrp :=
    IsSplitTorus.baseChange_fieldTower k E K T.toGrp hE
  have hiK : IsMaximalTorus (T := TK T) (iK i) :=
    (maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi
  have hiSplit := hiK.isMaximalSplitTorus hT
  let _ : Mono (iK i).hom.hom.left := hiK.2.1.mono
  have hGK : IsConnectedReductive GK := hG.baseChange_of_algebraicExtension
  let _ : IsAffineHom (GK).X.hom := hGK.isAffineHom
  let _ : Smooth (GK).X.hom := hGK.smooth
  let _ : ConnectedSpace (GK).X.left := hGK.connectedSpace
  obtain ⟨I, hI, ⟨coordinates⟩⟩ := IsSplitTorus.exists_cocharacterCoordinates hT
  let _ : Finite I := hI
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨J, fJ, A, hW, hGal⟩ :=
    exists_weyl_galois_invariant_cocharacterMetric (E := E) i hE hT hGK hiK coordinates
  let _ : Fintype J := fJ
  let ℓ (ν : cocharacterLattice (TK T)) :=
    ‖weightMetricVector A (realWeightCoordinates fun j => (coordinates ν j : ℚ))‖
  obtain ⟨length, hLength⟩ := exists_cocharacterLength_of_weylInvariant hGK hiSplit ℓ hW
  have hRep (χ : (Gm S).toGrp ⟶ GK) :
      ∃ ν : cocharacterLattice (TK T), HomConjugate χ (CommGroupScheme.groupHom ν ≫ iK i) := by
    obtain ⟨g, ν, hν⟩ :=
      exists_innerIso_comp_eq_cocharacter smoothMaximalSplitTorusConjugacy hiSplit χ
    exact ⟨ν, g, hν⟩
  refine ⟨T, i, I, inferInstance, coordinates, J, fJ, A, length, hiSplit, hRep, hLength, ?_, ?_⟩
  · intro χ ψ h
    obtain ⟨ν, hν⟩ := hRep ψ
    exact (hLength χ ν (h.trans hν)).trans (hLength ψ ν hν).symm
  · intro σ χ
    obtain ⟨ν, hν⟩ := hRep χ
    let a := galoisBaseMap k K σ
    let ha := galoisBaseMap_over k K σ
    let ν' := cocharacterLattice.galoisRepresentation k K T σ ν
    have hν' : HomConjugate (transportCocharacter b a ha G χ)
        (CommGroupScheme.groupHom ν' ≫ iK i) := by
      change HomConjugate (transportCocharacter b a ha G χ)
        (CommGroupScheme.groupHom (cocharacterLattice.transport b a ha T ν) ≫
          (GroupScheme.baseChange b).map i)
      rw [cocharacterLattice.groupHom_transport_comp b a ha T i ν]
      exact hν.transportCocharacter b a ha G
    exact (hLength _ _ hν').trans ((hGal σ ν).trans (hLength χ ν hν).symm)

end Langlands.GroupScheme
