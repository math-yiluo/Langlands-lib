import Langlands.Endoscopy.GeometricTransfer.KCosetCoordinates
import Langlands.Stabilization.StandardModel.MatrixSchemeProof
import Langlands.Stabilization.StandardModel.MatrixSubtorusCentralizerProof
import Langlands.Stabilization.StandardModel.NeutralAlgebraic
import Langlands.Stabilization.StandardModel.SigmaApplication
import Langlands.GroupScheme.Torus.CentralizerConnected
import Langlands.GroupScheme.Torus.CentralizerSmooth
import Langlands.Endoscopy.MW.MatrixTripletProof

/-! # Connectedness of the fixed torus centralizer in the endoscopic dual -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open SimultaneousTransfer Langlands.Weil.Archimedean Parameter Data
open Langlands.Stabilization StandardModel Coefficient

/-- Connectedness requires only that the matrix group be connected and algebraic. -/
theorem matrix_centralizer_connected {n : ℕ} {G S : Subgroup (ComplexGL n)}
    (ha : Algebraic G) (hg : IsConnected (G : Set (ComplexGL n)))
    (hs : IsMatrixTorus S) (hle : S ≤ G) :
    _root_.IsConnected ((G ⊓ Subgroup.centralizer (S : Set (ComplexGL n)) :
      Subgroup (ComplexGL n)) : Set (ComplexGL n)) := by
  obtain ⟨T, i, hT, hi, _, hp⟩ := MatrixChart.lift ha hs.chart.some hle
  have : IsAffineHom (MatrixClosure.scheme G).X.hom :=
    (MatrixClosure.isClosedSubgroup_incl G).isAffineHom
  have : ConnectedSpace (MatrixClosure.scheme G).X.left := MatrixClosure.connectedSpace_scheme hg
  obtain ⟨Z, j, hj, hsm, hr⟩ := torusCentralizer_hasSmoothClosedRepresentative i
    (show IsSplitSubtorus i from ⟨hT, hi⟩) inferInstance
  have : IsAffine (MatrixClosure.scheme G).X.left :=
    isAffine_of_isAffineHom (MatrixClosure.scheme G).X.hom
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffine Z.X.left := isAffine_of_isAffineHom j.hom.hom.left
  have : ConnectedSpace Z.X.left := hT.isTorus.connectedSpace_centralizer i hr
  rw [← MatrixCentralizer.image (MatrixClosure.rep G) G S i (MatrixClosure.rep_range ha)
    (fun x => (MatrixChart.conjugation ha hle hT hi hp x).2) j hr.2]
  exact Elliptic.DualModelConstruction.isConnected_range_rationalMatrix _

variable {L : TwistedMatrixLGroup RealWeil} {α : RealWeil → ComplexGL L.n}
  (E : EndoscopicDatum L α)

private theorem matrix_centralizer_component : (E.dual : Set (ComplexGL L.n)) =
    connectedComponentIn ((L.dual ⊓ Subgroup.centralizer {E.s} : Subgroup (ComplexGL L.n)) : Set _) 1 := by
  change {g | MonoidHom.inl (ComplexGL L.n) RealWeil g ∈ E.group} = _
  rw [E.dual_eq]
  congr 1
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_inf,
    Subgroup.mem_centralizer_singleton_iff, eq_comm (a := g * E.s)]

theorem algebraic_endoscopic_dual (ha : Algebraic L.dual) : Algebraic E.dual := by
  let H := L.dual ⊓ Subgroup.centralizer ({E.s} : Set (ComplexGL L.n))
  have he : E.dual = neutral H := by
    apply SetLike.coe_injective
    rw [matrix_centralizer_component E, connectedComponentIn_eq_image H.one_mem]
    rfl
  rw [he]
  apply StandardModel.Algebraic.neutral
  intro x hx
  refine ⟨ha x (fun p hp => hx p fun z hz => hp z hz.1), ?_⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  exact (ParameterImage.algebraic_commutes H x E.s hx fun z hz =>
    (Subgroup.mem_centralizer_singleton_iff.mp hz.2).symm).symm

namespace Presentation.Difference.MatrixTorus
local notation "Γ" => GaloisSide ℝ
variable {A B M : Type} [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [CommGroup M] {D : Coordinates conjugation A B} {P : Presentation D M}
  {X : P.Difference} (T : X.MatrixTorus L)

/-- Algebraicity of the ambient dual and the torus of fixed cocharacters. -/
structure AlgebraicRealization : Prop where
  ambient : Algebraic L.dual
  fixed : IsMatrixTorus T.fixed.range

theorem algebraic_of_chart
    {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {d : GaloisPinningData ℝ (AlgebraicClosure ℝ) G}
    {θ : G ≅ G} (C : MW.MatrixChart d MW.realWeilProjection θ) (U : X.MatrixTorus C.L)
    (hu : IsMatrixTorus U.fixed.range) : U.AlgebraicRealization := by
  refine ⟨?_, hu⟩
  rw [C.dual_eq]
  exact MatrixClosure.algebraic_range C.R C.closed

variable {T}
theorem AlgebraicRealization.centralizer (h : T.AlgebraicRealization)
    (hm : ∀ x, T.fixed x ∈ E.dual) :
    IsConnected {g | g ∈ E.dual ∧ ∀ x, g * T.fixed x = T.fixed x * g} := by
  have hc : IsConnected (E.dual : Set (ComplexGL L.n)) := by
    refine ⟨⟨1, E.dual.one_mem⟩, ?_⟩
    rw [matrix_centralizer_component E]
    exact isPreconnected_connectedComponentIn
  have ht : T.fixed.range ≤ E.dual := by rintro _ ⟨x, rfl⟩; exact hm x
  convert matrix_centralizer_connected (algebraic_endoscopic_dual E h.ambient) hc h.fixed ht using 1
  ext g
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_inf, Subgroup.mem_centralizer_iff]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro h _ ⟨x, rfl⟩; exact (h x).symm
  · exact fun h x => (h _ ⟨x, rfl⟩).symm

end Presentation.Difference.MatrixTorus
end Langlands.Endoscopy.GeometricTransfer.RealPhase
