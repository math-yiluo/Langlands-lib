import Langlands.Representation.CuspidalInduction.ApartmentDepth
import Langlands.Geometry.Building.KPMoyPrasadFiltration

/-! Comparison with the actual KP root subgroups, using the existing weak and
strict definitions. The rational centralizer translation and topology facts
are parameters here until the corresponding public proofs have been rebuilt. -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
namespace CuspidalInduction
open Langlands Langlands.GroupScheme Langlands.Geometry.Building
open Langlands.AlgebraicGeometry.PointTopology
open Filter Topology
universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

theorem kp_weak (Zf : P.CentralizerFiltration) (x : P.Apartment) (r : ℝ≥0) :
    Zf.moyPrasad x r =
      Zf.image r ⊔ ⨆ i : relativeRoots P.i, P.apartment.filtration x i.1 r := by
  rw [ParahoricBuildingData.CentralizerFiltration.moyPrasad,
    P.apartment.sharpFiltration_eq_iSup]

theorem kp_periods
    (hz : ∀ m : cocharacterLattice P.S, ∃ z : rationalPoints P.centralizer.Z,
      (P.translation z).toAdd = ((-1:ℝ) ⊗ₜ[ℤ] m))
    (m : cocharacterLattice P.S) :
    ∃ g : rationalPoints G, ∀ x : P.Apartment,
      g • P.apartmentMap x =
        P.apartmentMap ((rootAnnihilator P.i).mkQ ((-1:ℝ) ⊗ₜ[ℤ] m) +ᵥ x) := by
  obtain ⟨z,he⟩ := hz m
  refine ⟨rationalPoints.map P.centralizer.j z, fun x => ?_⟩
  rw [P.toValuationBuildingData.centralizer_smul_apartmentMap,he]
  rfl

theorem kp_depth {κ : Type*} [Field κ] [Finite (relativeRoots P.i)]
    {I : Type w} [Finite I] (b : Module.Basis I ℤ (cocharacterLattice P.S))
    (o : P.Apartment) (Zf : P.CentralizerFiltration)
    (K : P.ReducedBuilding → ℝ≥0 → Subgroup (rationalPoints G))
    (hk : ∀ x r, K (P.apartmentMap x) r = Zf.moyPrasadPlus x r)
    (equiv : ∀ (g : rationalPoints G) x r, K (g • x) r = (K x r).map (MulAut.conj g).toMonoidHom)
    (hz : ∀ m : cocharacterLattice P.S, ∃ z : rationalPoints P.centralizer.Z,
      (P.translation z).toAdd = ((-1:ℝ) ⊗ₜ[ℤ] m))
    (plateau : ∀ x r, ∃ t > r, ∀ s, r < s → s ≤ t → Zf.moyPrasad x s = K (P.apartmentMap x) r)
    {V : Type v} [AddCommGroup V] [Module κ V] [Nontrivial V]
    (π : Representation κ (rationalPoints G) V) :
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    (∀ x, (𝓝 (1 : rationalPoints G)).HasBasis (fun _ : ℝ≥0 => True)
      (fun s => (K x s : Set (rationalPoints G)))) →
    IsSmooth π → IsLeast (depths π K) (depth π K) := by
  let _ : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let _ : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  intro basis hπ
  refine apartment_depth hπ K P.apartmentMap b (rootAnnihilator P.i).mkQ o
    (rootAnnihilator P.i).mkQ_surjective P.toValuationBuildingData.exists_smul_apartmentMap
    (kp_periods (P := P) hz) equiv basis Zf.moyPrasad Zf.image
    (fun x (i : relativeRoots P.i) => P.apartment.filtration x i.1) (rootForm P.i)
    (kp_weak Zf) Zf.image_antitone (fun x i => P.apartment.filtration_antitone x i.1)
    (fun x d i r => P.apartment.filtration_vadd x d i r) plateau ?_
  intro x r s hrs
  rw [hk,ParahoricBuildingData.CentralizerFiltration.moyPrasadPlus]
  exact le_iSup₂ (f := fun t (_ : r < t) => Zf.moyPrasad x t) s hrs

end CuspidalInduction
