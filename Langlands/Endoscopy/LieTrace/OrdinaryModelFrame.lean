import Langlands.Endoscopy.LieTrace.OrdinaryModelChart
import Langlands.Endoscopy.LieTrace.OrdinaryCorootImages
import Langlands.Endoscopy.LieTrace.OrdinaryCorrectedSplitting
import Langlands.Endoscopy.Weighted.OrdinaryAlignedChart
import Langlands.Endoscopy.Weighted.WeylUnitCentralizerProof

/-! # Splitting frames at the bases of a full Levi family -/

noncomputable section
namespace Langlands.Endoscopy
namespace LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {x : Space G} {f : Gal(K/F) → Points K G}
  {p : GaloisPinningData F K G} {X : ToralPoint (pinningDatum p) K}
  (Q : OrdinaryToralChart p X x)

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "P" => p.toSplitPinning
local notation "S" => C.pinSC.toSplitPinning

namespace OrdinaryToralChart

/-- The transported roots of the ambient pinning belong to the finite root set. -/
theorem root_mem [IsAlgClosed K] (j : p.rootIndex) :
    Q.e.inv ≫ (P).rootDatum.root j ∈ rootFinset K Q.R.i := by
  let R := torusTransportRootDatum Q.e (P).rootDatum
  have h := (P).isRootDatum.torusTransport Q.e
    (((BC).obj G).innerIso (sectionOver K Q.g)) Q.conj.hom_eq.symm
  have hr : Set.range R.root = rootSet K Q.R.i := h.2.1
  have hf : (rootSet K Q.R.i).Finite := hr ▸ Set.finite_range R.root
  apply (mem_rootFinset hf).mpr
  rw [← hr]
  exact ⟨j, rfl⟩

omit [LocallyOfFiniteType G.X.hom] in
theorem root_pairing (i j : p.rootIndex) :
    latticePairing _ (Q.e.inv ≫ (P).rootDatum.root j) ((P).rootDatum.coroot i ≫ Q.e.hom) =
      (P).rootDatum.toLinearMap ((P).rootDatum.root j) ((P).rootDatum.coroot i) := by
  rw [(P).isRootDatum.1, latticePairing_apply, latticePairing_apply, Category.assoc,
    Q.e.hom_inv_id_assoc]

/-- Produce the splitting in a chart from a match of projected coroots, root
pairings, tangent values and corrected products. -/
theorem splitsOver [IsSepClosure F K] [IsAlgClosed K]
    (h : Points K C.sc.cover) (r : C.pinSC.rootIndex → p.rootIndex)
    (A : C.pinSC.rootIndex → Kˣ)
    (hc : CorootImages (choiceWithTorus C.sc Q.R.i Q.R.maximal) C.pinSC h
      (fun i => (P).rootDatum.coroot (r i) ≫ Q.e.hom))
    (hp : ∀ j i, (P).rootDatum.toLinearMap ((P).rootDatum.root (r j)) ((P).rootDatum.coroot (r i)) =
      (S).rootDatum.toLinearMap ((S).rootDatum.root j) ((S).rootDatum.coroot i))
    (hv : ∀ j, X ((P).rootDatum.root (r j)) = (A j : K))
    (hn : ∀ j, A (C.pinSC.rootDatum.reflectionPerm j j) = -A j)
    (w : Gal(K/F) → (S).rootDatum.weylGroup)
    (hw : ∀ σ j, A ((w σ).val.indexEquiv ((C.pinSC.galoisAction σ).indexEquiv j)) =
      Units.map σ.toMonoidHom (A j))
    (ht : ∀ n, IsCanonicalTitsSection S n → ∀ σ,
      coverPoints F K C.sc (h * Splitting.factor C.pinSC n A (w σ) * (σ • h)⁻¹) = f σ)
    (hz : ∀ σ, f σ ∈ Subgroup.center (Points K G)) : C.SplitsOver Q.R f := by
  have : Infinite K := _root_.infinite_of_isSepClosed K
  obtain ⟨e, he⟩ := hc.conjugator
  refine OrdinaryContext.SplittingFrame.splitsOver (C := C) ?_ hz
  refine ⟨h, e, he, A, fun j => ?_, hn, w, hw, ht⟩
  refine ⟨_, Q.root_mem (r j), hc.root he j _ ?_, (Q.coord _).trans (hv j)⟩
  exact fun i => (Q.root_pairing (r i) (r j)).trans (hp j i)

end OrdinaryToralChart
end LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel Weighted.GeometricLie
open GroupScheme.TorusPointsTensorGalois LieTrace Weighted.DiagramWeylChange
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace Weighted.FullLevi.CoordinateModel

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.Nonstandard
open SplittingFieldLift DiagramLieCoverTorus toralCoordinate
open scoped ValuativeRel

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    {Γ : Type} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {A : DiagramPinned F K} {ρ : Γ →* A.datum.datum.Aut}
    {hG : IsConnectedReductive A.group} {B : IntegralModel ↥𝒪[F] F A.group}
    {hB : IsReductive B.group} {φ : SeparableClosure F ≃ₐ[F] K}
    {R : CoordinateModel A hG B hB π ρ φ (RootPairing.Equiv.id A.datum.datum)}
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {w : V ≃ₗ[ℝ] RealCocharacters A.datum} {U : LocalLieFamily R.levi w}
    {b : RegularParameter π ρ Set.univ} {X : ToralPoint A.datum K}
    (D : U.OrdinaryChart b (pointTransport φ X))

local notation "Ω" => SeparableClosure F
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

variable {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    [LocallyOfFiniteType H.X.hom] {C : OrdinaryContext K A.group A.group H}
    (L : U.CoverAlignment φ C.sc C.pinSC)
    (J : U.CoverCorrection C.sc b (pointTransport φ X))

local notation "S" => C.pinSC.toSplitPinning
local notation "P" => R.levi.P.toSplitPinning
local notation "idx" => R.E.indexEquiv.symm

/-- Matching of the Cartan integers by the cover and model indices. -/
def MatchesPairing : Prop :=
  ∀ j i, (P).rootDatum.toLinearMap ((P).rootDatum.root (L.M.e j)) ((P).rootDatum.coroot (L.M.e i)) =
    (S).rootDatum.toLinearMap ((S).rootDatum.root j) ((S).rootDatum.coroot i)

private theorem pin_pairing (hp : MatchesPairing L) (j i : C.pinSC.rootIndex) :
    A.pin.toSplitPinning.rootDatum.toLinearMap (A.pin.rootDatum.root (idx (L.M.e j)))
      (A.pin.rootDatum.coroot (idx (L.M.e i))) =
    (S).rootDatum.toLinearMap ((S).rootDatum.root j) ((S).rootDatum.coroot i) := by
  refine Eq.trans ?_ (hp j i)
  have h := R.levi.L.pairing (L.M.e i) (A.datum.datum.root (R.levi.L.index (L.M.e j)))
  rw [R.levi.L.root] at h
  exact h.symm

private theorem pin_value (j : C.pinSC.rootIndex) :
    X (A.pin.rootDatum.root (idx (L.M.e j))) = (L.values J j : K) := by
  change _ = φ (J.z.x (Langlands.Ngo.toralLinear Ω ((P).rootDatum.root (L.M.e j))))
  rw [J.coords, ← R.levi.L.root, R.levi.L.coordinates_apply]
  exact (φ.apply_symm_apply _).symm

private theorem pin_coroot (c : (CBC).obj D.T ≅ (CBC).obj A.pin.torus)
    (hc : ConjugatesTori K D.j A.pin.inclusion (diagonalizer D) c) (i : C.pinSC.rootIndex) :
    letI := fieldAlgebra φ
    letI := fieldTower φ
    cocharacterLattice.towerExtension F K Ω D.T (A.pin.rootDatum.coroot (idx (L.M.e i)) ≫ c.inv) =
      L.chartCoroot D i := by
  let := fieldAlgebra φ
  let := fieldTower φ
  have he := cocharacters_eq (R := R) (U := U) (b := b) (X := X) D c hc
    (A.pin.rootDatum.coroot (idx (L.M.e i)))
  have he' := (LinearEquiv.symm_apply_eq _).mp he
  exact he'

private theorem pin_images [IsAlgClosure F K] (hr : ToralRegular X)
    (c : (CBC).obj D.T ≅ (CBC).obj A.pin.torus)
    (hc : ConjugatesTori K D.j A.pin.inclusion (diagonalizer D) c)
    (hg : D.g = coverPoints F Ω C.sc J.g) :
    let Q := toralChart D hr c hc
    CorootImages (choiceWithTorus C.sc Q.R.i Q.R.maximal) C.pinSC (L.frame J)
      (fun i => A.pin.rootDatum.coroot (idx (L.M.e i)) ≫ Q.e.hom) := by
  let := fieldAlgebra φ
  let := fieldTower φ
  intro Q i t
  have hm := LocalLieFamily.CoverAlignment.mapped_atUnit D.j φ (fun y => φ.apply_symm_apply y)
    _ (L.chartCoroot D i) (pin_coroot (R := R) (U := U) (b := b) (X := X) D L c hc i) t
  exact (L.projected J D hg i t).trans hm

/-- Every regular toral parameter admits a chart at the local family base with
splitting projection equal to the same central function of the alignment. -/
theorem exists_splitsOver [IsAlgClosure F K] (hp : MatchesPairing L) (hr : ToralRegular X)
    (hx : toralOrbit Set.univ (pointTransport φ X) = b.val) :
    ∃ Q : OrdinaryToralChart A.pin X (U.y b), C.SplitsOver Q.R L.error := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed F
  obtain ⟨J⟩ := U.coverCorrection C.sc hx
  obtain ⟨D, hg⟩ := J.chart (weylUnitCentralizer _ R.levi.P.toSplitPinning) hx
  obtain ⟨c, hc⟩ := diagonalizer_conjugates (R := R) (U := U) (b := b) (X := X) D hr
  let Q := toralChart (R := R) (U := U) (b := b) (X := X) D hr c hc
  obtain ⟨w, hw, ht⟩ := L.products J
  have hi := pin_images (R := R) (U := U) (b := b) (X := X) D L J hr c hc hg
  exact ⟨Q, Q.splitsOver (C := C) (L.frame J) (fun i => idx (L.M.e i)) (L.values J) hi
    (pin_pairing L hp) (pin_value L J) (L.neg J) w hw ht L.central⟩

end Weighted.FullLevi.CoordinateModel
end Langlands.Endoscopy
