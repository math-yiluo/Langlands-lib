import Langlands.Stabilization.Geometric.Descent.ParameterCoroots
import Langlands.Stabilization.Geometric.Descent.ParameterReflection
import Langlands.GroupScheme.Reductive.RootDatumTorusTransport
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Geometric root data of the two endoscopic torus matches -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.DualRealization

section Common

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G H : GroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {j : T.toGrp ⟶ H}
    {W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T)}

/-- Geometric data on a common torus, with specified coroot set and an
 ambient group containing the normalizer actions. -/
structure CommonDatum (i : T.toGrp ⟶ G) (C : Set (cocharacterLattice T))
    (W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T)) : Prop where
  reductive : IsConnectedReductive G
  maximal : IsMaximalTorus i
  coroot : haveI := reductive.isAffineHom; HasCorootSet i C
  action : NormalizerActsIn i W

theorem CommonDatum.iso [Finite W] {C : Set (cocharacterLattice T)} (hs : IsSplitTorus T.toGrp)
    (hi : CommonDatum i C W) (hj : CommonDatum j C W) : ∃ ψ : G ≅ H, i ≫ ψ.hom = j := by
  have := hi.reductive.isAffineHom
  have := hj.reductive.isAffineHom
  exact hi.action.iso hj.action hi.reductive hj.reductive hs hi.maximal hj.maximal hi.coroot hj.coroot

/-- A morphism compatible with the torus carries the normalizer action into the target action. -/
theorem NormalizerActsIn.of_comp (hj : NormalizerActsIn j W) (u : G ⟶ H) (hu : i ≫ u = j) :
    NormalizerActsIn i W := by
  intro x σ hx
  apply hj (x ≫ u.hom.hom) σ
  unfold IsNormalizingPoint at hx ⊢
  rw [← hu, Category.assoc, ← innerIso_hom_comp, ← Category.assoc, hx, Category.assoc]

theorem NormalizerActsIn.exists_finite (hG : IsConnectedReductive G) (hs : IsSplitTorus T.toGrp)
    (hi : IsClosedSubgroup i) :
    ∃ W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T), Finite W ∧ NormalizerActsIn i W := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsClosedImmersion i.hom.hom.left := hi
  exact ⟨weylImage i, splitTorusWeylImageFinite k G T hs i hi, NormalizerActsIn.weyl i⟩

end Common

variable {F : Type} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  {L R : MatrixLGroup Gal(AlgebraicClosure F/F)}
  {a : Choice F G} {M : DualModel F G L} {A : GaloisEllipticTriple F L}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "GC" => GroupScheme.baseChange (algebraBaseMap F K)

namespace TorusMatch

variable (m : TorusMatch M a A)

/-- Realize the dual root test as an actual coroot set on the common torus.
 Normalizer containment comes from comparison in the ambient dual model. -/
theorem geometry {W : Subgroup (characterLattice ((TC).obj a.torus) ≃ₗ[ℤ]
    characterLattice ((TC).obj a.torus))}
    (hw : NormalizerActsIn (T := (TC).obj a.torus) ((GC).map a.inclusion) W) :
    CommonDatum m.inclusion m.coroots W := by
  obtain ⟨hH, J, _, P, hP, _, he⟩ := (A.model.isDual m.torus).2.2.2.2.1
  have := hH.isAffineHom
  let e : ((TC).obj m.torus.torus).toGrp ≅ ((TC).obj a.torus).toGrp := {
    hom := CommGroupScheme.groupHom m.e.hom
    inv := CommGroupScheme.groupHom m.e.inv
    hom_inv_id := congrArg CommGroupScheme.groupHom m.e.hom_inv_id
    inv_hom_id := congrArg CommGroupScheme.groupHom m.e.inv_hom_id }
  refine ⟨hH, ?_, ⟨J, torusTransportRootDatum m.e P, ?_, ?_⟩, ?_⟩
  · have := A.quasiSplit.isConnectedReductive.smooth
    have := A.quasiSplit.isConnectedReductive.isAffineHom
    exact IsMaximalTorus.iso_comp (T := (TC).obj m.torus.torus) e.symm
      ((maximalTorusBaseChange F K A.H m.torus.torus m.torus.inclusion m.torus.isMaximal.1
        m.torus.isMaximal.2.1).mp m.torus.isMaximal)
  · apply IsRootDatumOf.torusTransport m.e (Iso.refl _) _ hP
    change _ ≫ 𝟙 _ = e.hom ≫ e.inv ≫ _
    rw [Category.comp_id, Iso.hom_inv_id_assoc]
  · ext ν
    change (∃ l, cocharacterLattice.congr m.e (P.coroot l) = ν) ↔
      (cocharacterLattice.congr m.e).symm ν ∈ {u | IsDualRoot m.torus A.galoisL
        (A.model.embed m.torus) u}
    rw [← he]
    exact exists_congr fun _ => (cocharacterLattice.congr m.e).eq_symm_apply.symm
  · intro x σ hx
    obtain ⟨u, hu, hu'⟩ := (m.induced_iff_matrix σ).mp ⟨x, hx⟩
    obtain ⟨y, hy⟩ := (M.compare a a σ).mpr ⟨u, A.D.le hu, hu'⟩
    exact hw y σ hy

variable {x : rationalPoints G} {E : EllipticPresentation x}
  {hi : (G.pointCentralizer x).IsRepresentedBy i} {hI : IsConnectedReductive I}
  [IsSeparated G.X.hom] {N : DualModel F I R} {B : GaloisEllipticTriple F R}
local notation "bI" => EllipticPresentation.centralizerChoice E hi hI

/-- A single finite subgroup acts on characters for the two endoscopic groups
 and the original torus inclusions. -/
theorem common (m : TorusMatch M E.choice A) (n : TorusMatch N (bI) B) :
    ∃ W : Subgroup (characterLattice ((TC).obj E.choice.torus) ≃ₗ[ℤ]
        characterLattice ((TC).obj E.choice.torus)),
      Finite W ∧ CommonDatum m.inclusion m.coroots W ∧ CommonDatum n.inclusion n.coroots W ∧
      NormalizerActsIn (T := (TC).obj E.choice.torus) ((GC).map E.choice.inclusion) W ∧
      NormalizerActsIn (T := (TC).obj E.choice.torus) ((GC).map (E.toCentralizer hi)) W := by
  obtain ⟨hG, _⟩ := (M.isDual E.choice).2.2.2.2.1
  have hc := IsClosedSubgroup.baseChange (algebraBaseMap F K) E.choice.isMaximal.2.1
  obtain ⟨W, hW, hw⟩ := NormalizerActsIn.exists_finite (T := (TC).obj E.choice.torus)
    (i := (GC).map E.choice.inclusion) hG (isSplitTorus_algebraicClosure _ E.choice.isMaximal.1) hc
  have hw' : NormalizerActsIn (T := (TC).obj E.choice.torus) ((GC).map (E.toCentralizer hi)) W := by
    apply hw.of_comp ((GC).map i)
    rw [← CategoryTheory.Functor.map_comp, E.toCentralizer_comp]
  exact ⟨W, hW, m.geometry hw, n.geometry hw', hw, hw'⟩

end TorusMatch

end Langlands.Stabilization.Geometric.Descent.Parameter
