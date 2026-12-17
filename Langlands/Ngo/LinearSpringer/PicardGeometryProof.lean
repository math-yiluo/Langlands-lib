import Langlands.Ngo.LinearSpringer.PicardGeometry
import Langlands.Ngo.LinearSpringer.BranchComponentsProof
import Langlands.Ngo.LinearSpringer.NormalizationColengthProof
import Langlands.Ngo.LinearSpringer.GLPicardKernelProof
import Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeProof
import Langlands.GroupScheme.Loop.ValuationLattice
import Langlands.GroupScheme.Loop.KernelDimension

/-! # Geometric exact sequence and dimension of the linear local Picard group -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.FiniteFreeAlgebraUnits
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Ngo.LinearSpringer
open Loop IndSchemePresentation

set_option maxHeartbeats 1200000 in
/-- Assemble the geometric component comparison, representability of the kernel
and the dimension calculation for the spectral order. -/
theorem picardGeometry_of_kernel
    (hT : SmoothAffineGrassmannianFiniteTypeStatement.{u})
    (hK : GLPicardKernelStatement.{u}) : PicardGeometryStatement.{u} := by
  intro k _ _ P hP hd hs n m b d
  let K := CommRingCat.of k
  let A := CommAlgCat.of k k
  let J := groupScheme b
  let H := groupScheme d
  let G := grassmannian (k := K) H
  let C := (E P)ˣ ⧸ normalizationUnits P
  obtain ⟨X, hX⟩ := hT k J (smooth b) inferInstance
  obtain ⟨Y, hY⟩ := hT k H (smooth d) inferInstance
  let L := picardLaw (k := K) J
  let M := picardLaw (k := K) H
  obtain ⟨⟨p, hp⟩, e, q, r, he, hq, hpmap, hv⟩ := branchComponents P hP hd hs b d
  have hφ := isIso_baseChange_unitsMap spectralOrder spectralNormalization P hP hd hs b d
  obtain ⟨Q, hcomm, haff, hft, ⟨D⟩, hdim⟩ := hK k P hP hd hs b d L p hp
  have hc : ConstantOnDomains G := Y.constantOnDomains_of_fields fun T _ _ _ =>
    ((branchGrassmannian P hP hd hs).2 d T (fromGround (CommAlgCat.of k T))).2
  have hlen := (normalizationColength P hP hd hs).2
  refine ⟨X, Y, L, p, Q, D, hX, hY, hp, hcomm, haff, hft,
    D.dim_eq M hp hφ fieldCosetComparison X Y hc, ?_, hlen, ?_⟩
  · rw [hdim, hlen]
  let := L.group A
  let : TopologicalSpace (Loop.Grassmannian (k := K) J A) := X.geometricTopology
  let : TopologicalSpace ((grassmannian (k := K) J).obj A) := X.geometricTopology
  obtain ⟨v, hv⟩ := (hv X Y hY).2
  let w₀ : Loop.Grassmannian (k := K) J A → C := fun x => v (ConnectedComponents.mk x)
  let u : (loop (k := K) J).obj A ≃* (E P)ˣ :=
    (algebraPointsEquiv b (LaurentSeries k)).trans (Units.mapEquiv e.toMulEquiv)
  let c := loopClassHom L A
  have hclass (g : (loop (k := K) J).obj A) :
      w₀ (c g) = QuotientGroup.mk (u g) := by
    change w₀ (Quotient.mk _ (ofLoop (k := K) J g)) = _
    rw [← hq]
    exact hv (u g)
  have hsur : Function.Surjective c := by
    intro x
    obtain ⟨z, rfl⟩ := (fieldCosetComparison (k := K) J k (.inl inferInstance)).surjective x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective z
    exact ⟨g, rfl⟩
  have hmul (x y : Loop.Grassmannian (k := K) J A) : w₀ (x * y) = w₀ x * w₀ y := by
    obtain ⟨g, rfl⟩ := hsur x
    obtain ⟨h, rfl⟩ := hsur y
    rw [← map_mul c, hclass (g * h), hclass g, hclass h, map_mul u]
    rfl
  let w := MonoidHom.mk' w₀ hmul
  have hcomp (x : Loop.Grassmannian (k := K) J A) : r (w x) = p.app A x := by
    obtain ⟨z, rfl⟩ := q.surjective x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
    exact (congrArg r (hv a)).trans (hpmap p hp a).symm
  have hone : r 1 = Quotient.mk _ (ofLoop (k := K) H (1 : (loop (k := K) H).obj A)) := by
    rw [← w.map_one, hcomp, ← (D.incl A).map_one]
    exact (D.range A _).mp ⟨1, rfl⟩
  have hconn (x y : Loop.Grassmannian (k := K) J A) : w x = w y ↔ y ∈ connectedComponent x := by
    exact eq_comm.trans ((v.injective.eq_iff).trans ConnectedComponents.coe_eq_coe')
  refine ⟨e, w, he, hclass, v.surjective.comp ConnectedComponents.surjective_coe, ?_, ?_, hconn⟩
  · ext x
    change w x = 1 ↔ x ∈ Set.range (D.incl A)
    rw [← r.injective.eq_iff, hcomp, hone, D.range]
  · ext x
    change w x = 1 ↔ x ∈ connectedComponent 1
    rw [← hconn, w.map_one, eq_comm]

/-- For the spectral order, the neutral component is the kernel of the map
to the normalization, and its dimension is the colength of the order. -/
theorem picardGeometry : PicardGeometryStatement.{u} :=
  picardGeometry_of_kernel smoothAffineGrassmannianFiniteType glPicardKernel

end Langlands.Ngo.LinearSpringer
