import Langlands.Endoscopy.Weighted.MarkedGaugeRigidity
import Langlands.Ngo.Hitchin.GeometricPuncture
import Langlands.AlgebraicGeometry.IsolatedFibrePointOfDimension

/-! # The toric test over a regular open of a curve -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme
open Langlands.AlgebraicGeometry.IsolatedFibrePoint
open scoped CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

section Generic
variable (Y : Scheme.{u}) [IsIntegral Y]

/-- The geometric point obtained by closing the generic residue field. -/
def curveGeometricPoint : Spec (CommRingCat.of (AlgebraicClosure (Y.residueField (genericPoint Y)))) ⟶ Y :=
  Spec.algebraMap (Y.residueField (genericPoint Y)) _ ≫ Y.fromSpecResidueField (genericPoint Y)

theorem curveGeometricPoint_dominant : IsSchemeTheoreticallyDominant (curveGeometricPoint Y) := by
  have : IsDominant (curveGeometricPoint Y) := by
    constructor
    intro x
    refine closure_mono (s := {genericPoint Y}) ?_ (specializes_iff_mem_closure.mp
      (genericPoint_specializes x))
    refine Set.singleton_subset_iff.mpr ⟨Classical.choice inferInstance, ?_⟩
    rw [curveGeometricPoint, Scheme.Hom.comp_apply]
    exact Y.fromSpecResidueField_apply (genericPoint Y) _
  exact .of_isDominant _

variable (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]

/-- Scalars on the algebraic closure of the generic field can be taken over
any subfield of constants over which the base is algebraic. -/
theorem curveGeometricPoint_trdeg (t : Y ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 t] :
    ∃ _ : Algebra k (AlgebraicClosure (Y.residueField (genericPoint Y))),
      Algebra.trdeg k (AlgebraicClosure (Y.residueField (genericPoint Y))) ≤ 1 := by
  let D := Y.residueField (genericPoint Y)
  let : Algebra K D := (t.residueFieldAlgebraMap (genericPoint Y)).toAlgebra
  let : Algebra k D := ((algebraMap K D).comp (algebraMap k K)).toAlgebra
  have : IsScalarTower k K D := .of_algebraMap_eq' rfl
  have hd : Algebra.trdeg K D ≤ 1 := by
    have ht := residueFieldTrdeg_genericPoint_le t 1
    rw [Scheme.residueFieldTrdeg, Scheme.residueFieldHomOfOver_eq_residueFieldAlgebraMap,
      Nat.cast_one] at ht
    exact ht
  refine ⟨inferInstanceAs (Algebra k (AlgebraicClosure D)), ?_⟩
  change Algebra.trdeg k (AlgebraicClosure D) ≤ 1
  rw [← trdeg_add_eq k D, trdeg_eq_zero (R := D) (A := AlgebraicClosure D),
    add_zero, ← trdeg_add_eq k K, trdeg_eq_zero (R := k) (A := K), zero_add]
  exact hd

end Generic

variable {B : Scheme.{u}} {X S : Over B} {T C : Over X.left}
  {J : CommGroupScheme C.left} {a : Parameter X C S}
  {rs : C.left.Opens} {π : T ⟶ C} {P : Over X.left}
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  [Surjective (π.left ∣_ rs)] [Surjective P.hom] (H : RegularTorusChart rs π P J M)
  {R : Over (family X S).left} (hi : Set.range (R.hom ≫ a.left) ⊆ rs)
  (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  (t : (family X S).left ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 t]
  [IsOpenImmersion R.hom]

include H hi t in
/-- A splitting chart on the regular locus supplies the torus at the
geometric generic point of any integral open lying over that locus. -/
theorem hasToricCurvePoint_of_chart [IsIntegral R.left] :
    HasToricCurvePoint k (centralizer X J a).toGrp R := by
  have : SmoothOfRelativeDimension 1 (R.hom ≫ t) := by
    simpa only [zero_add] using (inferInstance : SmoothOfRelativeDimension (0 + 1) (R.hom ≫ t))
  obtain ⟨alg, hd⟩ := curveGeometricPoint_trdeg R.left k (R.hom ≫ t)
  refine ⟨_, inferInstance, inferInstance, alg, curveGeometricPoint R.left, hd,
    curveGeometricPoint_dominant R.left, inferInstance, ?_⟩
  let g := curveGeometricPoint R.left ≫ R.hom
  have hg : Set.range (g ≫ a.left) ⊆ rs := by
    rintro _ ⟨x, rfl⟩
    exact hi ⟨curveGeometricPoint R.left x, rfl⟩
  exact IsTorus.of_iso (Descent.pullbackComparison a.left g _ rfl J.toGrp) (H.isTorusAt _ hg)

variable {V : Over X.left} {G : GroupScheme X.left} [b : ModObj G.X V]
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {E : StabilizerEvaluation (G := G) b χ J.toGrp}
  {U : V.left.Opens} (he : E.IsRegularOn U) (hu : χ.left ⁻¹ᵁ rs ≤ U)
  [IsAffineHom J.X.hom] [Smooth J.X.hom] [IsAffineHom G.X.hom] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] [Finite k] [IsIntegral (family X S).left] [IsProper t]

include H hi k t he hu in
/-- Thinness over a proper smooth integral curve with a regular torus chart
and a mark in the regular open. -/
theorem fieldFrames_thin_of_chart {W : Over (family X S).left} [Nonempty W.left]
    (l : W ⟶ R) (z : W ⟶ fieldSpace a χ h) (x y : (fieldFrames (h := h) z).Elements) :
    Subsingleton (x ⟶ y) := by
  have : Nonempty R.left := Nonempty.map l.left inferInstance
  have : IsIntegral R.left := isIntegral_of_isOpenImmersion R.hom
  have : IsDominant R.hom := ⟨R.hom.isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsSchemeTheoreticallyDominant R.hom := .of_isDominant _
  have : CompactSpace (family X S).left := QuasiCompact.compactSpace_of_compactSpace t
  have : IsNoetherian (family X S).left := { __ := LocallyOfFiniteType.isLocallyNoetherian t }
  have : NoetherianSpace R.left := R.hom.isOpenEmbedding.isInducing.noetherianSpace
  exact fieldFrames_thin he hu hi t (hasToricCurvePoint_of_chart H hi k t) l z x y

end Langlands.Ngo.Hitchin.HiggsFiber
