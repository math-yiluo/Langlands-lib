import Langlands.AbelianScheme.SemistableCurveGeometricFibreStatement
import Langlands.AbelianScheme.OrdinaryDoublePointBaseChange
import Langlands.AlgebraicGeometry.PotentialGeometricReduction
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.AlgebraicGeometry.SchemeLocalDimensionBaseChangeProof
import Langlands.AlgebraicGeometry.NoetherianValuativeCriterion
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange

/-! # Geometric fibres of a semistable curve: proof -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.SchemeFiberGeometry in
/-- The fibre conditions of a semistable curve over an algebraically closed field `K` are
preserved by base change to an extension field `k` of `K`. -/
theorem isSemistableCurveOverField_of_isPullback {K k : Type u} [Field K] [Field k]
    [Algebra K k] [IsAlgClosed K] {Y P : Scheme.{u}} {p : Y ⟶ Spec (.of K)}
    [LocallyOfFiniteType p] [QuasiCompact p] {a : P ⟶ Y} {b : P ⟶ Spec (.of k)}
    (h : IsPullback a b p (Spec.map (CommRingCat.ofHom (algebraMap K k))))
    (hY : IsSemistableCurveOverField p) : IsSemistableCurveOverField b := by
  obtain ⟨hred, hconn, hdim, hpts⟩ := hY
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgr :=
      Langlands.AlgebraicGeometry.PotentialGeometricReduction.geometricallyReduced_of_perfectField p
    exact hgr.geometrically_isReduced _ a b h
  · have hgc := Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_isAlgClosed p
    exact hgc.geometrically_connectedSpace _ a b h
  · have hg : Surjective (Spec.map (CommRingCat.ofHom (algebraMap K k))) :=
      ⟨fun _ ↦ ⟨IsLocalRing.closedPoint k, Subsingleton.elim _ _⟩⟩
    have ha : Surjective a := MorphismProperty.of_isPullback h.flip hg
    rw [topologicalKrullDim_eq_iSup_at, ← hdim, topologicalKrullDim_eq_iSup_at]
    calc ⨆ q : P, topologicalKrullDimAt q = ⨆ q : P, topologicalKrullDimAt (a q) :=
          iSup_congr fun q ↦ topologicalKrullDimAt_isPullback_fieldExtension K k h q
      _ = ⨆ y : Y, topologicalKrullDimAt y :=
          ha.surj.iSup_comp (fun y ↦ topologicalKrullDimAt y)
  · intro x
    rcases hpts (a x) with hs | hn
    · left
      have : LocallyOfFinitePresentation p :=
        Langlands.AlgebraicGeometry.NoetherianValuativeCriterion.locallyOfFinitePresentation_of_isNoetherianRing
          p
      have : LocallyOfFinitePresentation b := MorphismProperty.of_isPullback h this
      have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap K k))) := by
        rw [Flat.SpecMap_iff]
        exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free
      have hloc := Scheme.Hom.smoothLocus_eq_preimage_of_isPullback h (Or.inr hflat)
      have hax : a x ∈ p.smoothLocus := Scheme.Hom.mem_smoothLocus.mpr hs
      have hx : x ∈ b.smoothLocus := by
        rw [hloc]
        exact hax
      exact Scheme.Hom.mem_smoothLocus.mp hx
    · right
      exact isOrdinaryDoublePoint_of_isPullback h x hn

/-- The fibre of a semistable curve over every geometric point is a semistable curve over the
algebraically closed field of that point (Bosch, Lütkebohmert and Raynaud, *Néron models*,
§9.2, Definition 6). -/
theorem semistableCurveGeometricFibre : SemistableCurveGeometricFibreStatement.{u} := by
  intro S X x hx k _ _ t
  obtain ⟨hprop, -, hfib⟩ := hx
  set s := t (IsLocalRing.closedPoint k) with hs
  let ψ : S.residueField s ⟶ CommRingCat.of k :=
    S.descResidueField (Scheme.stalkClosedPointTo t)
  let : Algebra (S.residueField s) k := ψ.hom.toAlgebra
  let φ : AlgebraicClosure (S.residueField s) →ₐ[S.residueField s] k := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (S.residueField s)) k := φ.toRingHom.toAlgebra
  let g := Spec.map (CommRingCat.ofHom (algebraMap (AlgebraicClosure (S.residueField s)) k))
  have ht : g ≫ geometricPointAt S s = t := by
    have hψ : CommRingCat.ofHom (algebraMap (S.residueField s)
        (AlgebraicClosure (S.residueField s))) ≫
        CommRingCat.ofHom (algebraMap (AlgebraicClosure (S.residueField s)) k) = ψ :=
      CommRingCat.hom_ext (RingHom.ext fun c ↦ φ.commutes c)
    rw [geometricPointAt, Spec.algebraMap, ← Category.assoc, ← Spec.map_comp, hψ]
    exact Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k S t
  let a : pullback x t ⟶ pullback x (geometricPointAt S s) :=
    pullback.lift (pullback.fst x t) (pullback.snd x t ≫ g)
      (by rw [pullback.condition, Category.assoc, ht])
  have sq : IsPullback a (pullback.snd x t) (pullback.snd x (geometricPointAt S s)) g := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback _ _)
    rw [pullback.lift_fst, ht]
    exact IsPullback.of_hasPullback x t
  have : IsProper x := hprop
  exact isSemistableCurveOverField_of_isPullback sq (hfib s)

end Langlands.AbelianScheme
