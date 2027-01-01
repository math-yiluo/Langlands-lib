import Langlands.Endoscopy.Weighted.DiagramFlats
import Langlands.Endoscopy.Weighted.DiagramComparison
import Langlands.Endoscopy.Weighted.DiagramCoverRows
import Langlands.Endoscopy.Weighted.InvariantFrameExistence
import Langlands.Endoscopy.Weighted.InvariantLeviDirectionsProof
import Langlands.Endoscopy.Weighted.RelativeRootReflections
import Langlands.GroupScheme.Reductive.StarActionContinuityProof

/-! # Comparison from the root rows of a pinned cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Module Classical
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalDuality GMFamily InvariantCut InvariantCut.Characters

universe v w e s d m x y f g a₁
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {F K : Type} [Field F] [Field K] [Algebra F K]

namespace DiagramPinned
variable (p : DiagramPinned F K)

/-- The action of the image of the star representation on the full datum. -/
def starImage : (pinningStar p.pin).range →* p.datum.datum.Aut :=
  (basedAutomorphisms p.datum.datum p.datum.base).subtype.comp (pinningStar p.pin).range.subtype

variable [IsGalois F K]

theorem finiteStarImage : Finite (pinningStar p.pin).range := by
  obtain ⟨L, hL, h⟩ := starActionContinuity F K p.group p.pin
  have hle : L.fixingSubgroup ≤ (pinningStar p.pin).ker := by
    intro τ hτ
    exact (h τ fun z hz => (IntermediateField.mem_fixingSubgroup_iff L τ).mp hτ z hz).2
  have : L.fixingSubgroup.FiniteIndex := by
    constructor
    rw [← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have : (pinningStar p.pin).ker.FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange (pinningStar p.pin)).toEquiv

attribute [local instance] finiteStarImage

theorem starRoots : IsRootSet (relativeRoots (frameEquiv p.starImage) p.starImage Set.univ) := by
  have hb (u) : (p.starImage u).indexEquiv '' p.datum.simple = p.datum.simple := by
    ext i
    obtain ⟨j, rfl⟩ := (p.starImage u).indexEquiv.surjective i
    rw [(p.starImage u).indexEquiv.injective.mem_set_image]
    exact u.val.property j
  obtain ⟨z, hz, hreg⟩ := (invariantLeviDirections p.starImage Set.univ hb).1
  have hd : LeviDirections p.starImage Set.univ :=
    ⟨InvariantCut.univ _, z, hz, fun i _ => hreg i⟩
  exact isRootSet_univ hd (invariantFrame_frameEquiv _)

end DiagramPinned

variable {D : BasedDatum.{0,0,0}} {p a h b q r : DiagramPinned F K}
  {Γ : Type a₁} [Group Γ] {σ : Γ →* D.datum.Aut} {M : Set D.I}

namespace DiagramCoverTori

/-- Lifts of the target star operators through the first quotient, up to the
Weyl group of the source Levi. -/
def StarLifts (X : DiagramCoverTori D p a h b q r) (σ : Γ →* D.datum.Aut) (M : Set D.I) : Prop :=
  ∀ τ : K ≃ₐ[F] K, ∃ u : Γ, ∃ w : D.datum.Aut, w.weightEquiv ∈ leviWeyl D M ∧
    ∀ y, X.π ((w * σ u).coweightEquiv.symm y) = (pinningStar p.pin τ).val.coweightEquiv.symm (X.π y)

variable {X : DiagramCoverTori D p a h b q r}

theorem StarLifts.compatible (l : X.StarLifts σ M) :
    Diagram.CompatibleAction X.maps σ p.starImage M := by
  rintro ⟨_, τ, rfl⟩
  obtain ⟨u, w, hw, he⟩ := l τ
  refine ⟨u, w.weightEquiv, hw, fun z => ?_⟩
  let j := (pinningStar p.pin τ).val
  have hc (y : D.Y) : X.π ((w * σ u).coweightEquiv y) = j.coweightEquiv (X.π y) := by
    apply j.coweightEquiv.symm.injective
    rw [← show X.π ((w * σ u).coweightEquiv.symm ((w * σ u).coweightEquiv y)) =
      j.coweightEquiv.symm (X.π ((w * σ u).coweightEquiv y)) from he _,
      LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  apply D.datum.toPerfPair.injective
  ext y
  change D.datum.toLinearMap (X.maps.pull (j.weightEquiv z)) y =
    D.datum.toLinearMap ((w * σ u).weightEquiv (X.maps.pull z)) y
  rw [RootPairing.Equiv.toLinearMap_weightEquiv, DiagramTorusMaps.pull,
    DiagramTorusMaps.weightPull_pair, DiagramTorusMaps.weightPull_pair]
  change p.datum.datum.toLinearMap (j.weightEquiv z) (X.π y) =
    p.datum.datum.toLinearMap z (X.π ((w * σ u).coweightEquiv y))
  rw [hc, RootPairing.Equiv.toLinearMap_weightEquiv]

namespace Rows
variable (R : X.Rows)

theorem targetRoots_eq : Diagram.targetRoots R.evaluations.ambient M = R.ambient ⁻¹' M := by
  ext i
  change R.ambient (X.first.index (X.first.index.symm i)) ∈ M ↔ R.ambient i ∈ M
  rw [Equiv.apply_symm_apply]

end Rows
end DiagramCoverTori

open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField Langlands.LocalField
open Langlands.GroupScheme.RelativeRoot
namespace Unramified.PinnedCenters
open LogGerm OrbitalGerm OrbitalTranslation

variable [IsGalois F K] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J]
  {P : InducedRegular.{0,v,w,0,e,0} F} {H : InducedClasses.{0,v,w,0,e,0,s,0} P}
variable [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']
attribute [local instance] affine affine' haar haar' DiagramPinned.finiteStarImage
variable [TopologicalSpace H.K] [IsAlgClosed H.K] (V : PinnedCenters.{0,v,w,e,s,d} H I J)
  {S : Finset (I → ℤ)}
  (T : ProjectedChart.{0,v,e,s,m,x,y,f,g,a₁,0,0}
    P.R H.ordinary P.dim S V.A.chart P.L.P V.Z V.labels.action)
attribute [local instance] ProjectedChart.group ProjectedChart.normed ProjectedChart.inner
  ProjectedChart.finite

/-- Recover the comparison data from a cover, its root rows and lifts of the
target star action. The target cut and its Euclidean frame are determined. -/
def DiagramData.ofCover (X : DiagramCoverTori T.D p a h b q r) (R : X.Rows)
    (l : X.StarLifts T.σ T.M) (twist : T.Γ) (hg : T.σ twist = X.θ)
    (rank : Fintype.card I = Fintype.card J)
    (c : Basis J ℤ (lattice (frameEquiv p.starImage) p.starImage
      (Diagram.targetRoots R.evaluations.ambient T.M)))
    (u : T.D.X ≃+ characterLattice V.W.p.torus)
    (u' : p.datum.X ≃+ characterLattice V.U.pin.torus)
    (absolute : roots (V.W.p.inclusion ≫ V.W.i) = Set.range (fun i => u (T.D.datum.root i)))
    (source : V.W.k = centerMap T.E T.b V.C V.W.p.isSplitTorus u)
    (target : V.j = centerMap (frameEquiv p.starImage) c V.C' V.U.pin.isSplitTorus u')
    (pull : ∀ x, V.W.lattice (u' x) = u (X.maps.pull x)) :
    DiagramData.{0,v,w,e,s,d,m,x,y,f,g,a₁,0,0} V T where
  D' := p.datum
  E := r.datum
  A := a.datum
  B := b.datum
  maps := X.maps
  H' := h.datum
  G' := q.datum
  table := R.table
  ambient := R.evaluations.ambient
  period := fun _ => rfl
  Γ' := (pinningStar p.pin).range
  σ' := p.starImage
  V' := FrameSpace p.starImage
  e' := frameEquiv p.starImage
  M' := Diagram.targetRoots R.evaluations.ambient T.M
  h' := Diagram.targetCut R.evaluations.ambient hg l.compatible T.h
  c := c
  hr' := p.starRoots
  twist := twist
  hg := hg
  hk := Diagram.vanishing T.E (frameEquiv p.starImage) R.evaluations.ambient hg l.compatible
    T.b c rank
  r := u
  r' := u'
  absolute := absolute
  source := source
  target := target
  pull := pull

end Unramified.PinnedCenters
end Langlands.Endoscopy.Weighted
