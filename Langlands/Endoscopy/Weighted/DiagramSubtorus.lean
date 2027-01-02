import Langlands.Endoscopy.Weighted.CenterRecognition
import Langlands.Endoscopy.Weighted.DiagramTargetCoordinates
import Langlands.Endoscopy.Weighted.DiagramEllipticRank

/-! # Pinned comparison from an inclusion of the projected center -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Module Classical
open Langlands.Endoscopy.SimultaneousTransfer Langlands.CharZeroLocalField
open Langlands.GroupScheme.RelativeRoot
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted
open Nonstandard GMFamily InvariantCut InvariantCut.Characters LogGerm

universe v w e s d m x y f g a₁
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

namespace InvariantCut.Characters
variable {K : Type} [Field K] {I : Type} [Fintype I] {D : BasedDatum.{0,0,0}}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} (C : ShiftCoordinates K I)
  (u : D.X ≃+ characterLattice A)

attribute [-instance] Fintype.decidablePiFintype

/-- Nonzero restrictions of all absolute roots along the given torus map. -/
def torusRoots (j : C.T.toGrp ⟶ A.toGrp) : Finset (I → ℤ) :=
  let _ := Fintype.ofFinite D.I
  (Finset.univ.image fun i => torusRestriction C u j (D.datum.root i)).erase 0

variable {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut} {M : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem torusRoots_centerMap (hA : IsSplitTorus A.toGrp) (e : V ≃ₗ[ℝ] RealCocharacters D)
    (h : InvariantCut σ M) (b : Basis I ℤ (lattice e σ M))
    (hr : IsRootSet (relativeRoots e σ Set.univ)) :
    torusRoots C u (centerMap e b C hA u) = (h.rootCoordinates e b hr).characters := by
  let _ := Fintype.ofFinite D.I
  have hh (i : D.I) : torusRestriction C u (centerMap e b C hA u) (D.datum.root i) =
      rootLabel e b i := centerMap_pull e b C hA u _
  rw [h.characters_eq e b hr, torusRoots, funext hh]

end InvariantCut.Characters

namespace Unramified.PinnedCenters
open OrbitalGerm OrbitalTranslation

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {I J : Type} [Fintype I] [Fintype J] {p a h b q r : DiagramPinned F K}
  {P : InducedRegular.{0,v,w,0,e,0} F} {H : InducedClasses.{0,v,w,0,e,0,s,0} P}
variable [TopologicalSpace P.L.X] [TopologicalSpace P.L.X']
  [IsTopologicalGroup P.L.M'] [MeasurableSpace P.L.M'] [BorelSpace P.L.M']
attribute [local instance] affine affine' haar haar' DiagramPinned.finiteStarImage
variable [TopologicalSpace H.K] [IsAlgClosed H.K] (V : PinnedCenters.{0,v,w,e,s,d} H I J)

/-- The torus map determined by the pinned comparison of character lattices. -/
def quotientMap : V.W.p.torus.toGrp ⟶ V.U.pin.torus.toGrp :=
  CommGroupScheme.groupHom (V.U.pin.isSplitTorus.homOfCharacterMap V.W.lattice)

/-- The source center maps into the given target subtorus. -/
def MapsCenter : Prop :=
  ∃ z : V.C.T.toGrp ⟶ V.C'.T.toGrp, V.W.k ≫ V.quotientMap = z ≫ V.j

theorem quotientMap_eq (i : V.atlas.Index) :
    V.quotientMap = (V.change i).u.hom ≫ (V.atlas.coord i).ξ ≫ (V.change i).v.inv := by
  suffices (Additive.ofMul V.quotientMap : V.W.p.torus ⟶ V.U.pin.torus) =
      Additive.ofMul ((V.change i).u.hom ≫ (V.atlas.coord i).ξ ≫ (V.change i).v.inv)
      from congrArg Additive.toMul this
  apply V.U.pin.isSplitTorus.hom_ext_of_characters
  intro χ
  exact (V.U.pin.isSplitTorus.homOfCharacterMap_comp V.W.lattice χ).trans ((V.change i).pull χ).symm

theorem MapsCenter.vanishing {V : PinnedCenters.{0,v,w,e,s,d} H I J} (Hc : V.MapsCenter)
    (χ : characterLattice V.U.pin.torus) (hχ : characterLattice.comapHom V.j χ = 0) :
    characterLattice.comapHom V.W.k (V.W.lattice χ) = 0 := by
  obtain ⟨z, hz⟩ := Hc
  have he : characterLattice.comapHom V.W.k (V.W.lattice χ) =
      characterLattice.comapHom (V.W.k ≫ V.quotientMap) χ := by
    rw [← V.U.pin.isSplitTorus.homOfCharacterMap_comp V.W.lattice χ]
    exact (Category.assoc (Additive.ofMul V.W.k : V.C.T ⟶ V.W.p.torus)
      (V.U.pin.isSplitTorus.homOfCharacterMap V.W.lattice) χ).symm
  rw [he, hz]
  have hh : characterLattice.comapHom (z ≫ V.j) χ =
      characterLattice.comapHom z (characterLattice.comapHom V.j χ) :=
    Category.assoc (Additive.ofMul z : V.C.T ⟶ V.C'.T)
      (Additive.ofMul V.j : V.C'.T ⟶ V.U.pin.torus) χ
  rw [hh, hχ, map_zero]

variable {S : Finset (I → ℤ)}
  (T : ProjectedChart.{0,v,e,s,m,x,y,f,g,a₁,0,0}
    P.R H.ordinary P.dim S V.A.chart P.L.P V.Z V.labels.action)
attribute [local instance] ProjectedChart.group ProjectedChart.normed ProjectedChart.inner
  ProjectedChart.finite

attribute [local instance] DiagramData.group DiagramData.normed DiagramData.inner DiagramData.finite

variable {V T} in
/-- The auxiliary charts can use restrictions computed before choosing any target basis. -/
theorem DiagramData.characters_eq (D : DiagramData.{0,v,w,e,s,d,m,x,y,f,g,a₁,0,0} V T) :
    D.characters = torusRoots V.C' D.r' V.j := by
  rw [D.target]
  exact (torusRoots_centerMap V.C' D.r' V.U.pin.isSplitTorus D.e' D.h' D.c D.hr').symm

/-- Recover the target basis from an invariant closed central subtorus
containing the image of the source center. -/
def DiagramData.ofSubtorus [Finite T.σ.range] (X : DiagramCoverTori T.D p a h b q r) (R : X.Rows)
    (l : X.StarLifts T.σ T.M) (twist : T.Γ) (hg : T.σ twist = X.θ)
    (he : X.maps.LeviElliptic T.σ p.starImage T.M (R.ambient ⁻¹' T.M))
    (u : T.D.X ≃+ characterLattice V.W.p.torus)
    (hu : ∀ x, V.W.τ.inv ≫ u x = u (X.θ.weightEquiv x))
    (absolute : roots (V.W.p.inclusion ≫ V.W.i) = Set.range (fun i => u (T.D.datum.root i)))
    (source : V.W.k = centerMap T.E T.b V.C V.W.p.isSplitTorus u)
    (target : FixedSubtorus p.starImage (R.ambient ⁻¹' T.M) V.C'
      (X.maps.targetCoordinates V.W.invariants u hu) V.j)
    (hc : V.MapsCenter) : DiagramData.{0,v,w,e,s,d,m,x,y,f,g,a₁,0,0} V T := by
  let u' := X.maps.targetCoordinates V.W.invariants u hu
  let e' := frameEquiv p.starImage
  let M' := Diagram.targetRoots R.evaluations.ambient T.M
  have ht : FixedSubtorus p.starImage M' V.C' u' V.j := by
    unfold M'
    rw [R.targetRoots_eq]
    exact target
  let c₀ := (basis e' p.starImage M').2
  have rank := X.rank_of_elliptic R l hg he T.E T.b c₀
  have hv := Diagram.vanishing T.E e' R.evaluations.ambient hg l.compatible T.b c₀ rank
  have pull : ∀ x, V.W.lattice (u' x) = u (X.maps.pull x) :=
    X.maps.targetCoordinates_pull V.W.invariants u hu
  have hk (x : p.datum.X) (hx : torusRestriction V.C' u' V.j x = 0) :
      image e' p.starImage M' x = 0 := by
    have hz := hc.vanishing (u' x) (V.C'.coord.map_eq_zero_iff.mp hx)
    rw [pull, source] at hz
    apply (hv x).mpr
    apply (centerMap_hasDirections T.E V.C V.W.p.isSplitTorus u T.b).detects T.E
    exact (congrArg V.C.coord hz).trans (map_zero _)
  let c := ht.centerBasis e' V.U.pin.isSplitTorus hk
  exact DiagramData.ofCover V T X R l twist hg (X.rank_of_elliptic R l hg he T.E T.b c)
    c u u' absolute source (ht.eq_centerMap e' V.U.pin.isSplitTorus hk) pull

end Unramified.PinnedCenters
end Langlands.Endoscopy.Weighted
