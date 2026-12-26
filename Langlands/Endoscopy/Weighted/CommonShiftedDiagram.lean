import Langlands.Endoscopy.Weighted.ShiftedMatchedPinning
import Langlands.Endoscopy.Weighted.RationalCharacterDiagram
import Langlands.Endoscopy.Weighted.CommonRefinement

/-! # The geometric character diagram for each surviving twist -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096

/-- The lower Levi maps into the rational ambient Levi by the corrected twist. -/
def leviMap (i : D₀.Twists) : D₀.lower.group ⟶ D.G :=
  D₀.shift.face.incl ≫ (D₀.model (D₀.z i)).corrected A.right

theorem smaller_apply (i : D₀.Twists) (x : rationalPoints D₀.lower.group) :
    D₀.smaller i x = B₀.levi.f (rationalPoints.map (D₀.leviMap i) x) := by
  unfold smaller neutral leviMap
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (i : D₀.Twists)

/-- The inclusion appearing in the refinement, expressed in the original Levi subgroup. -/
abbrev intoLevi : (J.refinement i).R →* P.M :=
  (J.refinement i).incl.codRestrict P.M (fun x => J.levi i ⟨x, rfl⟩)

theorem intoLevi_eq (x : (J.refinement i).R) :
    B₀.levi.equiv.symm (J.intoLevi i x) = rationalPoints.map (D₀.leviMap i) x :=
  B₀.levi.symm_apply (D₀.smaller_apply i x)

/-- Use the lower group in the coordinates of the shifted class. -/
abbrev schemeInclusion : J.toShift.shifted.n.group ⟶ D.G := D₀.leviMap i

/-- Geometric inputs to the character calculation at a single surviving twist. -/
structure TorusData where
  placement : J.toShift.shifted.TorusPlacement (J.schemeInclusion i)
  cover : GroupScheme (Spec (CommRingCat.of F))
  derived : GroupScheme (Spec (CommRingCat.of F))
  δ : derived ⟶ D.G
  q : cover ⟶ derived
  sc : IsSimplyConnectedDerivedCover δ q
  matchData : C₁.Matching placement sc

namespace TorusData
variable {J C₁ i} (V : J.TorusData C₁ i)

/-- The abelianization on geometric points of the given Levi. -/
abbrev ab := ambient (SeparableClosure F) (V.placement.choice V.sc)

/-- Its expression on the subgroup used in the integral. -/
abbrev subgroupAb := V.ab.along B₀.levi.equiv.symm.toMonoidHom

abbrev ambientForm := V.placement.ambientPairing V.matchData.c V.matchData.phase V.sc
  (regA := continuousDual) (identityMap _)

abbrev stabilizerForm := V.placement.stabilizerPairing V.matchData.a.A V.matchData.c
  V.matchData.phase continuousDual

/-- Parameters of the two given characters in the coordinates of the torus. -/
structure Parameters where
  omega : V.ab.HasParameter (P.L.ω.comp B₀.levi.equiv.toMonoidHom) V.ambientForm
    (V.matchData.e.α, 1)
  z : (V.matchData.W → Dual (Lattice F (SeparableClosure F) V.placement.T)) ×
    Dual (Lattice F (SeparableClosure F) (V.placement.choice V.sc).scTorus)
  source : V.ab.HasParameter (P.L.U.source.char.comp B₀.levi.equiv.toMonoidHom) V.ambientForm z

namespace Parameters
variable {V} (E : V.Parameters)

include E in
theorem omega_eq : P.L.ω = (V.matchData.e.omega V.matchData.c V.matchData.phase).comp
    B₀.levi.equiv.symm.toMonoidHom := by
  have he := (hasParameter_iff (SeparableClosure F) (V.placement.choice V.sc)
    V.ambientForm V.matchData.e.hy _).mp E.omega
  apply MonoidHom.ext
  intro y
  exact (congrArg P.L.ω (B₀.levi.equiv.apply_symm_apply y).symm).trans
    (DFunLike.congr_fun he (B₀.levi.equiv.symm y))

theorem source_parameter : V.subgroupAb.HasParameter P.L.U.source.char V.ambientForm E.z := by
  have he : (P.L.U.source.char.comp B₀.levi.equiv.toMonoidHom).comp
      B₀.levi.equiv.symm.toMonoidHom = P.L.U.source.char := by
    apply MonoidHom.ext
    intro y
    exact congrArg P.L.U.source.char (B₀.levi.equiv.apply_symm_apply y)
  exact he ▸ E.source.along B₀.levi.equiv.symm.toMonoidHom

/-- The weight in the refinement is the original ambient character on its subgroup. -/
def characters (r₀ : C₁.RootConditions) : OrbitExpansion.CharacterDiagram
    (V.matchData.pinning r₀).i V.subgroupAb (J.toShift.shifted.abelianLift C₁.target.orbit)
    (J.intoLevi i) (V.matchData.pinning r₀).Q V.ambientForm V.stabilizerForm
    (V.matchData.pinning r₀).Z P.L.ω :=
  (V.matchData.characters r₀).along B₀.levi.equiv.symm.toMonoidHom (J.intoLevi i)
    (J.intoLevi_eq i) P.L.ω E.omega_eq

include E in
theorem weight_eq : C₁.weight = P.L.ω.comp (J.intoLevi i) := by
  have he := V.matchData.a.weight_eq V.matchData.f V.matchData.square V.matchData.e
    V.matchData.param V.matchData.c V.matchData.phase V.matchData.U V.matchData.hs
    V.matchData.onto V.matchData.inflation
  rw [he, E.omega_eq]
  apply MonoidHom.ext
  intro y
  exact congrArg (V.matchData.e.omega V.matchData.c V.matchData.phase) (J.intoLevi_eq i y).symm

end Parameters
end TorusData
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
