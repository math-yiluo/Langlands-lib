import Langlands.Endoscopy.Weighted.PinnedSourceTorus
import Langlands.Endoscopy.Weighted.DiagramFrameLattice

/-! # The barred centralizer comparison for a surviving source -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 4800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe a b d e w u
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget
open Langlands.Geometry.Building TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {row : W.Row j}
open Nonstandard GeometricLie DiagramOriginalDirection
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
open DiagramGeometricClassProof DiagramRemovalProof

variable {n : ℕ} {X : Type u} {S : SurvivingClasses P j (fun _ : Fin n => X)}
  {y : Fin n} {A₁ : ExponentialPosition J L S y} {x : X}
variable {Q : DiagramJordan D (W.point (P.L.q j.val))}
  {B : W.JordanPinning j Q A₁.shift.m}

namespace SourcePlacement
open DiagramPinnedOriginProof DiagramWeylChange
attribute [local instance] DiagramOriginalDirection.affineEndo finiteEndo finiteAmbient

open DiagramOriginalPinning.OrbitCoordinates RealTorusSpace
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

private theorem precomp_fixed {k : Type} [Field k]
    {H K K' : GroupScheme (Spec (CommRingCat.of k))} {α : Aut H} {i : K ⟶ H}
    (h : IsConnectedFixed α i) (e : K' ≅ K) (hc : ConnectedSpace K'.X.left) :
    IsConnectedFixed α (e.hom ≫ i) := by
  obtain ⟨-, R, f, j₀, hf, hj, rfl⟩ := h
  refine ⟨hc, R, f, e.hom ≫ j₀, hf, ?_, Category.assoc _ _ _⟩
  have : IsIso e.hom.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso e.hom
  change IsOpenImmersion (e.hom.hom.hom.left ≫ j₀.hom.hom.left)
  infer_instance

variable (U₁ : SourcePlacement hp row A₁ B x) (hn : D.HasRootNorms)
  {p : DiagramOriginalPinning T} (Z : p.OrbitCoordinates A₁.shift.I.maps)
local notation "R₀" => U₁.place.frame
local notation "g₁" => A₁.shift.g
local notation "d₁" => Z.barredIso (R₀) A₁.shift.I.lattice

/-- An extension of the fixed-lattice torus identification to a geometric
isomorphism from the barred group to the actual connected centralizer. -/
structure Extension where
  iso : (𝔹).obj (g₁).group ≅ (𝔹).obj A₁.P.D
  torus : (𝔹).map (g₁).pin.inclusion ≫ iso.hom =
    CommGroupScheme.groupHom (d₁).hom ≫ (𝔹).map (U₁.inclusion hn)

/-- Compose the comparison with the frame conjugator. Both the fixed group
and the cocharacter map then have the prescribed geometric coordinates. -/
def embedding (H : U₁.Extension hn Z) : Z.FixedEmbedding A₁.shift.I.lattice U₁.place.ν where
  adj := U₁.action p
  action := U₁.action_hom p
  k := H.iso.hom ≫ (𝔹).map A₁.P.incl ≫ U₁.conjugator.hom
  fixed := precomp_fixed (U₁.fixed p) H.iso (g₁).pin.isConnectedReductive.connectedSpace
  j := (d₁).hom ≫ U₁.torusMap p
  square := by
    rw [← Category.assoc, H.torus, Category.assoc, U₁.square]
    exact (Category.assoc (CommGroupScheme.groupHom (d₁).hom)
      (CommGroupScheme.groupHom (U₁.torusMap p)) p.pin.inclusion).symm
  coord := Z.barredIso_coord (R₀) A₁.shift.I.lattice

/-- Conversely, an embedding with the specified coordinates induces an
extension by uniqueness of the connected fixed subgroup. -/
def extension (V : Z.FixedEmbedding A₁.shift.I.lattice U₁.place.ν) : U₁.Extension hn Z := by
  have h := V.fixed.transport (U₁.fixed p) (Iso.refl _) (by
    rw [Iso.refl_hom, Category.comp_id, Category.id_comp, V.action, U₁.action_hom])
  refine ⟨h.choose, ?_⟩
  have he := h.choose_spec.trans (Category.comp_id V.k)
  have hj : V.j = (d₁).hom ≫ U₁.torusMap p := by
    apply (g₁).pin.isSplitTorus.hom_ext_of_cocharacters_over_field
    intro y
    exact (V.coord y).trans (Z.barredIso_coord (R₀) A₁.shift.I.lattice y).symm
  have := (U₁.fixed p).mono_hom
  apply FixedLeviCentralizerProof.cancel_mono_hom ((𝔹).map A₁.P.incl ≫ U₁.conjugator.hom)
  rw [Category.assoc, he, V.square, hj, Category.assoc, U₁.square]
  exact Category.assoc (CommGroupScheme.groupHom (d₁).hom)
    (CommGroupScheme.groupHom (U₁.torusMap p)) p.pin.inclusion

theorem extension_iff : Nonempty (U₁.Extension hn Z) ↔
    Nonempty (Z.FixedEmbedding A₁.shift.I.lattice U₁.place.ν) :=
  ⟨Nonempty.map (U₁.embedding hn Z), Nonempty.map (U₁.extension hn Z)⟩

variable (p₁ : DiagramOriginalPosition T) (s : (p₁.original J.action).datum.Y →+ Additive ℂˣ)
  (R₁ : A₁.FullTransfer)

/-- The remaining comparisons with the Lie diagram for a fixed source placement. -/
structure Comparison where
  coord : (p₁.original J.action).OrbitCoordinates A₁.shift.I.maps
  quotient : ∀ χ, coord.d χ = characterLattice.congr U₁.place.torus.reference.d χ
  parameter : coord.Parameters s R₁.chart.q.s
  group : U₁.Extension hn coord

/-- The geometric Jordan data use the source itself as the matching point. -/
def geometricJordan (H : U₁.Comparison hn p₁ s R₁) : W.GeometricJordan j p₁ s Q R₁ where
  pin := B
  δ := W.sourceDiagram hp row S y x
  place := U₁.place
  coord := H.coord
  quotient := H.quotient
  parameter := H.parameter
  fixed := U₁.embedding hn H.coord H.group

end SourcePlacement
end PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted.Unramified
