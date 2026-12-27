import Langlands.Endoscopy.Weighted.CommonShiftedExpansion
import Langlands.Endoscopy.Weighted.ToralCommutatorLift

/-! # Variation of the source extension on a shifted orbit -/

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
open GeometricLie StableOrbit LeviCoverIndexProof

namespace Refined
variable {D₀} (J : D₀.Refined) {T₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  (C₁ : J.toShift.shifted.PinnedChart T₀) (i : D₀.Twists)
  (P₀ : J.toShift.shifted.TorusPlacement (J.schemeInclusion i))

/-- The source extension is given by a torus parameter on the original
rational Levi. Its cover and dual cycle can be chosen independently of the
ambient weight. -/
structure SourceParameter where
  cover : GroupScheme (Spec (CommRingCat.of F))
  derived : GroupScheme (Spec (CommRingCat.of F))
  δ : derived ⟶ D.G
  q : cover ⟶ derived
  sc : IsSimplyConnectedDerivedCover δ q
  W₁ : Type
  B₁ : Type
  N₁ : Type
  [weil : Group W₁]
  [left : CommGroup B₁]
  [right : CommGroup N₁]
  complex : TorusComplex W₁ B₁ N₁
  pairing : TorusComplex.Pairing (ambientComplex Ω (P₀.choice sc)) complex
  z : (W₁ → B₁) × N₁
  parameter : (ambient Ω (P₀.choice sc)).HasParameter
    (P.L.U.source.char.comp B₀.levi.equiv.toMonoidHom) pairing z

namespace SourceParameter
attribute [instance] weil left right
variable {J i P₀} (D₁ : J.SourceParameter i P₀)

include C₁ in
/-- The image in the original Levi of each element fixing the upper
vector belongs to the ambient torus of the given placement. -/
theorem toral (b : isotropy (Points Ω D₀.upper.group) (extend Ω D₀.upper.group J.X₀)) :
    J.fromCover i b.val ∈ (ambient Ω (P₀.choice D₁.sc)).torus.range := by
  have hb : J.toShift.shifted.coverMap b.val ∈ J.toShift.shifted.lower C₁.target.orbit :=
    (J.toShift.shifted.mem_stabilizer_iff b.val).mpr b.property
  obtain ⟨v, hv⟩ := (P₀.mem_lower_iff C₁.target.orbit _).mp hb
  refine ⟨v ≫ P₀.intoTorus.hom.hom, ?_⟩
  change (v ≫ P₀.intoTorus.hom.hom) ≫ P₀.t.hom.hom =
    b.val ≫ (J.toShift.shifted.D.f ≫ J.schemeInclusion i).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, P₀.intoTorus_comp, Grp.comp_hom_hom,
    ← Category.assoc, hv, Grp.comp_hom_hom, ← Category.assoc]
  rfl

include C₁ D₁ in
theorem value (T : J.InitialSplit i) (x : D₀.Classes) :
    P.L.U.source.char (B₀.levi.equiv (D₀.unipotent i x)) =
      P.L.U.source.char (B₀.levi.equiv (J.initialPoint i).val) := by
  obtain ⟨g, -, he⟩ := T.point x
  have eqv (σ : Ω ≃ₐ[F] Ω) (a : Points Ω D₀.upper.group) :
      J.fromCover i (σ • a) = σ • J.fromCover i a := (conjugate_comp _ σ a).symm
  apply character_eq_of_toral_commutator Ω (P₀.choice D₁.sc) D₁.parameter
    (J.fromCover i g.val) (J.fromCover i T.b.val) _ (D₁.toral C₁ T.b) _
    (D₀.unipotent i x) (J.initialPoint i).val T.shift _ ((J.initialPoint i).property.trans T.base)
  · intro σ
    rw [← eqv, ← map_inv, ← map_mul]
    exact D₁.toral C₁ ((transporterCocycle _ _ g).val σ)
  · intro σ
    rw [← eqv, T.fixed]
  · rw [map_mul, map_mul, map_inv] at he
    exact he

include C₁ D₁ in
theorem multiplier (T : J.InitialSplit i) (x : D₀.Classes) :
    P.L.U.source.char (B₀.levi.equiv (D₀.unipotent i x) *
      (B₀.levi.equiv (J.initialPoint i).val)⁻¹) = 1 := by
  rw [map_mul, map_inv, D₁.value C₁ T x, mul_inv_cancel]

end SourceParameter
end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
