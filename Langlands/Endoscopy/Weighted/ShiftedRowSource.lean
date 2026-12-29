import Langlands.Endoscopy.Weighted.ShiftedExponentialRow
import Langlands.Endoscopy.Weighted.ShiftedLeviMatching
import Langlands.Endoscopy.Weighted.ToralCommutatorLift

/-! # Source characters on individual shifted exponential rows -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
open Nonstandard CentralProjection RationalLie GroupScheme GaloisPointComparison TwistedConjugacy
open Principal TorusAbelianization LocalDuality GeometricIntegralForms LatticeExponential
open GeometricLie StableOrbit LeviCoverIndexProof SimultaneousTransfer
open Langlands.Endoscopy.Weighted.Unramified
open scoped GroupScheme.Lie.FieldLie

universe a b d e l s
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : B.n.group ⟶ G} {n : ℕ} {J : Fin n → Type s} {Q : InducedRegular.{a,b,d,0,e,l} F}
  {k : Q.L.rows.regular} {S : SurvivingClasses Q k J} {y : Fin n} (D : B.ExponentialRow S y i)
  (P : B.TorusPlacement i)

local notation "Ω" => SeparableClosure F

/-- A parameter for the source extension on the original Levi. Its cover and
pairing are independent of those for the character of the full group. -/
structure SourceParameter where
  cover : GroupScheme (Spec (CommRingCat.of F))
  derived : GroupScheme (Spec (CommRingCat.of F))
  δ : derived ⟶ G
  q : cover ⟶ derived
  sc : IsSimplyConnectedDerivedCover δ q
  W : Type
  U : Type
  V : Type
  [weil : Group W]
  [left : CommGroup U]
  [right : CommGroup V]
  complex : TorusComplex W U V
  pairing : TorusComplex.Pairing (ambientComplex Ω (P.choice sc)) complex
  z : (W → U) × V
  parameter : (ambient Ω (P.choice sc)).HasParameter
    (Q.L.U.source.char.comp D.equiv.toMonoidHom) pairing z

namespace SourceParameter
attribute [instance] weil left right
variable {D P} (A : D.SourceParameter P)

include L in
theorem toral (b : isotropy (Points Ω M.group) (extend Ω M.group X)) :
    fromCover (B := B) i b.val ∈ (ambient Ω (P.choice A.sc)).torus.range := by
  have hb : B.coverMap b.val ∈ B.lower L.target.orbit :=
    (B.mem_stabilizer_iff b.val).mpr b.property
  obtain ⟨v, hv⟩ := (P.mem_lower_iff L.target.orbit _).mp hb
  refine ⟨v ≫ P.intoTorus.hom.hom, ?_⟩
  change (v ≫ P.intoTorus.hom.hom) ≫ P.t.hom.hom = b.val ≫ (B.D.f ≫ i).hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, P.intoTorus_comp, Grp.comp_hom_hom,
    ← Category.assoc, hv, Grp.comp_hom_hom, ← Category.assoc]
  rfl

include L A in
/-- The row point and initial point have the same value under the source
character even when the covering group is ramified. -/
theorem value (x : J y) :
    Q.L.U.source.char (D.equiv (D.u x)) = Q.L.U.source.char (D.equiv D.initialPoint.val) := by
  obtain ⟨g, -, he⟩ := D.point x
  have eqv (σ : Ω ≃ₐ[F] Ω) (a : Points Ω M.group) :
      fromCover (B := B) i (σ • a) = σ • fromCover (B := B) i a := (conjugate_comp _ σ a).symm
  apply character_eq_of_toral_commutator Ω (P.choice A.sc) A.parameter
    (fromCover (B := B) i g.val) (fromCover (B := B) i D.split.b.val) _ (A.toral L D.split.b) _
    (D.u x) D.initialPoint.val D.split.shift _ (D.initialPoint.property.trans D.split.base)
  · intro σ
    rw [← eqv, ← map_inv, ← map_mul]
    exact A.toral L ((transporterCocycle _ _ g).val σ)
  · intro σ
    rw [← eqv, D.split.fixed]
  · rw [map_mul, map_mul, map_inv] at he
    exact he

include L A in
theorem multiplier (x : J y) :
    Q.L.U.source.char (D.equiv (D.u x) * (D.equiv D.initialPoint.val)⁻¹) = 1 := by
  rw [map_mul, map_inv, A.value L x, mul_inv_cancel]

end SourceParameter
end Langlands.Endoscopy.Weighted.ShiftedClass.ExponentialRow
