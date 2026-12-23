import Langlands.Endoscopy.Weighted.CommonPosition
import Langlands.Endoscopy.Weighted.ChamberPosition
import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # An integral alignment before choosing the rational classes -/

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
set_option maxHeartbeats 1600000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Langlands.Geometry.Building

namespace IntegralPosition

/-- Precompose the right alignment by inverse conjugation in the pinned
centralizer. The geometric transporter changes, the torus charts do not. -/
def realign (A : DiagramUnramifiedAlignment Y S) (x : rationalPoints n.group) :
    DiagramUnramifiedAlignment Y S where
  twist := A.twist
  projection := A.projection
  left := A.left
  right := n.group.innerIso x⁻¹ ≪≫ A.right
  first := A.first
  second := by
    obtain ⟨d, hd, a, -, ha⟩ := A.second
    let b := baseChangeBasePoint (algebraBaseMap F Ω) Q.point.twist.D
      (x⁻¹ ≫ A.right.hom.hom.hom)
    let e := baseChangeCoeffEquiv F Ω Q.point.twist.D
    refine ⟨d, hd, e b * a, Subgroup.mem_top _, ?_⟩
    rw [Iso.trans_hom, innerIso_hom_comp, Functor.map_comp, baseChange_innerIso_hom,
      ← Category.assoc n.pin.toSplitPinning.inclusion, ← Category.assoc, ha, Category.assoc]
    rw [one_mul, one_mul, map_mul, MulEquiv.symm_apply_apply, innerIso_mul_hom]

/-- A single choice on the original integral centralizer works before
any choice of the family of twists or the smaller standard face. -/
theorem exists_realign (A : DiagramUnramifiedAlignment Y S) (hn : n.RationalChamber) :
    ∃ x : rationalPoints n.group, Nonempty (IntegralPosition (realign A x)) := by
  obtain ⟨T, t, V, ht, hV, ⟨z⟩⟩ := reductiveModelTorus F Q.point.twist.D Q.point.model
    Q.point.intersection.1
  obtain ⟨J⟩ := n.exists_placement hn _ (ht.comp_iso A.right.symm)
  have he : J.f ≫ n.pin.inclusion ≫ (realign A J.x).right.hom = t := by
    rw [← Category.assoc, ← J.factor]
    change ((t ≫ A.right.inv) ≫ (n.group.innerIso J.x).hom) ≫
      (n.group.innerIso J.x⁻¹).hom ≫ A.right.hom = t
    rw [innerIso_inv_hom, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  exact ⟨J.x, ⟨T, J.f, he.symm ▸ ht, V, hV, he.symm ▸ z⟩⟩

end IntegralPosition

/-- Reselect the matching classes after putting the right alignment in
integral position. The original Jordan representative and regular row
are kept fixed. -/
theorem exists_positioned_matching [IsTopologicalGroup H] [T2Space H]
    (hc : DiagramMatchingClassesStatement.{a,b,d,e,m,v}) (hg : DiagramGeometricClassStatement.{0,v})
    (hk : DiagramCommonClassesStatement.{v})
    (hw : WaldspurgerGroupBound F D.G) (hu : Nonempty (AmbientUnitPosition P R.i R.x))
    (hm : DiagramRowModel C M j) (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    {J : DiagramJordan D (C.target (P.L.q j.val))} (V : IntegralRepresentative O J)
    {Q : DiagramUnramified O V.J.ε} {w : DiagramPinned F (SeparableClosure F)}
    {R₀ : DiagramLeviPosition L w} (hb : IsQuasiSplit b₀.group)
    (N : DiagramMatchingConstruction C M j V.J Q U R₀) :
    ∃ N' : DiagramMatchingConstruction C M j V.J Q U R₀, Nonempty (IntegralPosition N'.alignment) := by
  obtain ⟨x, hx⟩ := IntegralPosition.exists_realign N.alignment N.lower.chamber
  let A' := IntegralPosition.realign N.alignment x
  obtain ⟨G⟩ := IntegralMatching.exists_at hc hg hw hu hm hp hd T V A' N.diff hb N.regular
  obtain ⟨D'⟩ := CommonTwists.exists_of_matching hk G hw hb N.upper.chamber N.lower.chamber N.based
  exact ⟨{ N with alignment := A', matching := G, twists := D' }, hx⟩

end Langlands.Endoscopy.Weighted.Unramified
