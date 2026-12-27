import Langlands.Endoscopy.Weighted.CommonShiftedDiagram
import Langlands.Endoscopy.Weighted.DiagramExponentialProductProof
import Langlands.Endoscopy.Weighted.DescentConnectedCentralizerProof
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.Dynamic.RepresentedStructure
import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! The lower stabilizer and its ambient torus for the family of common twists. -/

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

open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

/-- Embed the small lower Levi in the original group before the integral correction. -/
abbrev originalInclusion : D₀.lower.group ⟶ D.G := D₀.shift.face.incl ≫ A.inclusion

theorem original_fixed : D₀.originalInclusion ≫ Q.point.twist.α.asIso.hom = D₀.originalInclusion := by
  unfold originalInclusion DiagramUnramifiedAlignment.inclusion
  rw [Category.assoc, Category.assoc,
    DiagramExponentialProductProof.connectedFixed_comp_eq Q.point.twist.neutral]

theorem corrected_inclusion (i : D₀.Twists) :
    D₀.originalInclusion ≫ (D₀.model (D₀.z i)).c.hom = D₀.leviMap i := by
  rw [originalInclusion, Category.assoc]
  rfl

/-- The integral correction intertwines the original action with the
    action at the surviving torsion point. -/
theorem corrected_action (i : D₀.Twists) :
    Q.point.twist.α.asIso.hom ≫ (D₀.model (D₀.z i)).c.hom =
    (D₀.model (D₀.z i)).c.hom ≫ (D₀.model (D₀.z i)).δ.asIso.hom := by
  let U₀ := D₀.model (D₀.z i)
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsReduced D.G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field F _ D.G.X.hom
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints Ω
  intro z
  simp only [Grp.comp_hom_hom, ← Category.assoc]
  change D.G.affinePointsTarget U₀.c.hom 𝔸
    (D.G.affinePointsTarget Q.point.twist.α.asIso.hom 𝔸 z) =
    D.G.affinePointsTarget U₀.δ.asIso.hom 𝔸 (D.G.affinePointsTarget U₀.c.hom 𝔸 z)
  rw [U₀.conjugates, ← Q.point.twist.action, ← U₀.action, ← U₀.point]
  let u := D₀.t (D₀.z i).val * U₀.d
  let x : D.G.affinePoints 𝔸 := z
  change u * B.ad Q.point.twist.base x * u⁻¹ =
    B.ad (B.conj u⁻¹ Q.point.twist.base) (u * x * u⁻¹)
  have he : u⁻¹ * (u * x * u⁻¹) * u = x := by group
  rw [DescentConnectedCentralizer.ad_conj_apply, inv_inv, he]

namespace Refined
variable {D₀} (J : D₀.Refined)

/-- The lower stabilizer is also maximal in the full connected fixed group.
    Taking its ambient centralizer gives a placement before twisting. -/
theorem exists_originalPlacement :
    Nonempty (J.toShift.shifted.TorusPlacement D₀.originalInclusion) := by
  let V := J.toShift.shifted
  have hreg := (diagramLeviShift V.D V.u V.v V.w V.regular V.Zbar V.central
    ⟨V.Ybar, V.source⟩).1
  obtain ⟨S₀, s₀, hs, hS⟩ := (regularToralStabilizer V.n.pin _ hreg V.basePoint V.base_mem).1
  have hr : IsConnectedReductive D₀.lower.group :=
    IsConnectedReductive.of_fieldExtension (K := Ω) D₀.lower.pin.isConnectedReductive
  have hcl : IsClosedSubgroup D₀.shift.face.incl :=
    Dynamic.Affine.isClosedSubgroup_of_isRepresentedBy_centralizer _ D₀.shift.face.centralizer
  obtain ⟨T₁, t₁, -, ht₁⟩ := D₀.shift.face.split
  have hmax : IsMaximalTorus ((s₀ ≫ D₀.shift.face.incl) ≫ A.right.hom) :=
    (hs.comp_torusCentralizer hr t₁ D₀.shift.face.incl ht₁ hcl).comp_iso A.right
  obtain ⟨T, t, ht, hT⟩ := fixedTorusCentralizer F D.G D.redG Q.point.twist.α _
    Q.point.twist.pos Q.point.twist.power _ _ Q.point.twist.neutral S₀ _ hmax
  rw [Category.assoc, Category.assoc] at hT
  exact ⟨S₀, s₀, hs, hS, T, t, ht, hT⟩

/-- One pair of rational tori for the entire family. -/
def originalPlacement : J.toShift.shifted.TorusPlacement D₀.originalInclusion :=
  J.exists_originalPlacement.some

variable {J} (P₀ : J.toShift.shifted.TorusPlacement D₀.originalInclusion)

/-- The embedding changes by the corrected conjugation, keeping both tori. -/
def correctedPlacement (i : D₀.Twists) : J.toShift.shifted.TorusPlacement (J.schemeInclusion i) where
  S := P₀.S
  s := P₀.s
  lowerMaximal := P₀.lowerMaximal
  stabilizer := P₀.stabilizer
  T := P₀.T
  t := P₀.t ≫ (D₀.model (D₀.z i)).c.hom
  maximal := P₀.maximal.comp_iso _
  centralizer := P₀.centralizer.torusCentralizer_of_iso_square (Iso.refl _) (D₀.model (D₀.z i)).c
    (by rw [Category.assoc, D₀.corrected_inclusion, Iso.refl_hom, Category.id_comp])

/-- In these coordinates the inclusion of the two tori is independent of the twist. -/
theorem corrected_into (i : D₀.Twists) :
    (correctedPlacement P₀ i).intoTorus = P₀.intoTorus := by
  apply (correctedPlacement P₀ i).centralizer.hom_ext
  rw [ShiftedClass.TorusPlacement.intoTorus_comp]
  change _ = P₀.intoTorus ≫ P₀.t ≫ (D₀.model (D₀.z i)).c.hom
  rw [← Category.assoc, P₀.intoTorus_comp, Category.assoc, D₀.corrected_inclusion]
  rfl

private theorem rotated : (torusCentralizer (P₀.s ≫ D₀.originalInclusion)).IsRepresentedBy
    (P₀.t ≫ Q.point.twist.α.asIso.hom) :=
  P₀.centralizer.torusCentralizer_of_iso_square (Iso.refl _) Q.point.twist.α.asIso
    (by rw [Category.assoc, D₀.original_fixed, Iso.refl_hom, Category.id_comp])

/-- Restrict the automorphism of the original group to its stable ambient torus. -/
def torusAction : P₀.T ≅ P₀.T := CommGroupScheme.isoOfGroupIso
  ((rotated P₀).isoOfIsRepresentedBy P₀.centralizer)

theorem torusAction_comp : CommGroupScheme.groupHom (torusAction P₀).hom ≫ P₀.t =
    P₀.t ≫ Q.point.twist.α.asIso.hom :=
  (rotated P₀).isoOfIsRepresentedBy_hom_comp P₀.centralizer

theorem torusAction_corrected (i : D₀.Twists) :
    CommGroupScheme.groupHom (torusAction P₀).hom ≫ (correctedPlacement P₀ i).t =
    (correctedPlacement P₀ i).t ≫ (D₀.model (D₀.z i)).δ.asIso.hom := by
  change _ ≫ P₀.t ≫ (D₀.model (D₀.z i)).c.hom =
    (P₀.t ≫ (D₀.model (D₀.z i)).c.hom) ≫ _
  rw [← Category.assoc, torusAction_comp, Category.assoc, D₀.corrected_action, Category.assoc]

/-- The same action fixes the lower inclusion at every survivor. -/
theorem torusAction_fixed (i : D₀.Twists) :
    (correctedPlacement P₀ i).intoTorus ≫ CommGroupScheme.groupHom (torusAction P₀).hom =
      (correctedPlacement P₀ i).intoTorus := by
  rw [corrected_into]
  apply P₀.centralizer.hom_ext
  rw [Category.assoc, torusAction_comp, ← Category.assoc, P₀.intoTorus_comp,
    Category.assoc, D₀.original_fixed]

/-- Supply the adjoint coordinate map once for the whole family. -/
def correctedTwist (i : D₀.Twists) (V : CommGroupScheme (Spec (CommRingCat.of F)))
    (hV : IsTorus V.toGrp) (ad : P₀.T ⟶ V) : (correctedPlacement P₀ i).Twist where
  θ := torusAction P₀
  fixed := torusAction_fixed P₀ i
  V := V
  torus := hV
  ad := ad

end Refined
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
