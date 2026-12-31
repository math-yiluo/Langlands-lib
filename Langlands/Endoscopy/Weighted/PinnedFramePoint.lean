import Langlands.Endoscopy.Weighted.PinnedFrameDescent
import Langlands.Endoscopy.Weighted.PinnedFrameCount

/-! # Smaller Levi and fibre at a compact rational match -/
noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 230000

namespace Unramified.PinnedLevi.GeometricTarget.CompactFamily
open GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}
  {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  (K : W.CompactFamily j hp I x Q)
open MatchingFibresCount RationalLie DescentLeviTransportProof HyperspecialMatching LeviCoverIndexProof
open scoped GeometricLie
attribute [local instance] DiagramFrame.affineS DiagramFrame.affineW DiagramFrame.affineU
local notation "Ω" => SeparableClosure F
local notation "Δ₀" => C.O.diagramLocus (W.point (P.L.q j.val))
local notation "ι₀" => twistRationalMap F D.G
local notation "V₀" => K.pairs
local notation "A₀" => K.parameter
local notation "T₀" => K.parameter.residual.twist
local notation "B₀" => space T
variable (y : C.O.diagramLocus (W.point (P.L.q j.val)))
local notation "k₀" => K.twistIndex y

/-- A rational Lie representative above the given match, prior to the unit test. -/
def seed : (V₀).S (k₀) :=
  ⟨(Classical.choose (K.covers y)).val.2, (Classical.choose (K.covers y)).property⟩

/-- Descent based at the twist of this point. No integral model for its
neutral centralizer is required. -/
structure PointDescent where
  source : (T₀).Rebase ((V₀).t (k₀))
  endoscopic : Q.Endoscopic I
  regular : (Lie.elementCentralizer endoscopic.E (endoscopic.parameter K.log).toMul).IsRepresentedBy
    endoscopic.b
  direction : endoscopic.Direction K.log
  place : (A₀).TorusAt source
    ⟨_, (V₀).representative_mem (k₀) source (K.seed y)⟩
  placement : DiagramFrame.Logarithm.Parameter.TorusAt.Placement (V := V₀) (i := k₀)
    place direction.a

theorem exists_pointDescent (hn : D.HasRootNorms) : Nonempty (K.PointDescent y) := by
  obtain ⟨hb, he⟩ := D.bounds_of_norms T hn
  obtain ⟨S⟩ := HyperspecialTwistData.exists_rebase D.redG D.redM hb (T := T₀)
    ((V₀).reps.mem (k₀))
  obtain ⟨B⟩ := K.log.exists_endoscopic he K.joins
  obtain ⟨R⟩ := B.exists_direction K.log
  obtain ⟨t⟩ := (A₀).exists_torusAt S ⟨_, (V₀).representative_mem (k₀) S (K.seed y)⟩
  obtain ⟨M⟩ := t.exists_placement (V := V₀) (i := k₀) R.a R.split
  exact ⟨⟨S, B, B.regular K.log he K.joins, R, t, M⟩⟩

namespace PointDescent
variable {K y} (R : K.PointDescent y)
local notation "H₁" => R.source.twist.D
local notation "f₁" => R.source.twist.i
local notation "M₁" => R.placement.lower
local instance affSource : IsAffineHom (H₁).X.hom := R.source.red.isAffineHom

theorem centralizer : (torusCentralizer (R.endoscopic.z ≫ K.log.norm.r ≫ R.place.j)).IsRepresentedBy
    (M₁).f := by
  rw [← R.direction.centralizer, ← R.placement.identifies]
  exact (M₁).centralizer

/-- The inverse differential gives the regular parameter. Its actual image
in the ambient Lie algebra is the representative above the rational match. -/
theorem parameter : IsMaximalTorus R.placement.torus ∧
    (Lie.elementCentralizer (M₁).H (M₁).x.toMul).IsRepresentedBy R.placement.torus ∧
    Lie.targetMapLinear R.placement.torus F (K.log.norm.j K.log.Y) = (M₁).x ∧
    leviLieTransport Ω (f₁) (Lie.targetMapLinear (M₁).f F (M₁).x) = (K.seed y).val := by
  refine ⟨R.placement.maximal, R.placement.full, R.placement.parameter_eq, ?_⟩
  rw [R.placement.image]
  exact (V₀).representative_image _ _ _

/-- The labels of the smaller Levi give pairs at the original twist. -/
def pair (q : (M₁).Classes) : (V₀).Pairs :=
  ⟨⟨k₀, ((M₁).equiv q).val⟩, ((M₁).equiv q).property⟩

/-- Use the actual image by the two Lie inclusions in the exponential. -/
def vector (q : (M₁).Classes) :=
  leviLieTransport Ω (f₁) (Lie.targetMapLinear (M₁).f F ((M₁).point q))

def product (q : (M₁).Classes) : Δ₀ :=
  ⟨descentPoint (B₀) (A₀).E.exp (T₀).base ((V₀).t (k₀)) (R.vector q),
    ((V₀).descent.1 _).mpr ⟨_, R.source.mem, _,
      ((A₀).orbit_bijOn R.source).mapsTo ((M₁).large.mem q), rfl⟩⟩

theorem vector_conjugate (q : (M₁).Classes) :
    ∃ g ∈ (V₀).neutral (k₀), g • ((M₁).equiv q).val = R.vector q := by
  obtain ⟨r, hr⟩ := ((M₁).equiv_iff q _).mp rfl
  let g := AffineWeil.sectionsCoeffEquiv F (H₁) r
  have he := (transport_adjoint (K := Ω) (f₁) g
    ((V₀).representative (k₀) R.source ((M₁).equiv q))).symm.trans
      (congrArg (leviLieTransport Ω (f₁)) hr)
  rw [(V₀).representative_image] at he
  exact ⟨_, ((V₀).rational_iff (k₀) R.source _).mpr ⟨g, rfl⟩, he⟩

/-- The two products are conjugate by a rational element of the connected
centralizer at the twist. -/
theorem conjugate (q : (M₁).Classes) :
    (B₀).IsConjugate ((V₀).neutral (k₀)) ((V₀).phi (R.pair q)) (R.product q).val := by
  obtain ⟨g, hg, he⟩ := R.vector_conjugate q
  have hi := ((V₀).neutral (k₀)).inv_mem hg
  have hf := (mem_rationalConjugate_iff.mp hi).2
  have hn : (T₀).N ≤ (T₀).I := le_sup_right
  have hc : (B₀).conj g⁻¹ ((B₀).conj ((V₀).t (k₀))⁻¹ (T₀).base) =
      (B₀).conj ((V₀).t (k₀))⁻¹ (T₀).base :=
    descent_conj_fix (B₀) (isotropy_le (T₀) (hn hf))
  have hz : ((M₁).equiv q).val ∈ (A₀).E.domain := by
    obtain ⟨n, -, hn⟩ := ((V₀).lie.1 (k₀) ((M₁).equiv q).property).2
    have hm := (A₀).E.stable ((V₀).t (k₀)) _ ((A₀).E.stable n _ (A₀).domain)
    rwa [hn, smul_inv_smul] at hm
  refine ⟨g⁻¹, hi, ?_⟩
  change (B₀).conj g⁻¹
    ((B₀).left ((A₀).E.exp ((M₁).equiv q).val) ((B₀).conj ((V₀).t (k₀))⁻¹ (T₀).base)) =
    (B₀).left ((A₀).E.exp (R.vector q)) _
  rw [descent_conj_exp (B₀) (A₀).E.conjugate hz, inv_inv, he, hc]

theorem above_iff (q : (M₁).Classes) :
    (B₀).IsConjugate (ι₀).range y.val (R.product q).val ↔
      (B₀).IsConjugate (ι₀).range y.val ((V₀).phi (R.pair q)) := by
  have h := isConjugate_mono (B₀) (K := (ι₀).range)
    (fun _ hg => (mem_rationalConjugate_iff.mp hg).1) (R.conjugate q)
  exact ⟨fun e => isConjugate_trans _ e (isConjugate_symm _ h), fun e => isConjugate_trans _ e h⟩

abbrev Fibre := {q : (M₁).Classes // (B₀).IsConjugate (ι₀).range y.val (R.product q).val}

theorem pair_injective : Function.Injective R.pair := by
  intro q r he
  exact (M₁).equiv.injective (Subtype.ext (congrArg (fun p : (V₀).Pairs => p.val.2) he))

theorem pair_surjective (p : K.allFibre y) : ∃ q, R.pair q = p.val := by
  obtain ⟨⟨⟨i, z⟩, hz⟩, h⟩ := p
  have hi : (k₀) = i := K.twistIndex_eq y ⟨⟨⟨i, z⟩, hz⟩, h⟩
  subst i
  obtain ⟨q, hq⟩ := (M₁).equiv.surjective ⟨z, hz⟩
  exact ⟨q, Subtype.ext (Prod.ext rfl (congrArg Subtype.val hq))⟩

/-- Reindex the entire fibre by the ordinary rational classes of the
smaller Levi whose actual exponential products give the specified match. -/
def fibreEquiv : R.Fibre ≃ K.allFibre y :=
  Equiv.ofBijective (fun q => ⟨R.pair q.val, (R.above_iff q.val).mp q.property⟩)
    ⟨fun _ _ h => Subtype.ext (R.pair_injective (congrArg Subtype.val h)), by
      intro p
      obtain ⟨q, hq⟩ := R.pair_surjective p
      exact ⟨⟨q, (R.above_iff q).mpr (hq.symm ▸ p.property)⟩, Subtype.ext hq⟩⟩

theorem nonempty : Nonempty R.Fibre :=
  ⟨R.fibreEquiv.symm ⟨_, Classical.choose_spec (K.covers y)⟩⟩

/-- Count with the smaller Levi labels, before and after testing the unit. -/
theorem count (row : W.Row j) (hn : D.HasRootNorms) :
    let m := W.diagramIndex j hp y
    let h := Nat.card {k // (V₀).survives k}
    m ≠ 0 ∧ Nat.card R.Fibre * m = ((V₀).neutral (k₀)).relIndex ((V₀).large (k₀)) ∧
    ((¬ (V₀).survives (k₀) ∧ IsEmpty (K.fibre y) ∧
        ∀ g, P.R.space.conj g (W.rowEquiv j hp row y).val ∉ P.R.coset) ∨
      ((V₀).survives (k₀) ∧ Nat.card R.Fibre * m = h ∧ Nat.card R.Fibre = h / m)) := by
  obtain ⟨hm, hfull, hcase⟩ := K.count row hn y
  have h := (congrArg (· * W.diagramIndex j hp y) (Nat.card_congr R.fibreEquiv)).trans hfull
  refine ⟨hm, h, ?_⟩
  rcases hcase with ⟨he, ha⟩ | ⟨hs, -⟩
  · exact .inl ⟨fun hs => not_nonempty_iff.mpr he ((K.retained_iff y).mpr hs), he, ha⟩
  · have hh := h.trans ((V₀).integral_index (D.bounds_of_norms T hn).1 _ hs)
    exact .inr ⟨hs, hh, (Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero hm) hh.symm).symm⟩

end PointDescent
end Unramified.PinnedLevi.GeometricTarget.CompactFamily
end Langlands.Endoscopy.Weighted
