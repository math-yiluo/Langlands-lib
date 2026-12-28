import Langlands.Ngo.Hitchin.KostantFramedPicard
import Langlands.Ngo.Hitchin.FixedComponentComparisonProof
import Langlands.Ngo.Hitchin.CoinvariantFinitenessProof
import Langlands.Ngo.Hitchin.FixedTorusCoinvariantsProof
import Langlands.Ngo.Hitchin.PointedAnisotropic

/-! # Rigidification from the stabilizer of a split cameral component -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000
universe u v w d
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}
  [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]
  {I : Type w} [Finite I] {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
  {R : RootDatum I M N} [R.IsReduced] (β : R.Base) (hg : GoodCharacteristic k β)
  {Θ : Type v} [Group Θ] [Finite Θ] {τ : EtaleRightTorsor X.left Θ} {α : Θ →* R.Aut}
  {B : ToralTwist X.hom τ α} {δ : ToralDilation k R} (E : B.Dilation δ) (W : B.Weyl)
  {P : Over X.left} [IsFinite P.hom] [Etale P.hom] [Surjective P.hom] (s : τ.F.obj (op P))
  (hs : ∀ V : Over X.left, Function.Bijective fun f : V ⟶ P => τ.F.map f.op s)
  {Jc : CommGroupScheme B.base.bundle.left} (e : Cameral.Evaluation B Jc.toGrp) (he : e.Regular)
  {σ : Dilation ((Over.map B.base.bundle.hom).obj Jc.X)}
  (h : GroupDilation Jc.toGrp (.ofGm E.baseAction) σ) (D : LineBundle X.left)

variable
  [Smooth (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)).X.hom]
  [IsAffineHom (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)).X.hom]
  {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {a : Parameter X (E.twistedBase D) (Over.mk t)}
  {z : Spec (.of Ω) ⟶ (E.twistedSpace D).left} {r : Spec (.of Ω) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α)) ×
    Subgroup (SemidirectProduct R.weylGroup Θ (weylAction α))}
  (A : SplitComponent X (E.twistedCover D) (W.deckSections s hs) (W.twistedAction E D)
    (W.twistedAction_invariant E D) a z r L)
  (ht : Set.range (z ≫ (E.twistedCover D).left) ⊆ (E.twistedRegular D : Set _))
  (x : Over.mk t ⟶ X) (hx : mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X (E.twistedRegular D) a)

local notation "π" => ToralTwist.Dilation.twistedCover E D
local notation "rs" => ToralTwist.Dilation.twistedRegular E D

include hg he A ht hx in
/-- Finite unramified fixed points of the component stabilizer control all
sections. Evaluation at any regular mark detects them after any base change. -/
theorem sectionBound_of_component {I' : Type d} [Fintype I'] [Fintype L.2]
    (b : Module.Basis I' ℤ N)
    (hf : IsFinite (fixedTorus Ω b ((cameralRepresentation α).comp L.2.subtype)).X.hom)
    (hu : FormallyUnramified (fixedTorus Ω b ((cameralRepresentation α).comp L.2.subtype)).X.hom) :
    SectionsEmbedInFiniteEtale (Over.mk (projection X (Over.mk t)))
      (centralizer X (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) a) ∧
    ∀ T, Function.Injective (markedEvaluation X
      (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) a x T) := by
  have hne : (regularOpen X rs a : Set (family X (Over.mk t)).left).Nonempty := ⟨_, hx⟩
  obtain ⟨v, hv, hex, hc⟩ := fixedComponentComparison k X β hg B E W P s hs
    (Jc := Jc) e he h D Ω t a hne
  constructor
  · obtain ⟨_, G, _, _, U, hU⟩ := hc z r L A ht
    obtain ⟨_, hj, _, _, _, _, hsec⟩ := hU I' b
    exact sectionBound_of_comparison _ (regularOpen X rs a) hne hj (hsec hf hu)
  · have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    have : GeometricallyIntegral X.hom :=
      Langlands.AlgebraicGeometry.geometricallyIntegral_of_smooth_geometricallyConnected _
    let p : (family X (Over.mk t)).left ⟶ Spec (.of Ω) := projection X (Over.mk t)
    have : IsIntegral (family X (Over.mk t)).left :=
      GeometricallyIntegral.isIntegral_of_subsingleton p
    obtain ⟨_, _, _, _⟩ := toralTwistCover k R β hg X.hom τ α B
    have : IsFinite (π).left := twistedMap_finite E.cover_equivariant D
    have : Flat (π).left := twistedMap_flat E.cover_equivariant D
    have : Surjective (π).left := twistedMap_surjective E.cover_equivariant D
    have : Etale ((π).left ∣_ rs) := E.twistedCover_etale D
    have hx' : regularAt X rs a x = ⊤ := by
      apply top_unique
      intro y _
      have hy : y = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := ↥(Spec (.of Ω))) y _
      rw [hy]
      exact hx
    exact v.field_injective hex x hx'

/-- A framed model on a pointed component with finite unramified fixed torus. -/
def rigidifiedOfComponent (prem : UnframedPicardPremise.{u})
    {I' : Type d} [Fintype I'] [Fintype L.2] (b : Module.Basis I' ℤ N)
    (hf : IsFinite (fixedTorus Ω b ((cameralRepresentation α).comp L.2.subtype)).X.hom)
    (hu : FormallyUnramified (fixedTorus Ω b ((cameralRepresentation α).comp L.2.subtype)).X.hom) :
    RigidifiedRepresentation X
      (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) a x := by
  have hsec := sectionBound_of_component β hg E W s hs (Jc := Jc) e he h D A ht x hx b hf hu
  exact rigidifiedOfSections prem hsec.2 hsec.1

/-- Vanishing invariant cocharacters and invertible stabilizer order suffice. -/
def rigidifiedOfVanishing (prem : UnframedPicardPremise.{u})
    (hv : letI := latticeAction (cameralRepresentation α); VanishingInvariants N L)
    (hn : IsUnit (Nat.card L.2 : Ω)) :
    RigidifiedRepresentation X
      (h.commGroup (scalarTwist σ D) (scalarTwist (.ofGm E.baseAction) D)) a x := by
  have : Finite (SemidirectProduct R.weylGroup Θ (weylAction α)) :=
    Finite.of_equiv (R.weylGroup × Θ) SemidirectProduct.equivProd.symm
  letI := Fintype.ofFinite L.2
  let b := Module.Free.chooseBasis ℤ N
  have hf := (coinvariantFiniteness.{_, u, 0} _ N (cameralRepresentation α) L.2).1.mpr hv
  rw [Nat.card_eq_fintype_card] at hn
  obtain ⟨htf, htu⟩ := (fixedTorusCoinvariants Ω b ((cameralRepresentation α).comp L.2.subtype) hf).2 hn
  exact rigidifiedOfComponent β hg E W s hs (Jc := Jc) e he h D A ht x hx prem b htf htu

end Langlands.Ngo.Hitchin
