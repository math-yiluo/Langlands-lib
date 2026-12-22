import Langlands.Ngo.Nonstandard.PairedImages
import Langlands.Ngo.Hitchin.AnisotropicOpen
import Langlands.Ngo.Hitchin.NeutralReductionProof

/-! # The anisotropic locus for paired groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard
open Hitchin
universe u v i j y z

variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/-- A neutral subgroup on the curve and the component calculation for its torsors. -/
def HasNeutralCoinvariants (Y : Over (Spec (.of k))) (J : CommGroupScheme Y.left)
    (C : Type*) [AddCommGroup C] : Prop :=
  ∃ (_ : IsAffineHom J.X.hom) (_ : Smooth J.X.hom)
    (N : CommGroupScheme Y.left) (i : N ⟶ J) (_ : NeutralInclusion i),
    ∀ [IsAffineHom N.X.hom], Nonempty (picardComponents Y N ≃+ C)

theorem HasNeutralCoinvariants.finite_iff [IsAlgClosed k]
    {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
    [IrreducibleSpace Y.left] [NoetherianSpace Y.left]
    {J : CommGroupScheme Y.left} {C : Type*} [AddCommGroup C]
    (h : HasNeutralCoinvariants Y J C) : Anisotropic Y J ↔ Finite C := by
  obtain ⟨ha, hs, N, i, hi, he⟩ := h
  have := hi.affine
  obtain ⟨e⟩ := he
  exact (hi.anisotropic_iff neutralReductionStatement).symm.trans (Equiv.finite_iff e.toEquiv)

/-- The single-group input of §4.10.3. Use the generic point of the
geometric curve fibre with the specialization of the given parameter. -/
def HasNeutralMonodromy {A : BasedDatum.{i,u,y}} {G : Type v} [Group G]
    {ρ : EtaleRightTorsor X.left G} {a : G →* A.datum.Aut} {M : ToralTwist X.hom ρ a}
    {δ : ToralDilation k A.datum} (L : M.Dilation δ) (W : M.Weyl) (D : LineBundle X.left)
    {S : Over (Spec (.of k))} (J : CommGroupScheme (L.twistedBase D).left)
    (c : Parameter X (L.twistedBase D) S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] (κ : Spec (.of K) ⟶ Spec (.of k))
    (s : Over.mk κ ⟶ S) (p : (family X (Over.mk κ)).left), IsGenericPoint p Set.univ →
    ∀ H, IsMonodromyAt (A := A) L W D ((Over.pullback X.hom).map s ≫ c) p H →
      HasNeutralCoinvariants (testCurve X S (Over.mk s.left))
        (testCentralizer X J c (Over.mk s.left))
        (Representation.Coinvariants ((cameralRepresentation a).comp H.subtype))

variable [Smooth X.hom] [IsProper X.hom] [GeometricallyConnected X.hom]

omit [IsProper X.hom] in
private theorem irreducible {K : Type u} [Field K] (κ : Spec (.of K) ⟶ Spec (.of k)) :
    IrreducibleSpace (family X (Over.mk κ)).left := by
  have : ConnectedSpace (family X (Over.mk κ)).left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (pullback.fst κ X.hom)
  exact Langlands.AlgebraicGeometry.irreducibleSpace_of_smooth_connected (pullback.fst κ X.hom)

private theorem finite_components_iff {S : Over (Spec (.of k))} {B : Over X.left}
    {J : CommGroupScheme B.left} {c : Parameter X B S} {K : Type u} [Field K] [IsAlgClosed K]
    {s : Spec (.of K) ⟶ S.left} {C : Type*} [AddCommGroup C]
    (h : HasNeutralCoinvariants (testCurve X S (Over.mk s))
        (testCentralizer X J c (Over.mk s)) C) :
    Finite (componentsAt X J c s) ↔ Finite C := by
  let Y : Over (Spec (.of K)) := testCurve X S (Over.mk s)
  have : Smooth Y.hom := inferInstanceAs (Smooth (pullback.fst (s ≫ S.hom) X.hom))
  have : IsProper Y.hom := inferInstanceAs (IsProper (pullback.fst (s ≫ S.hom) X.hom))
  have : IrreducibleSpace Y.left := irreducible (X := X) (s ≫ S.hom)
  have : AlgebraicGeometry.IsNoetherian Y.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian Y.hom
      __ := QuasiCompact.compactSpace_of_compactSpace Y.hom }
  exact h.finite_iff

namespace PairedCoefficients
attribute [local instance] group
variable (P : PairedCoefficients.{u,v,i,j,y,z} X) [Finite P.G] (W : P.M.Weyl) (V : P.N.Weyl)
  (D : LineBundle X.left) {A B : Over (Spec (.of k))}
  (e : (schemeYoneda _).obj A ≅ base X (P.L.twistedBase D))
  (f : (schemeYoneda _).obj B ≅ base X (P.R.twistedBase D))
  (J : CommGroupScheme (P.L.twistedBase D).left) (J' : CommGroupScheme (P.R.twistedBase D).left)
  (h : HasNeutralMonodromy (A := P.A) P.L W D J
    (regularParameter X (P.L.twistedRegular D) (evaluation X e)))
  (h' : HasNeutralMonodromy (A := P.B) P.R V D J'
    (regularParameter X (P.R.twistedRegular D) (evaluation X f)))
include h h'

/-- Anisotropy agrees at every geometric parameter. -/
theorem components_finite_iff {K : Type u} [Field K] [IsAlgClosed K]
    (s : Spec (.of K) ⟶ (regularBase X (P.L.twistedRegular D) (evaluation X e)).left) :
    Finite (componentsAt X J (regularParameter X (P.L.twistedRegular D) (evaluation X e)) s) ↔
    Finite (componentsAt X J' (regularParameter X (P.R.twistedRegular D) (evaluation X f))
      (s ≫ (P.regularIso D e f).hom.left)) := by
  let S := regularBase X (P.L.twistedRegular D) (evaluation X e)
  let κ := s ≫ S.hom
  let z : Over.mk κ ⟶ S := Over.homMk s rfl
  let T := family X (Over.mk κ)
  have : IrreducibleSpace T.left := irreducible (X := X) κ
  let p := genericPoint T.left
  let c := (Over.pullback X.hom).map z ≫
    regularParameter X (P.L.twistedRegular D) (evaluation X e)
  have hreg : genericallyRegular X (P.L.twistedRegular D) c = ⊤ := by
    rw [genericallyRegular_pullback, genericallyRegular_regularParameter]
    rfl
  have hmem : IsLocalRing.closedPoint K ∈ genericallyRegular X (P.L.twistedRegular D) c := by
    rw [hreg]
    exact trivial
  obtain ⟨q, hq, _⟩ := (mem_genericallyRegular X _ c _).mp hmem
  have hp : c.left p ∈ P.L.twistedRegular D :=
    (genericPoint_specializes q).mem_open (regularOpen X (P.L.twistedRegular D) c).isOpen hq
  obtain ⟨H, H', hH, hH', _, hfin⟩ := P.pairedImagesAt W V D c p hp
  have hleft := h K κ z p (genericPoint_spec _) H hH
  have hright := h' K κ (z ≫ (P.regularIso D e f).hom) p (genericPoint_spec _) H' (by
    rw [Functor.map_comp, Category.assoc, P.regularIso_parameter, ← Category.assoc]
    exact hH')
  exact (finite_components_iff hleft).trans (hfin.trans (finite_components_iff hright).symm)

variable {U : (regularBase X (P.L.twistedRegular D) (evaluation X e)).left.Opens}
  {U' : (regularBase X (P.R.twistedRegular D) (evaluation X f)).left.Opens}

/-- Openness on either side gives the anisotropic open on the other side. -/
theorem anisotropic_preimage_iff :
    IsAnisotropicOpen X J (regularParameter X (P.L.twistedRegular D) (evaluation X e))
        ((P.regularIso D e f).hom.left ⁻¹ᵁ U') ↔
    IsAnisotropicOpen X J' (regularParameter X (P.R.twistedRegular D) (evaluation X f)) U' := by
  let i := P.regularIso D e f
  constructor
  · intro hu K _ _ s
    let t := s ≫ i.inv.left
    have ht : t ≫ i.hom.left = s := by
      rw [show t = s ≫ i.inv.left from rfl, Category.assoc, ← Over.comp_left, i.inv_hom_id]
      exact Category.comp_id _
    have H := (hu K t).trans (P.components_finite_iff W V D e f J J' h h' t)
    change (t ≫ i.hom.left) (IsLocalRing.closedPoint K) ∈ U' ↔
      Finite (componentsAt X J' (regularParameter X (P.R.twistedRegular D) (evaluation X f))
        (t ≫ i.hom.left)) at H
    rw [ht] at H
    exact H
  · intro hu K _ _ s
    exact (hu K (s ≫ i.hom.left)).trans (P.components_finite_iff W V D e f J J' h h' s).symm

variable (hU : IsAnisotropicOpen X J (regularParameter X (P.L.twistedRegular D) (evaluation X e)) U)
  (hU' : IsAnisotropicOpen X J' (regularParameter X (P.R.twistedRegular D) (evaluation X f)) U')
include hU hU'

theorem anisotropic_preimage : (P.regularIso D e f).hom.left ⁻¹ᵁ U' = U := by
  apply SetLike.ext
  intro y
  let Y := (regularBase X (P.L.twistedRegular D) (evaluation X e)).left
  let K := AlgebraicClosure (Y.residueField y)
  let s := Spec.map (CommRingCat.ofHom (algebraMap (Y.residueField y) K)) ≫
    Y.fromSpecResidueField y
  have hs : s (IsLocalRing.closedPoint K) = y := Scheme.fromSpecResidueField_apply y _
  have hu := (P.anisotropic_preimage_iff W V D e f J J' h h').mpr hU'
  exact hs ▸ (hu K s).trans (hU K s).symm

/-- The anisotropic parameter scheme over the ground field. -/
abbrev anisotropicBase {S : Over (Spec (.of k))} (T : S.left.Opens) : Over (Spec (.of k)) :=
  Over.mk (T.ι ≫ S.hom)

/-- Inclusion in the regular base. -/
abbrev anisotropicInclusion {S : Over (Spec (.of k))} (T : S.left.Opens) :
    anisotropicBase (S := S) T ⟶ S := Over.homMk T.ι rfl

/-- Restriction of the regular comparison over the original field. -/
def anisotropicIso :
    anisotropicBase (S := regularBase X (P.L.twistedRegular D) (evaluation X e)) U ≅
    anisotropicBase (S := regularBase X (P.R.twistedRegular D) (evaluation X f)) U' := by
  let Y := (regularBase X (P.L.twistedRegular D) (evaluation X e)).left
  let i := P.regularIso D e f
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  let eq := P.anisotropic_preimage W V D e f J J' h h' hU hU'
  let j := asIso (i.hom.left ∣_ U')
  refine Over.isoMk (Y.isoOfEq eq.symm ≪≫ j) ?_
  change ((Y.isoOfEq eq.symm).hom ≫ (i.hom.left ∣_ U')) ≫ U'.ι ≫ _ = _
  rw [Category.assoc, morphismRestrict_ι_assoc, i.hom.w]
  exact Y.isoOfEq_hom_ι_assoc _ _

theorem anisotropicIso_inclusion : (P.anisotropicIso W V D e f J J' h h' hU hU').hom ≫
    anisotropicInclusion (S := regularBase X (P.R.twistedRegular D) (evaluation X f)) U' =
    anisotropicInclusion U ≫ (P.regularIso D e f).hom := by
  let Y := (regularBase X (P.L.twistedRegular D) (evaluation X e)).left
  let eq := P.anisotropic_preimage W V D e f J J' h h' hU hU'
  apply Over.OverMorphism.ext
  change ((Y.isoOfEq eq.symm).hom ≫ ((P.regularIso D e f).hom.left ∣_ U')) ≫ U'.ι = _
  rw [Category.assoc, morphismRestrict_ι]
  exact Y.isoOfEq_hom_ι_assoc _ _

theorem anisotropicIso_parameter :
    (Over.pullback X.hom).map (P.anisotropicIso W V D e f J J' h h' hU hU').hom ≫
      (Over.pullback X.hom).map (anisotropicInclusion U') ≫
        regularParameter X (P.R.twistedRegular D) (evaluation X f) =
    (Over.pullback X.hom).map (anisotropicInclusion U) ≫
      regularParameter X (P.L.twistedRegular D) (evaluation X e) ≫ (P.coeffIso D).hom := by
  rw [← Category.assoc, ← Functor.map_comp, P.anisotropicIso_inclusion W V D e f J J' h h' hU hU',
    Functor.map_comp, Category.assoc, P.regularIso_parameter]

end PairedCoefficients
end Langlands.Ngo.Nonstandard
