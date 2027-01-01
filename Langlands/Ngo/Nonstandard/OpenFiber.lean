import Langlands.Ngo.Nonstandard.TransverseFiber
import Langlands.Ngo.Nonstandard.PairedSimpleOpen
import Mathlib.AlgebraicGeometry.AffineSpace

/-! # Comparison over an open of the ambient affine space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard
open Counting Geometry.Perverse Support Hitchin Hitchin.JetFlat
universe u

variable {k : Type u} [Field k]

/-- A nonempty open immersion preserves geometric integrality over a field. -/
theorem geometricallyIntegral_open {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsOpenImmersion i]
    [Nonempty Z] (f : Y ⟶ sp k) [GeometricallyIntegral f] : GeometricallyIntegral (i ≫ f) := by
  rw [geometricallyIntegral_iff]
  intro K _ t W a b h
  have ht : Surjective t := ⟨fun _ => ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
  have ha : Surjective a := MorphismProperty.of_isPullback h.flip ht
  have : Nonempty W := ⟨(ha.surj (Nonempty.some inferInstance)).choose⟩
  have : IsIntegral (pullback f t) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback _ _)
  have he : (a ≫ i) ≫ f = b ≫ t := (Category.assoc _ _ _).trans h.w
  let g := pullback.lift (a ≫ i) b he
  have hg : IsPullback g a (pullback.fst f t) i := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f t).flip
    rw [show g ≫ pullback.snd f t = b from pullback.lift_snd _ _ _]
    exact h.flip
  have : IsOpenImmersion g := MorphismProperty.of_isPullback hg.flip inferInstance
  exact isIntegral_of_isOpenImmersion g

namespace parameterOpen
variable {A : Type u} [CommRing A] (s : sp A ⟶ sp k) (U : (sp A).Opens)
  {E : Type u} [Field E] [Algebra k E] (x : sp E ⟶ sp A)
  (h : x (IsLocalRing.closedPoint E) ∈ U) (p : x ≫ s = Spec.algebraMap k E)

private theorem in_range (h : x (IsLocalRing.closedPoint E) ∈ U) :
    Set.range x.base ⊆ Set.range U.ι.base := by
  rw [U.range_ι]
  rintro _ ⟨y, rfl⟩
  rw [Subsingleton.elim y (IsLocalRing.closedPoint E)]
  exact h

/-- Regard a rational parameter lying in the open as a point of the open. -/
def lift (h : x (IsLocalRing.closedPoint E) ∈ U) (p : x ≫ s = Spec.algebraMap k E) :
    (parameterOpen s U).hom.fieldPoints E := by
  refine ⟨IsOpenImmersion.lift U.ι x (in_range U x h), ?_⟩
  exact (IsOpenImmersion.lift_fac_assoc _ _ _ s).trans p

theorem lift_val : (lift s U x h p).val ≫ (parameterOpenInclusion s U).left = x :=
  IsOpenImmersion.lift_fac _ _ _

variable {F : Type u} [Field F] [Algebra k F] (σ : E ≃ₐ[k] F)

/-- Interpret the parameter in the given isomorphic field of definition. -/
def relabel (h : x (IsLocalRing.closedPoint E) ∈ U) (p : x ≫ s = Spec.algebraMap k E)
    (σ : E ≃ₐ[k] F) : (parameterOpen s U).hom.fieldPoints F := by
  refine ⟨Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ (lift s U x h p).val, ?_⟩
  rw [Category.assoc, (lift s U x h p).property, ← Spec.map_comp]
  congr 1
  ext a
  exact σ.commutes a

theorem relabel_val : (relabel s U x h p σ).val ≫ (parameterOpenInclusion s U).left =
    Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ x := by
  simp only [relabel, Category.assoc, lift_val]

variable {I : Type u} (O : (sp (MvPolynomial I k)).Opens)

/-- The comparison open with the structure morphism induced by the polynomial ring. -/
abbrev locus := parameterOpen (Spec.algebraMap k (MvPolynomial I k)) O
abbrev inclusion := parameterOpenInclusion (Spec.algebraMap k (MvPolynomial I k)) O

theorem integral (hne : (O : Set (sp (MvPolynomial I k))).Nonempty) :
    GeometricallyIntegral (locus O).hom := by
  have : Nonempty O.toScheme := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  change GeometricallyIntegral (O.ι ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C))
  rw [← AffineSpace.SpecIso_inv_over (n := I) (.of k), ← Category.assoc]
  exact geometricallyIntegral_open _ _

variable [Finite I]

theorem lft : LocallyOfFiniteType (locus O).hom := by
  have : LocallyOfFiniteType (Spec.algebraMap k (MvPolynomial I k)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  change LocallyOfFiniteType (O.ι ≫ Spec.algebraMap k (MvPolynomial I k))
  infer_instance

omit [Finite I] in
theorem sep : IsSeparated (locus O).hom := by
  change IsSeparated (O.ι ≫ Spec.algebraMap k (MvPolynomial I k))
  infer_instance

theorem qc : QuasiCompact (locus O).hom := by
  have : TopologicalSpace.NoetherianSpace (sp (MvPolynomial I k)) :=
    AlgebraicGeometry.IsNoetherian.noetherianSpace
  change QuasiCompact (O.ι ≫ Spec.algebraMap k (MvPolynomial I k))
  infer_instance

end parameterOpen

open parameterOpen
attribute [local instance] parameterOpen.lft parameterOpen.sep parameterOpen.qc
  TracePair.field TracePair.algebra TracePair.finite TracePair.prime TracePair.different
  CameralChartData.finiteI CameralChartData.characters CameralChartData.cocharacters
  CameralChartData.group

variable {G H : CommGroupScheme (sp k)} [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {X Y : Over (sp k)} (a : SchemeAction G.toGrp X) (b : SchemeAction H.toGrp Y)
  {B : Over (sp k)} [SmoothOfRelativeDimension 1 B.hom]
  (J J' : CameralChartData.{u,u,u,u} B) (r r' : ℕ)

/-- Membership suffices for the lift to the comparison open. Its geometric
integrality follows from that same membership. -/
theorem openFiberThreshold [Finite k] [IsProper B.hom] [GeometricallyConnected B.hom] :
    ∃ d : ℤ, ∀ D : LineBundle B.left, d ≤ Curve.degree B D →
      ∀ {I : Type u} [Finite I] (O : (sp (MvPolynomial I k)).Opens)
        (e : (schemeYoneda (sp k)).obj (aff k I) ≅ base B (J.E.twistedBase D))
        (e' : (schemeYoneda (sp k)).obj (aff k I) ≅ base B (J'.E.twistedBase D))
        {L : Type u} [Field L] [Algebra k L] (x : sp L ⟶ sp (MvPolynomial I k))
        (h : x (IsLocalRing.closedPoint L) ∈ O) (p : x ≫ (aff k I).hom = Spec.algebraMap k L)
        (T : TracePair k G H a b) (σ : L ≃ₐ[k] T.E),
        T.HasFiberModels J J' r r' D (locus O) e e' (inclusion O)
          (relabel (aff k I).hom O x h p σ) →
        ∃ y : sp T.E ⟶ (locus O).left,
          y ≫ (inclusion O).left = Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ x ∧
          T.IsParameterFiber J J' r r' D (locus O) y := by
  obtain ⟨d, hd⟩ := TracePair.parameterFiberThreshold (a := a) (b := b) J J' r r'
  refine ⟨d, ?_⟩
  intro D high I _ O e e' L _ _ x h p T σ models
  have : GeometricallyIntegral (locus O).hom := integral O ⟨_, h⟩
  have : Flat (inclusion O).left := inferInstanceAs (Flat O.ι)
  exact ⟨_, relabel_val _ O x h p σ,
    hd D high (locus O) e e' (inclusion O) T (relabel _ O x h p σ) models⟩

end Langlands.Ngo.Nonstandard
