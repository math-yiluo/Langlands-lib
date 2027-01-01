import Langlands.Ngo.Nonstandard.PairedBase
import Langlands.Ngo.Nonstandard.ToralDiscriminantProof
import Langlands.Ngo.Nonstandard.FramedSimple

/-! # Discriminant orders in paired frames -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v i j y z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard.PairedCoefficients
open Hitchin Hitchin.JetFlat
attribute [local instance] group

variable {k : Type u} [Field k] {X : Over (sp k)}
    (P : PairedCoefficients.{u,v,i,j,y,z} X)

/-- Multiplication by the scalar of the split discriminant comparison. -/
def scale (a : kˣ) : discriminantLine k ⟶ discriminantLine k :=
  (algSpec (CommRingCat.of k)).map
    (CommAlgCat.ofHom (Polynomial.aeval (R := k) (Polynomial.C (a : k) * Polynomial.X))).op

private theorem split_square {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (c : toralInvariants k B.datum ≃ₐ[k] toralInvariants k A.datum)
    (a : kˣ) (hc : c (rootDiscriminant k B.datum) = (a : k) • rootDiscriminant k A.datum) :
    (characteristicIso A B c).hom ≫ discriminantMap k B.datum =
      discriminantMap k A.datum ≫ scale a := by
  have he : c.toAlgHom.comp (Polynomial.aeval (R := k) (rootDiscriminant k B.datum)) =
      (Polynomial.aeval (R := k) (rootDiscriminant k A.datum)).comp
        (Polynomial.aeval (R := k) (Polynomial.C (a : k) * Polynomial.X)) := by
    ext
    simp [hc, Algebra.smul_def]
  refine Eq.trans ((algSpec (CommRingCat.of k)).map_comp
    (CommAlgCat.ofHom c.toAlgHom).op
    (CommAlgCat.ofHom (Polynomial.aeval (R := k) (rootDiscriminant k B.datum))).op).symm ?_
  refine Eq.trans ?_ ((algSpec (CommRingCat.of k)).map_comp
    (CommAlgCat.ofHom (Polynomial.aeval (R := k) (rootDiscriminant k A.datum))).op
    (CommAlgCat.ofHom (Polynomial.aeval (R := k) (Polynomial.C (a : k) * Polynomial.X))).op)
  exact congrArg (fun φ : Polynomial k →ₐ[k] toralInvariants k A.datum =>
    (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom φ).op) he

private theorem empty_discriminant (A : BasedDatum.{i,u,y}) (h : IsEmpty A.I) :
    rootDiscriminant k A.datum = 1 := by
  let := Fintype.ofFinite A.I
  apply Subtype.ext
  rw [rootDiscriminant_val]
  simp

/-- The same scalar works in every frame of the outer torsor. -/
theorem discriminant_square : ∃ a : kˣ, P.h.hom ≫ P.N.discriminant =
    P.M.discriminant ≫ (Over.pullback X.hom).map (scale a) := by
  obtain ⟨t, c, ht, hc, _, hh⟩ := P.paired
  obtain ⟨h₁, h₂, h₂'⟩ := pairedUnits P.ψ k k P.good
  obtain ⟨a, ha⟩ : ∃ a : kˣ, c (rootDiscriminant k P.B.datum) =
      (a : k) • rootDiscriminant k P.A.datum := by
    rcases h₂' with htwo | ⟨hA, hB⟩
    · exact toralDiscriminant P.ψ k htwo h₁ h₂ t c ht hc
    · exact ⟨1, by rw [empty_discriminant _ hB, empty_discriminant _ hA, map_one,
        Units.val_one, one_smul]⟩
  let U := (Over.pullback X.hom).obj (discriminantLine k)
  let E := TwistedSpace.unchanged P.ρ U
  refine ⟨a, TwistedSpace.IsTwistOf.unique (hh.comp (E := E) (q' := P.N.discriminant)
    (p' := (Over.pullback X.hom).map (discriminantMap k P.B.datum)) P.N.discriminant_chart) ?_⟩
  rw [← Functor.map_comp, split_square c a ha, Functor.map_comp]
  exact TwistedSpace.IsTwistOf.comp (B := P.M.base) (C := E) (E := E)
    (q := P.M.discriminant) (q' := (Over.pullback X.hom).map (scale a))
    (p := (Over.pullback X.hom).map (discriminantMap k P.A.datum))
    (p' := (Over.pullback X.hom).map (scale a)) P.M.discriminant_chart (by intro T s x; rfl)

private theorem scale_pull (a : kˣ) :
    (scale a).left.appTop ((Scheme.ΓSpecIso (.of (Polynomial k))).inv Polynomial.X) =
      (Scheme.ΓSpecIso (.of (Polynomial k))).inv (Polynomial.C (a : k) * Polynomial.X) := by
  let g := Polynomial.aeval (R := k) (Polynomial.C (a : k) * Polynomial.X)
  have he := (ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g.toRingHom)) Polynomial.X).symm
  change _ = (Scheme.ΓSpecIso (.of (Polynomial k))).inv (g Polynomial.X) at he
  rwa [show g Polynomial.X = _ from Polynomial.aeval_X _] at he

/-- On every test scheme, the discriminants are associated. -/
theorem value_unit {T : Over X.left} (x : T ⟶ P.M.base.bundle) :
    ∃ a : Γ(T.left, ⊤), IsUnit a ∧ P.N.value (x ≫ P.h.hom) = a * P.M.value x := by
  obtain ⟨a, ha⟩ := P.discriminant_square
  let g := x.left ≫ P.M.discriminant.left ≫ pullback.fst (discriminantLine k).hom X.hom
  let φ := (Scheme.ΓSpecIso (.of (Polynomial k))).inv
  have he : (x ≫ P.h.hom).left ≫ P.N.discriminant.left ≫ pullback.fst _ _ = g ≫ (scale a).left := by
    have h' := congrArg Over.Hom.left ha
    rw [Over.comp_left, Over.comp_left] at h'
    unfold g
    rw [Over.comp_left, Category.assoc, ← Category.assoc P.h.hom.left, h', Category.assoc,
      show ((Over.pullback X.hom).map (scale a)).left ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (scale a).left from pullback.lift_fst _ _ _, Category.assoc, Category.assoc]
  refine ⟨g.appTop (φ (Polynomial.C (a : k))),
    ((a.isUnit.map Polynomial.C).map φ.hom).map g.appTop.hom, ?_⟩
  rw [ToralTwist.value, he]
  change g.appTop ((scale a).left.appTop _) = _
  rw [scale_pull, map_mul, map_mul]
  rfl

variable {D : LineBundle X.left} {Ω : Type u} [Field Ω] {t : sp Ω ⟶ sp k}

/-- In a line frame the two local equations differ by a unit, over any test. -/
theorem framed_unit {V : Over X.left} (x : V ⟶ P.L.twistedBase D) (r : LineFrame D V) :
    ∃ a : Γ(V.left, ⊤), IsUnit a ∧
      P.N.value ((scalarTwist (.ofGm P.R.baseAction) D).chart r (x ≫ (P.coeffIso D).hom)) =
        a * P.M.value ((scalarTwist (.ofGm P.L.baseAction) D).chart r x) := by
  unfold coeffIso Dilation.Equivariant.mapIso
  dsimp only
  erw [Dilation.Equivariant.map_chart P.equivariant.2 (scalarTwist _ D) (scalarTwist _ D) r x]
  exact P.value_unit _

theorem section_unit (p : Parameter X (P.L.twistedBase D) (Over.mk t))
    {V : Over X.left} (f : V ⟶ family X (Over.mk t)) (r : LineFrame D V) :
    ∃ a : Γ(V.left, ⊤), IsUnit a ∧
      (discriminantSection P.R (p ≫ (P.coeffIso D).hom)).value f r =
        a * (discriminantSection P.L p).value f r := by
  simp only [discriminantSection, ← Category.assoc]
  exact P.framed_unit (f ≫ p) r

/-- The pullback to an arbitrary arc has the same order on both sides,
including infinite order for the zero series. -/
theorem arc_order (p : Parameter X (P.L.twistedBase D) (Over.mk t))
    {F : Type u} [Field F] {f : sp (PowerSeries F) ⟶ X.left}
    (j : Over.mk f ⟶ family X (Over.mk t)) (r : LineFrame D (Over.mk f)) :
    ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom
      ((discriminantSection P.R (p ≫ (P.coeffIso D).hom)).value j r)).order =
    ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom
      ((discriminantSection P.L p).value j r)).order := by
  obtain ⟨a, ha, he⟩ := P.section_unit p j r
  have hu : IsUnit ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom a) :=
    ha.map (Scheme.ΓSpecIso (.of (PowerSeries F))).hom.hom
  rw [he, map_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu, zero_add]

theorem series_order (p : Parameter X (P.L.twistedBase D) (Over.mk t))
    (d : FormalDisc X t) (r : LineFrame D (Over.mk d.toCurve)) :
    ((discriminantSection P.R (p ≫ (P.coeffIso D).hom)).series d r).order =
      ((discriminantSection P.L p).series d r).order :=
  P.arc_order p (Over.homMk d.map rfl) r

open FramedSimple

theorem hasArc_iff (p : Parameter X (P.L.twistedBase D) (Over.mk t))
    {F : Type u} [Field F] (x : sp F ⟶ (family X (Over.mk t)).left) :
    HasArc (discriminantSection P.R (p ≫ (P.coeffIso D).hom)) (projection X _) x ↔
    HasArc (discriminantSection P.L p) (projection X _) x := by
  unfold HasArc equation
  simp only [P.arc_order]

/-- On a smooth curve the simple loci agree as opens on the entire fibre. -/
theorem simple_locus_eq [Smooth X.hom] (p : Parameter X (P.L.twistedBase D) (Over.mk t)) :
    locus (discriminantSection P.R (p ≫ (P.coeffIso D).hom)) (projection X _) =
    locus (discriminantSection P.L p) (projection X _) := by
  ext y
  let Y := (family X (Over.mk t)).left
  let x := Y.fromSpecResidueField y
  have hx : x (IsLocalRing.closedPoint (Y.residueField y)) = y :=
    Scheme.fromSpecResidueField_apply y _
  rw [← hx]
  exact (mem_locus _ (projection X (Over.mk t)) x).trans
    ((P.hasArc_iff p x).trans (mem_locus _ (projection X (Over.mk t)) x).symm)

end Langlands.Ngo.Nonstandard.PairedCoefficients
