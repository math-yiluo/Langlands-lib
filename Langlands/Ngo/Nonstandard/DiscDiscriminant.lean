import Langlands.Ngo.Nonstandard.DiscJetRank
import Langlands.Ngo.ToralDiscriminantProof
import Langlands.Ngo.Hitchin.LineFrameDegree

/-! # A reduced equation for contact with the cameral discriminant -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme
open CommRingCat (ofHom)
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Nonstandard
open Hitchin DeltaCodimension

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω] {X : Over (Spec (.of k))}
    {t : Spec (.of K) ⟶ Spec (.of k)} {σ : Spec (.of Ω) ⟶ Spec (.of k)}
    {I J : Type u} {d : FormalDisc X t}

namespace MovingJet
variable {C : Over X.left} (a : DiscTrivialization C d J) (r : I ≃ J)

/-- Use the same disc and change only the names of the variables. -/
def reindex : DiscTrivialization C d I where
  iso := a.iso ≪≫
    { hom := Spec.map (ofHom (MvPolynomial.rename r : MvPolynomial I (PowerSeries K) →ₐ[PowerSeries K]
        MvPolynomial J (PowerSeries K)).toRingHom)
      inv := Spec.map (ofHom (MvPolynomial.rename r.symm : MvPolynomial J (PowerSeries K) →ₐ[PowerSeries K]
        MvPolynomial I (PowerSeries K)).toRingHom)
      hom_inv_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext i <;> simp
      inv_hom_id := by
        rw [← Spec.map_comp, ← Spec.map_id]
        congr 1
        ext i <;> simp }
  «over» := by
    rw [Iso.trans_hom, Category.assoc, ← Spec.map_comp, ← a.over]
    congr 2
    ext x : 2
    exact MvPolynomial.rename_C r x

theorem localArc_reindex (φ : K →+* Ω) (hσ : Spec.map (ofHom φ) ≫ t = σ)
    (p : Parameter X C (Over.mk σ)) (i : I) :
    localArc φ d hσ (reindex a r) p i = localArc φ d hσ a p (r i) := by
  unfold localArc reindex
  rw [Iso.trans_hom, ← Category.assoc, Spec.preimage_comp, Spec.preimage_map]
  simp

end MovingJet

namespace CameralChartData
attribute [local instance] affine finiteI characters cocharacters freeM finiteM freeN finiteN red
  group finiteΘ finiteP etale onto finite_weylGroup

variable (H : CameralChartData.{u,v,w,z} X) {D : LineBundle X.left} (d : FormalDisc X t)
    (e : LineFrame D (Over.mk d.toCurve))

/-- Evaluate the global discriminant section on an extended formal disc. -/
def discDiscriminant (φ : K →+* Ω) (hσ : Spec.map (ofHom φ) ≫ t = σ)
    (p : Parameter X (H.E.twistedBase D) (Over.mk σ)) : PowerSeries Ω :=
  (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom ((discriminantSection H.E p).value
    (Over.homMk (d.extend φ hσ) (pullback.lift_snd _ _ _)) (e.restrict (discMap d φ)))

theorem discDiscriminant_eq (s : H.τ.F.obj (op (Over.mk d.toCurve)))
    (φ : K →+* Ω) (hσ : Spec.map (ofHom φ) ≫ t = σ)
    (p : Parameter X (H.E.twistedBase D) (Over.mk σ)) :
    H.discDiscriminant d e φ hσ p =
      (Spec.preimage ((H.E.baseCoords (e.restrict (discMap d φ)) (H.τ.F.map (discMap d φ).op s)
        (discPoint d φ hσ p)).left ≫ pullback.fst _ _)).hom (rootDiscriminant k H.R) := by
  let r := e.restrict (discMap d φ)
  let s' := H.τ.F.map (discMap d φ).op s
  let q := discPoint d φ hσ p
  let y := H.E.baseCoords r s' q
  let u := y.left ≫ pullback.fst (toralBase k H.R).hom X.hom
  have hy : H.U.base.chart s' y = (scalarTwist (.ofGm H.E.baseAction) D).chart r q :=
    Equiv.apply_symm_apply _ _
  have hf : (H.U.base.chart s' y).left ≫ H.U.discriminant.left =
      y.left ≫ ((Over.pullback X.hom).map (discriminantMap k H.R)).left :=
    congrArg CommaMorphism.left (H.U.discriminant_chart s' y)
  have hu : (H.U.base.chart s' y).left ≫ H.U.discriminant.left ≫ pullback.fst _ _ =
      u ≫ (discriminantMap k H.R).left := by
    rw [← Category.assoc (H.U.base.chart s' y).left, hf, Category.assoc y.left]
    change y.left ≫ pullback.lift _ _ _ ≫ pullback.fst _ _ = _
    rw [pullback.lift_fst]
    exact (Category.assoc y.left _ _).symm
  change (Scheme.ΓSpecIso (.of (PowerSeries Ω))).hom
    (H.U.value ((scalarTwist (.ofGm H.E.baseAction) D).chart r q)) = _
  rw [← hy, ToralTwist.value, hu]
  let f := ofHom (Polynomial.aeval (R := k) (rootDiscriminant k H.R)).toRingHom ≫ Spec.preimage u
  have he : u ≫ (discriminantMap k H.R).left = Spec.map f := by
    unfold f
    rw [Spec.map_comp, Spec.map_preimage]
    rfl
  have hl {A B : CommRingCat.{u}} (m : A ⟶ B) (z : A) :
      (Spec.map m).appTop ((Scheme.ΓSpecIso A).inv z) = (Scheme.ΓSpecIso B).inv (m z) :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality m) z).symm
  erw [he, hl f, Iso.inv_hom_id_apply]
  change (Spec.preimage u).hom (Polynomial.aeval (rootDiscriminant k H.R)
    (Polynomial.X : Polynomial k)) = _
  rw [Polynomial.aeval_X]

/-- The same polynomial computes the discriminant after every extension
of the field of the disc, in any indexing of the correct size. -/
theorem discriminantChart [IsAlgClosed K] (r : I ≃ Fin (Module.finrank ℤ H.M)) :
    ∃ (a : DiscTrivialization (H.E.twistedBase D) d I) (f : MvPolynomial I K),
      Squarefree f ∧ ∀ {Ω : Type u} [Field Ω] (φ : K →+* Ω) {σ : Spec (.of Ω) ⟶ Spec (.of k)}
        (hσ : Spec.map (ofHom φ) ≫ t = σ) (p : Parameter X (H.E.twistedBase D) (Over.mk σ)),
        MovingJet.onArc φ (localArc φ d hσ a p) f = H.discDiscriminant d e φ hσ p := by
  obtain ⟨s⟩ := DiscCover.torsorFrame d.toCurve H.τ
  have hc : GoodCharacteristic K (H.pin.base.map H.i) := by
    let := (Spec.preimage t).hom.toAlgebra
    rw [GoodCharacteristic, coxeterBound_map, ← Algebra.ringChar_eq k K]
    exact H.good
  obtain ⟨F⟩ := toralPolynomiality K H.I H.M H.N H.R (H.pin.base.map H.i) hc
  obtain ⟨hn, hr, _⟩ := Langlands.Ngo.toralDiscriminant K H.I H.M H.N H.R (H.pin.base.map H.i) hc
  have hsf := (isRadical_iff_span_singleton.mpr hr).squarefree (nonZeroDivisors.ne_zero hn)
  let g := (MvPolynomial.renameEquiv K r).trans F.equiv
  let a := MovingJet.reindex (ToralDisc.chart H.E d e s F) (r.trans Equiv.ulift.symm)
  refine ⟨a, g.symm (rootDiscriminant K H.R), ?_, ?_⟩
  · intro q hq
    have h := map_dvd g hq
    rw [map_mul, g.apply_symm_apply] at h
    simpa using (hsf _ h).map g.symm
  intro Ω _ φ σ hσ p
  let := φ.toAlgebra
  let := (Spec.preimage σ).hom.toAlgebra
  obtain ⟨b, hcoord, hb⟩ := ToralDisc.arc_compat H.E d e s φ hσ p F
  have hg : MvPolynomial.eval₂Hom (PowerSeries.C.comp φ) (localArc φ d hσ a p) =
      b.toRingHom.comp ((invariantScalarMap K Ω H.R).comp g.toRingEquiv.toRingHom) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [MvPolynomial.eval₂Hom_C]
      change PowerSeries.C (φ c) = b (invariantScalarMap K Ω H.R (g (algebraMap K _ c)))
      rw [g.commutes]
      have hsc : invariantScalarMap K Ω H.R (algebraMap K _ c) = algebraMap Ω _ (φ c) :=
        Subtype.ext (toralScalarMap_algebraMap K Ω H.M c)
      rw [hsc, b.commutes]
      rfl
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      change localArc φ d hσ a p i = b (invariantScalarMap K Ω H.R (g (MvPolynomial.X i)))
      simp only [a, g, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply,
        MovingJet.localArc_reindex, MvPolynomial.rename_X]
      exact hcoord (r i)
  unfold MovingJet.onArc
  rw [hg, H.discDiscriminant_eq d e s, ← hb, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map]
  change b (invariantScalarMap K Ω H.R (g (g.symm (rootDiscriminant K H.R)))) =
    b (invariantScalarMap k Ω H.R (rootDiscriminant k H.R))
  rw [g.apply_symm_apply, invariantScalarMap_discriminant, invariantScalarMap_discriminant]

end CameralChartData
end Langlands.Ngo.Nonstandard
