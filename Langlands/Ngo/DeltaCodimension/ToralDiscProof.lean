import Langlands.Ngo.DeltaCodimension.ToralDiscScalar

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.AlgebraicGeometry.Picard
open CommRingCat (ofHom)

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open Hitchin

namespace ToralDisc

variable {k K Ω : Type u} [Field k] [Field K] [Field Ω]
  {X : Over (Spec (.of k))} {t : Spec (.of K) ⟶ Spec (.of k)}
  {ι : Type v} [Finite ι] {M : Type u} {M' : Type z} [AddCommGroup M] [AddCommGroup M']
  {P : RootDatum ι M M'} {Θ : Type w} [Group Θ]
  {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut} {B : ToralTwist X.hom ρ act}
  {δ : ToralDilation k P} (E : B.Dilation δ) {D : LineBundle X.left}

section Frames

variable {Z : Over X.left} (e : LineFrame D Z) (s : ρ.F.obj (op Z))

def frames : (Over.pullback Z.hom).obj (E.twistedBase D) ≅
    (Over.pullback Z.hom).obj ((Over.pullback X.hom).obj (toralBase k P)) :=
  (scalarTwist (.ofGm E.baseAction) D).chartIso e ≪≫ (B.base.chartIso s).symm

set_option maxHeartbeats 800000 in
theorem frames_apply {S : Over Z.left} (x : (Over.map Z.hom).obj S ⟶ E.twistedBase D) :
    (Over.mapPullbackAdj Z.hom).homEquiv S _ x ≫ (frames E e s).hom =
      (Over.mapPullbackAdj Z.hom).homEquiv S _
        (E.baseCoords (e.restrict (testProjection Z S)) (ρ.F.map (testProjection Z S).op s) x) := by
  simp only [frames, Iso.trans_hom, Iso.symm_hom, ← Category.assoc]
  rw [LineTwist.chartIso_apply, Equiv.symm_apply_apply]
  apply (cancel_mono (B.base.chartIso s).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, TwistedSpace.chartIso_apply]
  let r := B.base.chart (ρ.F.map (testProjection Z S).op s)
  let y := (scalarTwist (.ofGm E.baseAction) D).chart (e.restrict (testProjection Z S)) x
  let h := (Over.mapPullbackAdj Z.hom).homEquiv S ((Over.pullback X.hom).obj (toralBase k P))
  change _ = (Over.mapPullbackAdj Z.hom).homEquiv S _ (r (h.symm (h (r.symm y))))
  rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end Frames

section Chart

variable (d : FormalDisc X t) (e : LineFrame D (Over.mk d.toCurve))
  (s : ρ.F.obj (op (Over.mk d.toCurve)))

theorem disc_over : d.toCurve ≫ X.hom = Spec.map (ofHom (PowerSeries.C (R := K))) ≫ t := by
  have h : (family X (Over.mk t)).hom ≫ X.hom = projection X (Over.mk t) ≫ t :=
    pullback.condition.symm
  rw [FormalDisc.toCurve, Category.assoc, h, ← Category.assoc, d.over]

theorem frame_square : IsPullback
    ((frames E e s).hom.left ≫ pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd (E.twistedBase D).hom d.toCurve)
    (toralBase k P).hom (d.toCurve ≫ X.hom) := by
  have h := (IsPullback.of_hasPullback (pullback.snd (toralBase k P).hom X.hom) d.toCurve).paste_horiz
    (IsPullback.of_hasPullback (toralBase k P).hom X.hom)
  apply h.of_iso' ((Over.forget _).mapIso (frames E e s)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simp
  · rw [Iso.refl_hom, Category.comp_id]
    exact Over.w (frames E e s).hom
  · simp
  · simp

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Finite P.weylGroup] (F : ToralGenerators K P)

omit [Finite ι] in
theorem polynomial_square :
    letI := (Spec.preimage t).hom.toAlgebra
    IsPullback (Spec.map (ofHom (coords F)) ≫ Spec.map (ofHom (invariantScalarMap k K P)))
      (Spec.map (ofHom (MvPolynomial.C (σ := Index M) (R := PowerSeries K))))
      (toralBase k P).hom (d.toCurve ≫ X.hom) := by
  let := (Spec.preimage t).hom.toAlgebra
  have h := (coords_square F).paste_horiz (base_square k K P)
  have ht : Spec.map (ofHom (algebraMap k K)) = t := Spec.map_preimage t
  rw [ht] at h
  rw [disc_over]
  exact h

def chart : DiscTrivialization (E.twistedBase D) d (Index M) where
  iso := (frame_square E d e s).isoIsPullback _ _ (polynomial_square d F)
  «over» := (frame_square E d e s).isoIsPullback_hom_snd _ _ (polynomial_square d F)

theorem chart_fst :
    letI := (Spec.preimage t).hom.toAlgebra
    (chart E d e s F).iso.hom ≫ Spec.map (ofHom (coords F)) ≫
        Spec.map (ofHom (invariantScalarMap k K P)) =
      (frames E e s).hom.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ :=
  (frame_square E d e s).isoIsPullback_hom_fst _ _ (polynomial_square d F)

end Chart

section Eval

variable (d : FormalDisc X t) (e : LineFrame D (Over.mk d.toCurve))
  (s : ρ.F.obj (op (Over.mk d.toCurve))) (φ : K →+* Ω)
  {σ : Spec (.of Ω) ⟶ Spec (.of k)} (hσ : Spec.map (ofHom φ) ≫ t = σ)
  (p : Parameter X (E.twistedBase D) (Over.mk σ))

abbrev point := pullback.lift (d.extend φ hσ ≫ p.left) (Spec.map (ofHom (PowerSeries.map φ)))
    (d.extend_parameter φ hσ p)

set_option maxHeartbeats 800000 in
theorem point_frames :
    point E d φ hσ p ≫ (frames E e s).hom.left ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
      (E.baseCoords (e.restrict (discMap d φ)) (ρ.F.map (discMap d φ).op s)
        (discPoint d φ hσ p)).left ≫ pullback.fst _ _ := by
  let S := Over.mk (Spec.map (ofHom (PowerSeries.map φ)))
  have h := frames_apply E e s (S := S) (discPoint d φ hσ p)
  let y := E.baseCoords (e.restrict (discMap d φ)) (ρ.F.map (discMap d φ).op s)
    (discPoint d φ hσ p)
  have eq : point E d φ hσ p ≫ (frames E e s).hom.left =
      pullback.lift (f := ((Over.pullback X.hom).obj (toralBase k P)).hom)
        (g := d.toCurve) y.left S.hom (Over.w y) := by
    have h' := congrArg CommaMorphism.left h
    simp only [Over.comp_left, Over.mapPullbackAdj, Adjunction.mkOfHomEquiv_homEquiv] at h'
    exact h'
  rw [← Category.assoc, eq]
  exact pullback.lift_fst_assoc _ _ _ _

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Finite P.weylGroup] (F : ToralGenerators K P)

set_option maxHeartbeats 800000 in
theorem arc_compat :
    letI := φ.toAlgebra
    letI := (Spec.preimage σ).hom.toAlgebra
    ∃ a : toralInvariants Ω P →ₐ[Ω] PowerSeries Ω,
      (∀ i, localArc φ d hσ (chart E d e s F) p (ULift.up i) =
        a (invariantScalarMap K Ω P (F.equiv (MvPolynomial.X i)))) ∧
      Spec.map (ofHom a.toRingHom) ≫ Spec.map (ofHom (invariantScalarMap k Ω P)) =
        (E.baseCoords (e.restrict (discMap d φ)) (ρ.F.map (discMap d φ).op s)
          (discPoint d φ hσ p)).left ≫ pullback.fst _ _ := by
  let := φ.toAlgebra
  let := (Spec.preimage t).hom.toAlgebra
  let := (Spec.preimage σ).hom.toAlgebra
  let τ := chart E d e s F
  let z := point E d φ hσ p ≫ τ.iso.hom
  have hz : z ≫ Spec.map (ofHom (MvPolynomial.C (σ := Index M) (R := PowerSeries K))) =
      Spec.map (ofHom (PowerSeries.map φ)) := by
    unfold z
    rw [Category.assoc, τ.over]
    exact pullback.lift_snd _ _ _
  have hc : Spec.map (ofHom (PowerSeries.map φ)) ≫ Spec.map (ofHom (PowerSeries.C (R := K))) =
      Spec.map (ofHom (PowerSeries.C (R := Ω))) ≫ Spec.map (ofHom (algebraMap K Ω)) := by
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a : 2
    exact PowerSeries.map_C φ a
  have hZ : (z ≫ Spec.map (ofHom (coords F))) ≫ (toralBase K P).hom =
      Spec.map (ofHom (PowerSeries.C (R := Ω))) ≫ Spec.map (ofHom (algebraMap K Ω)) := by
    erw [Category.assoc z, (coords_square F).w, ← Category.assoc z, hz, hc]
  obtain ⟨a, ha⟩ := exists_arc P _ hZ
  refine ⟨a, ?_, ?_⟩
  · intro i
    have hh := congrArg Spec.preimage ha
    rw [Spec.preimage_comp, Spec.preimage_comp, Spec.preimage_map, Spec.preimage_map,
      Spec.preimage_map] at hh
    have hi := ConcreteCategory.congr_hom hh (F.equiv (MvPolynomial.X i))
    change a (invariantScalarMap K Ω P (F.equiv (MvPolynomial.X i))) =
      (Spec.preimage z).hom (coords F (F.equiv (MvPolynomial.X i))) at hi
    rw [coords_generator] at hi
    exact hi.symm
  · have hcomp : (algebraMap K Ω).comp (algebraMap k K) = algebraMap k Ω := by
      have eq := congrArg Spec.preimage hσ
      rw [Spec.preimage_comp, Spec.preimage_map] at eq
      exact congrArg CommRingCat.Hom.hom eq
    erw [← scalar_comp P hcomp, CommRingCat.ofHom_comp, Spec.map_comp, ← Category.assoc, ha]
    dsimp only [z, τ]
    erw [Category.assoc, Category.assoc, chart_fst, point_frames]

end Eval

end ToralDisc

open ToralDisc

theorem toralDisc : ToralDiscStatement.{u,v,w,z} := by
  intro k _ X ι _ M M' _ _ _ _ P _ Θ _ ρ act B δ E D K _ t d e s F
  refine ⟨chart E d e s F, ?_⟩
  intro Ω _ φ σ hσ p
  exact arc_compat E d e s φ hσ p F

end Langlands.Ngo.DeltaCodimension
