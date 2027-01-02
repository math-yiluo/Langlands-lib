import Langlands.Endoscopy.MW.MatrixWeyl
import Langlands.Endoscopy.MW.MatrixNormalizerProof
import Langlands.Endoscopy.MW.AlignedNormProof

/-! # Comparing the two Weyl actions on the dual torus inclusion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.SplitExistence.ChevalleyData
open scoped CategoryTheory.MonObj
open private Langlands.Ngo.DualNormalizer.connected_actions from Langlands.Ngo.Endoscopy.NormalizerProof
open private Langlands.Endoscopy.MW.MatrixNormalizer.torusAt_apply
  Langlands.Endoscopy.MW.MatrixNormalizer.torusAt_injective
  Langlands.Endoscopy.MW.MatrixNormalizer.normalizes_of_action from
    Langlands.Endoscopy.MW.MatrixNormalizerProof
open private Langlands.Endoscopy.MW.AlignedNorm.matrices from Langlands.Endoscopy.MW.AlignedNormProof
open private Langlands.Endoscopy.MW.MatrixRealization.finiteStar from
  Langlands.Endoscopy.MW.MatrixTripletProof

namespace Langlands.Endoscopy.MW
open Nonstandard Ngo LocalDuality Data Parameter SimultaneousTransfer DualNorm
attribute [local instance] geometricAffine
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace MatrixWeyl

private theorem range_eq (P : BasedDatum.{0,0,0}) {n : ℕ}
    (A : MatrixRepresentation (complexDual P) (Fin n)) :
    (A.rationalMatrix.comp (dualSection P)).range = (realizedTorus (P := P) A).rationalMatrix.range := by
  ext y
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨dualTorusSections P t, A.rationalMatrix_restrict (dualTorusInclusion P) _⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨u, rfl⟩ := (dualTorusSections P).surjective t
    exact ⟨u, (A.rationalMatrix_restrict (dualTorusInclusion P) _).symm⟩

private theorem square (P Q : BasedDatum.{0,0,0}) (j : torus Q ⟶ torus P)
    (a : P.datum.Aut) (b : Q.datum.Aut)
    (h : ∀ t : DualTorus Q,
      dualAction P a (t.comp (pull P Q j).toMultiplicative) =
        (dualAction Q b t).comp (pull P Q j).toMultiplicative) :
    j ≫ (dualTorusAut P a).hom = (dualTorusAut Q b).hom ≫ j := by
  let T := (torus Q).toGrp
  have : Smooth T.X.hom := (complexPin Q).isSplitTorus.smooth
  have : IsReduced T.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ T.X.hom
  have : LocallyOfFiniteType (torus Q).toMon.X.hom := inferInstanceAs (LocallyOfFiniteType T.X.hom)
  have hj := (dualNorm.1 P Q j).2.2.2.2
  change CommGroupScheme.groupHom j ≫ CommGroupScheme.groupHom (dualTorusAut P a).hom =
    CommGroupScheme.groupHom (dualTorusAut Q b).hom ≫ CommGroupScheme.groupHom j
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro u
  obtain ⟨t, rfl⟩ := (dualTorusSections Q).surjective u
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, hj,
    (dualTorusAction.1 P a).2.2, ← Category.assoc, (dualTorusAction.1 Q b).2.2, hj, h]

variable {F : Type} [Field F] [CharZero F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
  {d : GaloisPinningData F (AlgebraicClosure F) G} {θ : G ≅ G}
  {W : Type} [Group W] [TopologicalSpace W]
  {ρ : W →ₜ* (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)}
  {C : MatrixChart d ρ θ} {a : W → ComplexGL C.L.n} {D : EndoscopicDatum C.L a}
  {d' : GaloisPinningData F (AlgebraicClosure F) H}
  {S : MatrixRepresentation (DualGroup d') (Fin C.L.n)} (M : MatrixNorm C D d' S)

omit [LocallyOfFiniteType H.X.hom] in
private theorem twist (t : DualTorus (pinningDatum d)) :
    D.s * C.torusAt M.x t * D.s⁻¹ =
      C.torusAt M.x (dualAction (pinningDatum d) ((pinnedTwist d θ)⁻¹).val t) := by
  let X := C.R.rationalMatrix M.x
  let J := C.R.rationalMatrix.comp (dualSection (pinningDatum d))
  let b := (pinnedTwist d θ)⁻¹
  have hs : D.s = X * (J M.s * C.L.twist) * X⁻¹ := by
    have he : X⁻¹ * D.s * X = J M.s * C.L.twist := M.coordinate
    rw [← he]
    group
  have hb : C.L.twist * J t * C.L.twist⁻¹ = J (dualAction (pinningDatum d) b.val t) :=
    (C.twist _).trans (congrArg C.R.rationalMatrix (dualPointAction_section (pinningDatum d) b t))
  rw [Langlands.Endoscopy.MW.MatrixNormalizer.torusAt_apply,
    Langlands.Endoscopy.MW.MatrixNormalizer.torusAt_apply, hs]
  change X * (J M.s * C.L.twist) * X⁻¹ * (X * J t * X⁻¹) *
    (X * (J M.s * C.L.twist) * X⁻¹)⁻¹ = X * J (dualAction (pinningDatum d) b.val t) * X⁻¹
  calc
    _ = X * (J M.s * (C.L.twist * J t * C.L.twist⁻¹) * (J M.s)⁻¹) * X⁻¹ := by group
    _ = _ := by
      rw [hb, ← map_mul, mul_comm M.s, map_mul, mul_inv_cancel_right]

omit [LocallyOfFiniteType H.X.hom] in
private theorem restrict_action (g : ComplexGL C.L.n)
    (u : (pinningDatum d).datum.Aut) (b : (pinningDatum d').datum.Aut)
    (hu : ∀ t, g * C.torusAt M.x t * g⁻¹ = C.torusAt M.x (dualAction (pinningDatum d) u t))
    (hb : ∀ t, g * S.rationalMatrix (dualSection (pinningDatum d') t) * g⁻¹ =
      S.rationalMatrix (dualSection (pinningDatum d') (dualAction (pinningDatum d') b t))) :
    ∀ χ, u.weightEquiv (M.aligned.N.f χ) = M.aligned.N.f (b.weightEquiv χ) := by
  let P := pinningDatum d
  let Q := pinningDatum d'
  let R := C.R.restrict ((DualGroup d).innerIso M.x).hom
  let j := M.aligned.j
  have he (t : DualTorus Q) : S.rationalMatrix (dualSection Q t) =
      C.torusAt M.x (t.comp (pull P Q j).toMultiplicative) := by
    have h := Langlands.Endoscopy.MW.AlignedNorm.matrices P Q (realizedTorus R) (realizedTorus S) j
      M.aligned.represents t _ ((dualNorm.1 P Q j).2.2.2.2 t)
    unfold TorusMatrix.atPoint realizedTorus at h
    rw [MatrixRepresentation.rationalMatrix_restrict, MatrixRepresentation.rationalMatrix_restrict] at h
    exact h
  have hsq : j ≫ (dualTorusAut P u).hom = (dualTorusAut Q b).hom ≫ j := by
    apply square P Q j u b
    intro t
    apply Langlands.Endoscopy.MW.MatrixNormalizer.torusAt_injective C M.x
    rw [← hu, ← he, hb, he]
  intro χ
  apply (cocharEquiv ℂ P.datum.flip).injective
  rw [← (dualTorusAction.1 P u).2.1, M.aligned.push, M.aligned.push,
    Category.assoc, hsq, ← Category.assoc, (dualTorusAction.1 Q b).2.1]

omit [LocallyOfFiniteType H.X.hom] in
private theorem lift (w : W) (g : ComplexGL C.L.n) (hg : (g, w) ∈ D.group)
    (b : (pinningDatum d').datum.Aut)
    (hb : ∀ t, g * S.rationalMatrix (dualSection (pinningDatum d') t) * g⁻¹ =
      S.rationalMatrix (dualSection (pinningDatum d') (dualAction (pinningDatum d') b t))) :
    ∃ v : (pinningDatum d).datum.weylGroup, Commute M.aligned.N.a.indexEquiv v.val.indexEquiv ∧
      ∀ χ, (v.val * (pinningStar d (ρ w)).val).weightEquiv (M.aligned.N.f χ) =
        M.aligned.N.f (b.weightEquiv χ) := by
  let P := pinningDatum d
  let Q := pinningDatum d'
  let B := S.rationalMatrix.comp (dualSection Q)
  have hcent : (C.torusAt M.x).range = C.L.dual ⊓ Subgroup.centralizer (B.range : Set _) := by
    rw [MatrixChart.torusAt, range_eq, show B.range = _ from range_eq Q S]
    exact M.centralizer
  have hn : g ∈ Subgroup.normalizer B.range :=
    Langlands.Endoscopy.MW.MatrixNormalizer.normalizes_of_action B g (dualAction Q b) hb
  obtain ⟨v, hv, he⟩ := matrixNormalizer C D M.x B.range hcent (twist M) w g hg hn
  refine ⟨v, ?_, restrict_action M g _ b he hb⟩
  rw [M.aligned.action, SplitPinning.isoOfBasedRootDatumAut,
    SplitPinning.isoOfRootDatumEquiv_indexEquiv]
  exact congrArg (fun u : P.datum.Aut => u.indexEquiv) hv.eq

private theorem approximate (hd : DenseRange ρ)
    (d : GaloisPinningData F (AlgebraicClosure F) G)
    (d' : GaloisPinningData F (AlgebraicClosure F) H)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) :
    ∃ w, d.starAction σ = d.starAction (ρ w) ∧ d'.starAction σ = d'.starAction (ρ w) := by
  obtain ⟨_, U, ho, hu⟩ := Langlands.Endoscopy.MW.MatrixRealization.finiteStar d
  obtain ⟨_, V, hp, hv⟩ := Langlands.Endoscopy.MW.MatrixRealization.finiteStar d'
  have hopen := (ho.inter hp).preimage
    (show Continuous (fun τ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F => σ * τ⁻¹) from
      continuous_const.mul continuous_inv)
  obtain ⟨w, hw⟩ := hd.exists_mem_open hopen ⟨σ, by simp⟩
  have h₁ : pinningStar d (σ * (ρ w)⁻¹) = 1 := hu hw.1
  have h₂ : pinningStar d' (σ * (ρ w)⁻¹) = 1 := hv hw.2
  rw [map_mul, map_inv, mul_inv_eq_one] at h₁ h₂
  exact ⟨w, h₁, h₂⟩

end MatrixWeyl

/-- Reflection lifting and star correction from the same normalizer calculation. -/
theorem matrixWeyl : MatrixWeylStatement := by
  intro F _ _ G H _ _ _ _ d θ W _ _ ρ C a D d' S M hS
  let Q := pinningDatum d'
  constructor
  · intro i
    let r := RootPairing.weylGroup.ofIdx Q.datum i
    obtain ⟨y, hy⟩ := (Langlands.Ngo.DualNormalizer.connected_actions Q).2 r
    have hg : S.rationalMatrix y ∈ D.dual := hS ▸ (show S.rationalMatrix y ∈ S.rationalMatrix.range
      from ⟨y, rfl⟩)
    have hb : ∀ t, S.rationalMatrix y * S.rationalMatrix (dualSection Q t) * (S.rationalMatrix y)⁻¹ =
        S.rationalMatrix (dualSection Q (dualAction Q r.val t)) := by
      intro t
      rw [← map_inv, ← map_mul, ← map_mul, hy]
    obtain ⟨v, hv, he⟩ := MatrixWeyl.lift M 1 _ hg r.val hb
    refine ⟨v, hv, fun χ => ?_⟩
    have h := he χ
    rw [map_one, map_one, Subgroup.coe_one, mul_one] at h
    exact h
  · suffices h : ∀ (w : W) (g : ComplexGL C.L.n), (g, w) ∈ D.group →
        Langlands.Stabilization.Elliptic.QuasiSplitRealization.Implements S g
          (dualPinnedAction Q (pinningStar d' (ρ w))) → CorrectsStar d d' M.aligned.N (ρ w) by
      refine ⟨h, fun hd hl σ => ?_⟩
      obtain ⟨w, h₁, h₂⟩ := MatrixWeyl.approximate hd d d' σ
      obtain ⟨g, hg, hi⟩ := hl w
      unfold CorrectsStar
      rw [h₁, h₂]
      exact h w g hg hi
    intro w g hg hi
    let b := pinningStar d' (ρ w)
    have hb (t : DualTorus Q) : g * S.rationalMatrix (dualSection Q t) * g⁻¹ =
        S.rationalMatrix (dualSection Q (dualAction Q b.val t)) :=
      (hi (dualSection Q t)).symm.trans
        (congrArg S.rationalMatrix (dualPointAction_section Q b t))
    obtain ⟨v, hv, he⟩ := MatrixWeyl.lift M w _ hg b.val hb
    exact ⟨v, hv, he⟩

end Langlands.Endoscopy.MW
