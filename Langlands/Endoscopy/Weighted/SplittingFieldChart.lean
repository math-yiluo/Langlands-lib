import Langlands.Endoscopy.Weighted.SplittingFieldVector
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.Endoscopy.Weighted.ConjugateToralChartProof
import Langlands.Endoscopy.Weighted.ToralChartVector

/-! # Toral charts over the separable closure from conjugators over `K` -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.SplittingFieldLift

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard GeometricLie
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section Chart

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G)

local notation "Ω" => SeparableClosure F

/-- A point of `G` over `K`, moved to the separable closure through `φ`. -/
def sepPoint (g : Lie.AffinePoints G K) : Lie.AffinePoints G Ω :=
  Lie.affineMap G φ.symm.toAlgHom g

/-- Moving an adjoint image of a rational Lie vector from `K` to the separable
closure. -/
theorem adjoint_sep (g : Lie.AffinePoints G K) (V : Additive (lieKernel G F)) :
    lieKernelMapLinear G φ.symm.toAlgHom
        (adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V)) =
      adjoint G Ω (sepPoint φ g) (lieKernelMapLinear G (Algebra.ofId F Ω) V) := by
  rw [adjoint_naturality]
  congr 1
  have h : φ.symm.toAlgHom.comp (Algebra.ofId F K) = Algebra.ofId F Ω :=
    AlgHom.ext fun x => φ.symm.commutes x
  exact (congrArg Additive.ofMul (lieKernelMap_comp G (Algebra.ofId F K) φ.symm.toAlgHom
    V.toMul)).symm.trans (congrArg (fun a : F →ₐ[F] Ω => lieKernelMapLinear G a V) h)

variable [IsAffineHom P.torus.toGrp.X.hom]

/-- A conjugator over `K` putting a rational vector on the pinned torus gives
one over the separable closure, with the chart vector of the moved values. -/
theorem atTorus_sep {g : Lie.AffinePoints G K} {V : Additive (lieKernel G F)}
    {U : ToralPoint (LocalDuality.pinningDatum P) K}
    (h : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P U) :
    adjoint G Ω (sepPoint φ g) (lieKernelMapLinear G (Algebra.ofId F Ω) V) =
      toralCoordinate.chartVector (T := P.torus) P.inclusion (sepPin φ P).isSplitTorus
        (sepDatum φ P).weightEquiv (sepValues φ P U) := by
  rw [← adjoint_sep, h]
  exact vec_sep φ P U

/-- The moved toral values in the characters of the lifted pinning. -/
def sepToral (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    ToralPoint (LocalDuality.pinningDatum (sepPin φ P)) Ω :=
  (sepValues φ P U).comp (sepDatum φ P).weightEquiv.symm.toLinearMap

/-- The tangent vector of the lifted pinned torus realizing the moved values. -/
def sepTangent (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    lieKernel (sepPin φ P).toSplitPinning.torus.toGrp Ω :=
  (Lie.kernelBaseChangeEquiv F Ω P.torus.toGrp Ω).symm
    (toralCoordinate.lift (T := P.torus) (sepPin φ P).isSplitTorus
      (sepDatum φ P).weightEquiv (sepValues φ P U)).toMul

omit [IsAffineHom P.torus.toGrp.X.hom] in
theorem toralCoordinate_eq {L : Type} [Field L] [Algebra F L]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : lieKernel T.toGrp L)
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)) :
    toralCoordinate F L T t χ =
      (Lie.characterValue χ ((Lie.kernelBaseChangeEquiv F L T.toGrp L).symm t).val :
        DualNumber L).snd :=
  rfl

theorem sepTangent_target (U : ToralPoint (LocalDuality.pinningDatum P) K) :
    Lie.kernelBaseChangeEquiv F Ω G Ω
        (Lie.targetMap (sepPin φ P).toSplitPinning.inclusion Ω (sepTangent φ P U)) =
      Lie.targetMap P.inclusion Ω (toralCoordinate.lift (T := P.torus)
        (sepPin φ P).isSplitTorus (sepDatum φ P).weightEquiv (sepValues φ P U)).toMul :=
  (Lie.kernelBaseChangeEquiv_target P.inclusion (sepTangent φ P U)).trans
    (congrArg (Lie.targetMap P.inclusion Ω)
      ((Lie.kernelBaseChangeEquiv F Ω P.torus.toGrp Ω).apply_symm_apply _))

/-- **Stable class over the separable closure.** -/
theorem mem_stableToralClass_sep {g : Lie.AffinePoints G K} {V : Additive (lieKernel G F)}
    {U : ToralPoint (LocalDuality.pinningDatum P) K}
    (h : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P U) :
    V ∈ stableToralClass (sepPin φ P) (sepToral φ P U) := by
  refine ⟨sepTangent φ P U, fun ψ => ?_, sepPoint φ g, ?_⟩
  · obtain ⟨χ, rfl⟩ := (sepDatum φ P).weightEquiv.surjective ψ
    have hc := toralCoordinate.lift_apply (T := P.torus) (sepPin φ P).isSplitTorus
      (sepDatum φ P).weightEquiv (sepValues φ P U) χ
    rw [toralCoordinate_eq] at hc
    exact hc.trans (congrArg (sepValues φ P U)
      ((sepDatum φ P).weightEquiv.symm_apply_apply χ)).symm
  · refine (atTorus_sep φ P h).trans ?_
    exact congrArg Additive.ofMul (sepTangent_target φ P U).symm

omit [IsAffineHom P.torus.toGrp.X.hom] in
theorem toralRegular_sep {U : ToralPoint (LocalDuality.pinningDatum P) K} (hU : ToralRegular U) :
    ToralRegular (sepToral φ P U) := by
  intro i
  have hr : (sepDatum φ P).weightEquiv.symm
      ((LocalDuality.pinningDatum (sepPin φ P)).datum.root i) =
      (LocalDuality.pinningDatum P).datum.root i := by
    rw [LinearEquiv.symm_apply_eq]
    exact (RootPairing.Hom.root_weightMap_apply _ _ i (sepDatum φ P).toHom).symm
  change φ.symm (U ((sepDatum φ P).weightEquiv.symm _)) ≠ 0
  rw [hr]
  exact (map_ne_zero φ.symm).mpr (hU i)

end Chart

section Torus

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (φ : SeparableClosure F ≃ₐ[F] K) (P : GaloisPinningData F K G) [IsAffineHom P.torus.toGrp.X.hom]

local notation "Ω" => SeparableClosure F

/-- **The torus of a regular rational vector.** A rational Lie vector put on
the pinned torus over `K` at a regular toral point has a maximal torus as
centralizer, identified over the separable closure with the pinned torus by
the moved conjugator. -/
theorem sep_torus [CharZero F] [LocallyOfFiniteType G.X.hom]
    {U : ToralPoint (LocalDuality.pinningDatum P) K} (hU : ToralRegular U)
    {g : Lie.AffinePoints G K} {V : Additive (lieKernel G F)}
    (h : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P U) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G)
      (c : (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T ≅
        (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj P.torus),
      IsMaximalTorus j ∧ (Lie.elementCentralizer G V.toMul).IsRepresentedBy j ∧
      ConjugatesTori Ω j P.inclusion (sepPoint φ g) c := by
  obtain ⟨⟨T, j, hmax, hrep⟩, huniq⟩ := regularToralStabilizer (F := F) (K := Ω)
    (sepPin φ P) (sepToral φ P U) (toralRegular_sep φ P hU) V (mem_stableToralClass_sep φ P h)
  obtain ⟨c, hc, -⟩ := huniq T j hrep (sepTangent φ P U) (fun ψ => by
      obtain ⟨χ, rfl⟩ := (sepDatum φ P).weightEquiv.surjective ψ
      have hc := toralCoordinate.lift_apply (T := P.torus) (sepPin φ P).isSplitTorus
        (sepDatum φ P).weightEquiv (sepValues φ P U) χ
      rw [toralCoordinate_eq] at hc
      exact hc.trans (congrArg (sepValues φ P U)
        ((sepDatum φ P).weightEquiv.symm_apply_apply χ)).symm)
    (sepPoint φ g)
    ((atTorus_sep φ P h).trans (congrArg Additive.ofMul (sepTangent_target φ P U).symm))
  exact ⟨T, j, c, hmax, hrep, hc⟩

/-- **The toral chart.** Pulling back the characters of the lifted pinning
along the identification of tori gives a toral chart of the moved values. -/
theorem sep_chart {Γ : Type*} [Group Γ] (r : Γ →* (LocalDuality.pinningDatum P).datum.Aut)
    (π : Gal(Ω/F) →* Γ) (hp : PinnedChart Set.univ r π (sepPin φ P) (sepDatum φ P).weightEquiv)
    {U : ToralPoint (LocalDuality.pinningDatum P) K}
    {g : Lie.AffinePoints G K} {V : Additive (lieKernel G F)}
    (h : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P U)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {j : T.toGrp ⟶ G}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj P.torus}
    (hrep : (Lie.elementCentralizer G V.toMul).IsRepresentedBy j)
    (hc : ConjugatesTori Ω j P.inclusion (sepPoint φ g) c) :
    ToralChart Set.univ r π (sepValues φ P U)
      ((sepDatum φ P).weightEquiv.trans (chartPullback c)) := by
  refine conjugateToralChart Set.univ r π (sepPin φ P) (sepDatum φ P).weightEquiv hp T j hrep.1
    (sectionOver Ω (sepPoint φ g)) c hc V.toMul (sepTangent φ P U) ?_ (sepValues φ P U) ?_
  · rw [← kernelBaseChangeEquiv_symm_adjoint_extend G (sepPoint φ g) V]
    apply (Lie.kernelBaseChangeEquiv F Ω G Ω).injective
    rw [MulEquiv.apply_symm_apply]
    exact (sepTangent_target φ P U).trans (congrArg Additive.toMul (atTorus_sep φ P h)).symm
  · intro y
    have hc := toralCoordinate.lift_apply (T := P.torus) (sepPin φ P).isSplitTorus
      (sepDatum φ P).weightEquiv (sepValues φ P U) y
    rw [toralCoordinate_eq] at hc
    exact hc.symm

include φ in
omit [IsAffineHom P.torus.toGrp.X.hom] in
/-- A torus identified over the separable closure with the pinned torus splits there. -/
theorem isSplitTorus_of_iso {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (c : (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj P.torus) :
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T).toGrp :=
  IsSplitTorus.of_iso (CommGroupScheme.groupIso c) (sepPin φ P).isSplitTorus

omit [IsAffineHom P.torus.toGrp.X.hom] in
theorem adjoint_injective (m : Lie.AffinePoints G Ω) : Function.Injective (adjoint G Ω m) := by
  intro x y hxy
  have h := congrArg (adjoint G Ω m⁻¹) hxy
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one] at h
  exact h

/-- **Centralizer vectors in the chart of the torus.** A rational vector put on
the pinned torus over `K` at `U` by a conjugator identifying a torus `T` with
the pinned torus is, over the separable closure, the chart vector of the
moved values in the pulled-back chart of `T`. -/
theorem extend_eq_chartVector {g : Lie.AffinePoints G K} {V : Additive (lieKernel G F)}
    {U : ToralPoint (LocalDuality.pinningDatum P) K}
    (h : adjoint G K g (lieKernelMapLinear G (Algebra.ofId F K) V) =
      DiagramLieCoverTorus.vec P U)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {j : T.toGrp ⟶ G}
    {c : (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj T ≅
      (CommGroupScheme.baseChange (algebraBaseMap F Ω)).obj P.torus}
    (hc : ConjugatesTori Ω j P.inclusion (sepPoint φ g) c) :
    lieKernelMapLinear G (Algebra.ofId F Ω) V =
      toralCoordinate.chartVector j (isSplitTorus_of_iso φ P c)
        ((sepDatum φ P).weightEquiv.trans (chartPullback c)) (sepValues φ P U) := by
  have hA := ConjugatesTori.adjoint_chartVector hc (isSplitTorus_of_iso φ P c)
    (sepPin φ P).isSplitTorus (sepDatum φ P).weightEquiv (sepValues φ P U)
  apply adjoint_injective (sepPoint φ g)
  refine (atTorus_sep φ P h).trans ?_
  exact hA.symm

end Torus

end Langlands.Endoscopy.Weighted.SplittingFieldLift
