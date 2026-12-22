import Langlands.Endoscopy.Weighted.ToralDiagonal
import Langlands.Endoscopy.Weighted.ToralDescent

/-! # Diagonalization of every Lie vector in a fixed toral chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie
open Nonstandard Langlands.Ngo.Nonstandard toralCoordinate
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel

universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] {D : BasedDatum}
local notation "Ω" => SeparableClosure F
local notation "B" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "CB" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace GeometricLie.ConjugatesTori
variable {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ M} {p : U.toGrp ⟶ M} {m : Points (SeparableClosure F) M}

private local instance : IsAffineHom ((B).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F Ω))
  infer_instance

private theorem comp {A A' A'' : GroupScheme (Spec (CommRingCat.of Ω))}
    (f : A ⟶ A') (g : A' ⟶ A'') (x : lieKernel A Ω) :
    Lie.targetMap (f ≫ g) Ω x = Lie.targetMap g Ω (Lie.targetMap f Ω x) :=
  Subtype.ext (Category.assoc x.val f.hom.hom g.hom.hom).symm

private theorem inner (m : Points Ω M) (x : lieKernel ((B).obj M) Ω) :
    Lie.kernelBaseChangeLinearEquiv F Ω M Ω
        (Additive.ofMul (Lie.targetMap (((B).obj M).innerIso (sectionOver Ω m)).hom Ω x)) =
      adjoint M Ω m (Lie.kernelBaseChangeLinearEquiv F Ω M Ω (Additive.ofMul x)) := by
  let MK := (B).obj M
  have hi : Additive.ofMul (Lie.targetMap (MK.innerIso (sectionOver Ω m)).hom Ω x) =
      adjoint MK Ω (MK.constantPoint (sectionOver Ω m) _) (Additive.ofMul x) :=
    Lie.targetMapLinear_innerIso MK (sectionOver Ω m) Ω (Additive.ofMul x)
  have ha := Lie.kernelBaseChangeLinearEquiv_adjoint F Ω M (A := Ω)
    (MK.constantPoint (sectionOver Ω m) _) (Additive.ofMul x)
  rw [affineBaseChangeEquiv_constantPoint_sectionOver] at ha
  exact (congrArg (Lie.kernelBaseChangeLinearEquiv F Ω M Ω) hi).trans ha

variable {d : (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj T ≅
  (CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj U}

theorem tangent (hd : ConjugatesTori Ω i p m d) (z : lieKernel ((CB).obj T).toGrp Ω) :
    adjoint M Ω m (Additive.ofMul (Lie.targetMap i Ω
      (Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω z))) =
      Additive.ofMul (Lie.targetMap p Ω (Lie.kernelBaseChangeEquiv F Ω U.toGrp Ω
        (Lie.targetMap (CommGroupScheme.groupHom d.hom) Ω z))) := by
  have he : Lie.targetMap (((B).obj M).innerIso (sectionOver Ω m)).hom Ω
      (Lie.targetMap ((B).map i) Ω z) =
      Lie.targetMap ((B).map p) Ω (Lie.targetMap (CommGroupScheme.groupHom d.hom) Ω z) := by
    unfold ConjugatesTori at hd
    dsimp only at hd
    rw [← comp, ← hd, comp]
    rfl
  rw [← Lie.kernelBaseChangeEquiv_target, ← Lie.kernelBaseChangeEquiv_target]
  exact (inner m _).symm.trans (congrArg (fun a => Additive.ofMul
    (Lie.kernelBaseChangeEquiv F Ω M Ω a)) he)

variable [IsAffineHom T.toGrp.X.hom] [IsAffineHom U.toGrp.X.hom]

/-- The same geometric element diagonalizes all vectors obtained from
the chart pulled back by the torus isomorphism. -/
theorem adjoint_chartVector (hd : ConjugatesTori Ω i p m d)
    (hs : IsSplitTorus ((CB).obj T).toGrp) (hu : IsSplitTorus ((CB).obj U).toGrp)
    (e : D.X ≃ₗ[ℤ] geometricCharacters U) (X : ToralPoint D Ω) :
    adjoint M Ω m (chartVector i hs (e.trans (chartPullback d)) X) = chartVector p hu e X := by
  let t := (lift hs (e.trans (chartPullback d)) X).toMul
  let z := (Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω).symm t
  have ht : Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω z = t :=
    (Lie.kernelBaseChangeEquiv F Ω T.toGrp Ω).apply_symm_apply _
  have hu' : Lie.kernelBaseChangeEquiv F Ω U.toGrp Ω
      (Lie.targetMap (CommGroupScheme.groupHom d.hom) Ω z) = (lift hu e X).toMul := by
    apply toralCoordinate.ext F Ω U hu
    intro ψ
    obtain ⟨χ, rfl⟩ := e.surjective ψ
    rw [lift_apply, toralCoordinate, MulEquiv.symm_apply_apply]
    have hv := lift_apply hs (e.trans (chartPullback d)) X χ
    change (Lie.characterValue (d.hom ≫ e χ) z.val : DualNumber Ω).snd = X χ at hv
    rw [Lie.characterValue_comp] at hv
    exact hv
  have h := tangent hd z
  rw [ht, hu'] at h
  exact h

end GeometricLie.ConjugatesTori

namespace LocalLevi
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}

/-- The linear geometric Lie vector on the pinned Levi torus. -/
def diagonalVector (C : LocalLevi π ρ S) :
    ToralPoint D Ω →ₗ[Ω] Additive (lieKernel C.M Ω) :=
  chartVector C.P.inclusion C.P.isSplitTorus C.L.weight

theorem diagonalizes_iff {x : RationalLie.Space C.M} {X : ToralPoint D Ω} {m : Points Ω C.M} :
    C.Diagonalizes x X m ↔ adjoint C.M Ω m (extend Ω C.M x).val = C.diagonalVector X := by
  let t := (lift C.P.isSplitTorus C.L.weight X).toMul
  let b := Lie.kernelBaseChangeEquiv F Ω C.P.torus.toGrp Ω
  constructor
  · rintro ⟨ξ, ht, he⟩
    have hv : b ξ = t := by
      apply toralCoordinate.ext F Ω C.P.torus C.P.isSplitTorus
      intro ψ
      obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
      refine Eq.trans ?_ (lift_apply C.P.isSplitTorus C.L.weight X χ).symm
      have heval : StableToralClassProof.coord ξ (C.L.weight χ) = X χ :=
        (ht _).symm.trans (C.L.coordinates_apply X χ)
      exact (congrArg (fun a : lieKernel C.P.toSplitPinning.torus.toGrp Ω =>
        StableToralClassProof.coord a (C.L.weight χ)) (b.symm_apply_apply ξ)).trans heval
    refine he.trans ?_
    exact congrArg (fun z => Lie.targetMapLinear C.P.inclusion Ω (Additive.ofMul z)) hv
  · intro h
    refine ⟨b.symm t, ?_, h.trans ?_⟩
    · intro ψ
      obtain ⟨χ, rfl⟩ := C.L.weight.surjective ψ
      rw [C.L.coordinates_apply]
      exact (lift_apply C.P.isSplitTorus C.L.weight X χ).symm
    · exact congrArg (fun z => Lie.targetMapLinear C.P.inclusion Ω (Additive.ofMul z))
        (b.apply_symm_apply t).symm

theorem Diagonalizes.chartVector_eq {x : RationalLie.Space C.M} {X : ToralPoint D Ω}
    {m : Points Ω C.M} (hm : C.Diagonalizes x X m)
    {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ C.M} {d : (CB).obj T ≅ C.P.toSplitPinning.torus}
    (hd : ConjugatesTori Ω i C.P.inclusion m d) (hs : IsSplitTorus ((CB).obj T).toGrp) :
    chartVector i hs (C.L.weight.trans (chartPullback d)) X = (extend Ω C.M x).val := by
  have h := hd.adjoint_chartVector hs C.P.isSplitTorus C.L.weight X
  have he := h.trans (diagonalizes_iff.mp hm).symm
  exact (Function.LeftInverse.injective (f := adjoint C.M Ω m) (g := adjoint C.M Ω m⁻¹)
    (StableToralClassProof.adjoint_inv_apply m)) he

end LocalLevi
end Langlands.Endoscopy.Weighted
