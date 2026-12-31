import Langlands.Group.MatrixTorusExtension.Embedding
import Langlands.GroupScheme.Reductive.IsogenyTorusRigidityProof
import Langlands.GroupScheme.Reductive.SplitIsogenyRigidityReduction
import Langlands.GroupScheme.Reductive.TorusRestrictionIsogenyCriterion
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.GroupScheme.Lie.SmoothIsogenyDimension
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Reductive.CentralPreimageTrivial
import Langlands.GroupScheme.Rational.CentralPointRoots
import Langlands.GroupScheme.AlgClosedPointHomExt

/-! # Rigidity after adding a central torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Group.MatrixTorusExtension
local notation "CBase" => Spec (CommRingCat.of ℂ)

section Rigidity
variable {G L : GroupScheme CBase} {T S : CommGroupScheme CBase}

/-- Over the complex numbers the local conjugator gives an actual complex point. -/
theorem rigid (hG : IsConnectedReductive G) (hL : IsConnectedReductive L)
    (hT : IsSplitTorus T.toGrp) (hS : IsSplitTorus S.toGrp) (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ L)
    (hi : IsMaximalTorus i) (hj : IsMaximalTorus j) (t : T ⟶ S) (φ ψ : G ⟶ L)
    (hφ : IsCentralIsogeny φ) (hsq : i ≫ φ = CommGroupScheme.groupHom t ≫ j)
    (he : i ≫ ψ = i ≫ φ) : ∃ c : rationalPoints L, ∀ x : rationalPoints G,
      rationalPoints.map ψ x = c * rationalPoints.map φ x * c⁻¹ := by
  have := hG.smooth
  have := hL.smooth
  have := hG.isAffineHom
  have := hL.isAffineHom
  have := hφ.isFinite
  have := isFinite_torusRestriction hi.2.1 hj.2.1 φ t hsq
  have hψ := isIsogeny_of_finite_torus_restriction_of_finrank_eq hG hL ψ i j t hi hj.2.1
    (he.trans hsq) (Lie.finrank_kernel_eq_of_isogeny φ hφ.isIsogeny)
  have h := reductiveIsogenyTorusRigidity CBase G L hG.isReductive hL.isReductive T S i j
    (RelativeTorus.IsTorus.of_isSplitTorus hT) hi.2.1 hi.isFibrewiseMaximalTorus
    (RelativeTorus.IsTorus.of_isSplitTorus hS) hj.2.1 hj.isFibrewiseMaximalTorus
    ψ φ hψ hφ.isIsogeny ⟨_,he.trans hsq⟩ ⟨_,hsq⟩
  obtain ⟨𝒰,h𝒰⟩ := h.1.mp he
  obtain ⟨a,y,_⟩ := 𝒰.exists_eq (IsLocalRing.closedPoint ℂ)
  have : LocallyOfFinitePresentation (𝒰.f a) := (𝒰.map_prop a).2
  have : Surjective (𝒰.f a) := ⟨fun _ => ⟨y,Subsingleton.elim _ _⟩⟩
  obtain ⟨b,hb⟩ := exists_point_lift_of_locallyOfFiniteType_surjective (K := ℂ) (𝒰.f a) (𝟙 _)
  let p : Over.mk (𝟙 CBase) ⟶ Over.mk (𝒰.f a) := Over.homMk b hb
  obtain ⟨u,hu⟩ := h𝒰 a
  exact ⟨p ≫ u ≫ j.hom.hom,hu _ p⟩

end Rigidity

namespace Cover
variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y} {A : Model H j} {B : Model H₁ j₁} (P : Cover A B f)

abbrev second : P.C.toGrp ⟶ B.G := inr A.G P.C ≫ P.φ

theorem second_central : IsCentral P.second := by
  have := P.hC.smooth
  have := (DirectProduct.isConnectedReductive_tensor A.hG P.hC.isConnectedReductive).smooth
  apply CentralQuotient.isCentral_of_rationalPoints
  intro c
  apply mem_center_of_commute_rationalPoints
  intro z
  obtain ⟨x,rfl⟩ := rationalPoints.map_surjective_of_surjective P.φ P.central.surjective z
  change Commute (rationalPoints.map (inr A.G P.C ≫ P.φ) c) _
  rw [map_comp]
  exact (inr_commute c x).map _

/-- Keep the central factor unchanged while replacing the homomorphism on the first. -/
theorem extend (b : A.G ⟶ B.G) : ∃ ψ : A.G ⊗ P.C.toGrp ⟶ B.G,
    (∀ x, rationalPoints.map ψ (rationalPoints.map (inl A.G P.C) x) = rationalPoints.map b x) ∧
    ∀ c, rationalPoints.map ψ (rationalPoints.map (inr A.G P.C) c) = rationalPoints.map P.second c := by
  let h := fun V x y => (P.second_central.commute_values b V y x).symm
  refine ⟨prodHom b P.second h,fun x => ?_,fun c => ?_⟩
  · change (rationalPoints.map (inl A.G P.C) x) ≫ (prodHom b P.second h).hom.hom = _
    rw [comp_prodHom,prod_inl]
    change (x ≫ b.hom.hom) * ((1 : Over.mk (𝟙 CBase) ⟶ P.C.X) ≫ P.second.hom.hom) = _
    rw [MonObj.one_comp,mul_one]; rfl
  · change (rationalPoints.map (inr A.G P.C) c) ≫ (prodHom b P.second h).hom.hom = _
    rw [comp_prodHom,prod_inr]
    change ((1 : Over.mk (𝟙 CBase) ⟶ A.G.X) ≫ b.hom.hom) * (c ≫ P.second.hom.hom) = _
    rw [MonObj.one_comp,one_mul]; rfl

theorem unique (b : A.G ⟶ B.G)
    (hb : ∀ z, rationalPoints.map b (rationalPoints.map A.i (A.e z)) =
      rationalPoints.map P.emb (rationalPoints.map A.i (A.e z))) :
    ∃ a : rationalPoints A.G, ∀ x,
      rationalPoints.map b x = rationalPoints.map P.emb (a * x * a⁻¹) := by
  obtain ⟨ψ,hψ,hc⟩ := P.extend b
  have hG := DirectProduct.isConnectedReductive_tensor A.hG P.hC.isConnectedReductive
  have hT := A.hS.tensor P.hC
  have he : incl A.i P.C ≫ ψ = incl A.i P.C ≫ P.φ := by
    have : Smooth (CommGroupScheme.prod A.S P.C).X.hom := hT.smooth
    have : IsReduced (CommGroupScheme.prod A.S P.C).X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field ℂ _ (CommGroupScheme.prod A.S P.C).X.hom
    apply hom_ext_of_basePoints
    intro p
    obtain ⟨c,x,rfl⟩ := exists_prod (G := A.S.toGrp) (C := P.C) p
    obtain ⟨z,rfl⟩ := A.e.surjective x
    let m : A.S.toGrp ⊗ P.C.toGrp ⟶ A.G ⊗ P.C.toGrp := incl A.i P.C
    change rationalPoints.map (m ≫ ψ)
      (rationalPoints.map (inr A.S.toGrp P.C) c * rationalPoints.map (inl A.S.toGrp P.C) (A.e z)) =
      rationalPoints.map (m ≫ P.φ) _
    have hr : inr A.S.toGrp P.C ≫ m = inr A.G P.C := inr_square A.i
    have hl : inl A.S.toGrp P.C ≫ m = A.i ≫ inl A.G P.C := inl_square A.i
    rw [map_comp,map_comp,map_mul,
      ← map_comp (inr A.S.toGrp P.C) m c,hr,
      ← map_comp (inl A.S.toGrp P.C) m (A.e z),hl,map_comp A.i,
      map_mul,map_mul,hψ,hc,hb,second,emb,map_comp,map_comp]
  obtain ⟨u,hu⟩ := rigid hG B.hG hT B.hS (incl A.i P.C) B.i
    (product_maximal _ A.hG A.hi P.hC) B.hi P.t P.φ ψ P.central P.square he
  obtain ⟨c,hc',a,rfl⟩ := P.generate u
  refine ⟨a,fun x => ?_⟩
  rw [← hψ,hu,← map_comp (inl ..) P.φ]
  change (c * rationalPoints.map P.emb a) * rationalPoints.map P.emb x * _ = _
  rw [mul_inv_rev,← mul_assoc]
  rw [mul_assoc c,mul_assoc c,(hc' _).eq,mul_inv_cancel_right,map_mul,map_mul,map_inv]

end Cover
end Langlands.Group.MatrixTorusExtension
