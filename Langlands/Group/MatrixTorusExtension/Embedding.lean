import Langlands.Group.MatrixTorusExtension.Cover
import Langlands.GroupScheme.CentralIsogeny.RestrictionIsomorphism
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.GroupScheme.Torus.CharacterFinite
import Langlands.GroupScheme.Torus.WeylGroupSchemeQuotientPoints

/-! # Restricting the central isogeny -/
noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.CommGroupScheme Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Group.MatrixTorusExtension
local notation "CBase" => Spec (CommRingCat.of ℂ)

section Points
variable {G H L : GroupScheme CBase} {C : CommGroupScheme CBase}

theorem map_comp (a : G ⟶ H) (b : H ⟶ L) (x : rationalPoints G) :
    rationalPoints.map (a ≫ b) x = rationalPoints.map b (rationalPoints.map a x) :=
  (Category.assoc x a.hom.hom b.hom.hom).symm

theorem prod_inl (x : rationalPoints G) :
    productPointsEquiv G C.toGrp _ (rationalPoints.map (inl G C) x) = (x,1) := by
  apply Prod.ext
  · change (x ≫ (lift (𝟙 G) (1 : G ⟶ C.toGrp)).hom.hom) ≫ fst G.X C.X = x
    simp
  · change (x ≫ (lift (𝟙 G) (1 : G ⟶ C.toGrp)).hom.hom) ≫ snd G.X C.X = 1
    simp

theorem prod_inr (x : rationalPoints C.toGrp) :
    productPointsEquiv G C.toGrp _ (rationalPoints.map (inr G C) x) = (1,x) := by
  apply Prod.ext
  · change (x ≫ (lift (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)).hom.hom) ≫ fst G.X C.X = 1
    rw [Category.assoc,show (lift (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)).hom.hom ≫ fst G.X C.X = (0 : C.toGrp ⟶ G).hom.hom from congrArg (fun f => f.hom.hom) (lift_fst (0 : C.toGrp ⟶ G) (𝟙 C.toGrp))]
    exact MonObj.comp_one x
  · change (x ≫ (lift (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)).hom.hom) ≫ snd G.X C.X = x
    rw [Category.assoc,show (lift (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)).hom.hom ≫ snd G.X C.X = 𝟙 C.X from congrArg (fun f => f.hom.hom) (lift_snd (0 : C.toGrp ⟶ G) (𝟙 C.toGrp)),Category.comp_id]

theorem inr_commute (c : rationalPoints C.toGrp) (x : rationalPoints (G ⊗ C.toGrp)) :
    Commute (rationalPoints.map (inr G C) c) x := by
  apply (productPointsEquiv G C.toGrp _).injective
  rw [map_mul,map_mul,prod_inr]
  exact Prod.ext (by simp) (by simp [mul_comm])

theorem exists_prod (x : rationalPoints (G ⊗ C.toGrp)) :
    ∃ c y, x = rationalPoints.map (inr G C) c * rationalPoints.map (inl G C) y := by
  let e := productPointsEquiv G C.toGrp (Over.mk (𝟙 CBase))
  refine ⟨(e x).2,(e x).1,e.injective ?_⟩
  unfold e
  rw [map_mul,prod_inr,prod_inl]
  exact Prod.ext (by simp) (by simp)

end Points

namespace Cover
variable {n n₁ : ℕ} {Y Y₁ : Type} [AddCommGroup Y] [AddCommGroup Y₁]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n}
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y} {A : Model H j} {B : Model H₁ j₁} (P : Cover A B f)

abbrev emb : A.G ⟶ B.G := inl A.G P.C ≫ P.φ
abbrev t₀ : A.S ⟶ B.S := prodInl A.S P.C ≫ P.t

theorem square₀ : A.i ≫ P.emb = CommGroupScheme.groupHom P.t₀ ≫ B.i := by
  unfold emb
  rw [← Category.assoc,← inl_square,Category.assoc,P.square,← Category.assoc]
  rfl

theorem points (z : Dual Y) :
    rationalPoints.map P.emb (rationalPoints.map A.i (A.e z)) =
      rationalPoints.map B.i (B.e (z.comp f.toAddMonoidHom.toMultiplicative)) := by
  rw [← map_comp,P.square₀,map_comp]
  apply congrArg (rationalPoints.map B.i)
  obtain ⟨w,hw⟩ := B.e.surjective (rationalPoints.map (CommGroupScheme.groupHom P.t₀) (A.e z))
  rw [← hw]
  apply congrArg B.e
  refine MonoidHom.ext fun x => ?_
  obtain ⟨y,rfl⟩ := ofAdd.surjective x
  have ht : P.t₀ ≫ B.X y = A.X (f y) := by
    unfold t₀
    rw [Category.assoc,P.pullback]
    change A.X (f (B.X.symm (B.X y))) = _
    rw [B.X.symm_apply_apply]
  rw [← B.hX,hw,← rationalCharacterEval_characterRestrict]
  change rationalCharacterEval ((rationalCharacters.equivCharacterLattice A.S).symm
    (P.t₀ ≫ B.X y)) (A.e z) = z (ofAdd (f y))
  rw [ht,A.hX]

theorem closed (hf : Function.Surjective f) : IsClosedSubgroup P.emb := by
  have ht : IsClosedImmersion (CommGroupScheme.groupHom P.t₀).hom.hom.left := by
    apply A.hS.isClosedImmersion_of_surjective_characterPullback B.hS
    intro x
    obtain ⟨y,rfl⟩ := A.restrict_surjective B hf x
    exact ⟨y,(Category.assoc _ _ _).trans (P.pullback y)⟩
  have : Mono (CommGroupScheme.groupHom P.t₀).hom.hom := Over.mono_of_mono_left _
  have : Mono B.i.hom.hom := Over.mono_of_mono_left _
  have hm : Mono P.emb.hom.hom := by
    apply mono_of_kernel_range_le_of_restriction P.square₀
    rw [← maximalTorusCentralizer ℂ _ A.hG _ A.i A.hi]
    intro U x hx
    have h := (mem_range_kernelι_iff P.emb x).mp hx
    have hy : (x ≫ (inl A.G P.C).hom.hom) ≫ P.φ.hom.hom = 1 := by
      rw [Category.assoc]; exact h
    have hc := P.central.mem_center_of_comp_eq_one hy
    intro V a t
    have h' := congrArg (fun z => (productPointsEquiv A.G P.C.toGrp V z).1)
      (hc V a ((t ≫ A.i.hom.hom) ≫ (inl A.G P.C).hom.hom)).eq
    simp only [map_mul,Prod.fst_mul,productPointsEquiv_fst] at h'
    have hfst (Z : Over CBase) (g : Z ⟶ A.G.X) :
        (g ≫ (inl A.G P.C).hom.hom) ≫ fst A.G.X P.C.X = g := by simp [inl]
    rw [hfst,Category.assoc a,hfst] at h'
    exact h'
  have := A.hG.connectedSpace
  exact HomImage.isClosedSubgroup_of_mono P.emb

theorem generate (y : rationalPoints B.G) :
    ∃ c : rationalPoints B.G, (∀ z, Commute c z) ∧ ∃ x, y = c * rationalPoints.map P.emb x := by
  have := (DirectProduct.isConnectedReductive_tensor A.hG P.hC.isConnectedReductive).smooth
  have hs := rationalPoints.map_surjective_of_surjective P.φ P.central.surjective
  obtain ⟨g,rfl⟩ := hs y
  obtain ⟨c,x,rfl⟩ := exists_prod g
  refine ⟨rationalPoints.map P.φ (rationalPoints.map (inr A.G P.C) c),?_,x,?_⟩
  · intro z
    obtain ⟨a,rfl⟩ := hs z
    exact (inr_commute c a).map _
  · rw [map_mul,emb,map_comp]

end Cover
end Langlands.Group.MatrixTorusExtension
