import Langlands.Ngo.Hitchin.PicardKernel
import Langlands.Ngo.Hitchin.AffineTests
import Langlands.GroupScheme.TorsorQuotientStackProof
import Mathlib.CategoryTheory.Sites.Hypercover.IsSheaf
import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-! # Classes of the stack kernel on affine tests -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Ngo.Hitchin.AffineTest

namespace Langlands.Ngo.Hitchin

theorem zariski_over_le_fppf_over (S : Scheme.{u}) :
    Scheme.zariskiTopology.over S ≤ Scheme.fppfTopology.over S := by
  intro U R hR
  rw [GrothendieckTopology.mem_over_iff] at hR ⊢
  exact Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _ hR

theorem coverPreserving_zariski_fppf_pullback {S S' : Scheme.{u}} (f : S' ⟶ S) :
    CoverPreserving (Scheme.zariskiTopology.over S) (Scheme.fppfTopology.over S')
      (Over.pullback f) :=
  ⟨fun hR => zariski_over_le_fppf_over S' _
    ((GrothendieckTopology.coverPreserving_overPullback _ f).cover_preserve hR)⟩

theorem picardKernel_map_mk {B : Scheme.{u}} (X : Over B) {J K : CommGroupScheme X.left}
    (j : J ⟶ K) {T T' : Over B} (f : T' ⟶ T) (R : picardKernelFiber X j T) :
    (picardKernel X j).map f.op (Quotient.mk _ R) =
      letI := kernelAction X j
      Quotient.mk _ ((FppfTorsor.QuotientObject.reindex J.toGrp K.X
        ((Over.pullback X.hom).map f)).obj R) :=
  rfl

variable {Ω : Type u} [CommRing Ω]

set_option maxHeartbeats 2000000 in
/-- Classes of the stack kernel are determined by their restrictions to affine tests. -/
theorem picardKernel_ext (Y : Over (Spec (.of Ω))) {J K : CommGroupScheme Y.left} (j : J ⟶ K)
    [IsAffineHom J.toGrp.X.hom]
    (hthin : ∀ (T : Over (Spec (.of Ω))) (R S : picardKernelFiber Y j T), Subsingleton (R ⟶ S))
    {T : Over (Spec (.of Ω))} (c₁ c₂ : (picardKernel Y j).obj (op T))
    (h : ∀ (A : CommAlgCat.{u} Ω) (g : spec A ⟶ T),
      (picardKernel Y j).map g.op c₁ = (picardKernel Y j).map g.op c₂) : c₁ = c₂ := by
  letI := kernelAction Y j
  induction c₁ using Quotient.inductionOn with | h R₁ => ?_
  induction c₂ using Quotient.inductionOn with | h R₂ => ?_
  let F := FppfTorsor.QuotientObject.quotient J.toGrp K.X
  have hst : F.IsStack (Scheme.fppfTopology.over Y.left) :=
    FppfTorsor.quotientStackStatement J.toGrp K.X
  have hsh : Presieve.IsSheaf ((Scheme.fppfTopology.over Y.left).over (family Y T))
      (F.presheafHom (S := family Y T) R₁ R₂) :=
    (isSheaf_iff_isSheaf_of_type _ _).1
      (Pseudofunctor.IsPrestack.isSheaf (F := F) (Scheme.fppfTopology.over Y.left) R₁ R₂)
  have : Functor.PreservesOneHypercovers.{u + 1} (Over.pullback Y.hom)
      (Scheme.zariskiTopology.over (Spec (.of Ω))) (Scheme.fppfTopology.over Y.left) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (coverPreserving_zariski_fppf_pullback Y.hom)
  have hP := Functor.op_comp_isSheaf_of_isSheaf_type
    (F := Over.post (X := T) (Over.pullback Y.hom))
    ((Scheme.zariskiTopology.over (Spec (.of Ω))).over T) hsh
  let P := (Over.post (X := T) (Over.pullback Y.hom)).op ⋙ F.presheafHom (S := family Y T) R₁ R₂
  have hsub : ∀ Z : Over T, Subsingleton (P.obj (op Z)) := by
    intro Z
    have := hthin Z.left
      ((FppfTorsor.QuotientObject.reindex J.toGrp K.X ((Over.pullback Y.hom).map Z.hom)).obj R₁)
      ((FppfTorsor.QuotientObject.reindex J.toGrp K.X ((Over.pullback Y.hom).map Z.hom)).obj R₂)
    change Subsingleton (ULift.{u + 1} _)
    infer_instance
  have key : ∀ Z : Over T,
      Nonempty ((FppfTorsor.QuotientObject.reindex J.toGrp K.X
        ((Over.pullback Y.hom).map Z.hom)).obj R₁ ⟶
        (FppfTorsor.QuotientObject.reindex J.toGrp K.X
        ((Over.pullback Y.hom).map Z.hom)).obj R₂) → Nonempty (P.obj (op Z)) := by
    rintro Z ⟨i⟩
    change Nonempty (ULift.{u + 1} _)
    exact ⟨⟨i⟩⟩
  let S₀ : Sieve (Over.mk (𝟙 T)) :=
    (Sieve.overEquiv (Over.mk (𝟙 T))).symm (Sieve.generate (presieve T))
  have hS₀ : S₀ ∈ ((Scheme.zariskiTopology.over (Spec (.of Ω))).over T) (Over.mk (𝟙 T)) :=
    GrothendieckTopology.overEquiv_symm_mem_over _ _ _ (generate_presieve_mem T)
  have hne : ∀ (Z : Over T) (g : Z ⟶ Over.mk (𝟙 T)), S₀ g → Nonempty (P.obj (op Z)) := by
    intro Z g hg
    obtain ⟨W, v, w, ⟨A, ⟨e⟩⟩, hvw⟩ := hg
    have hZ : (v ≫ e.inv) ≫ (e.hom ≫ w) = Z.hom := by
      rw [Category.assoc, e.inv_hom_id_assoc, hvw]
      simpa using Over.w g
    have hc : (picardKernel Y j).map Z.hom.op (Quotient.mk _ R₁) =
        (picardKernel Y j).map Z.hom.op (Quotient.mk _ R₂) := by
      rw [← hZ, op_comp, Functor.map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, h A (e.hom ≫ w)]
    rw [picardKernel_map_mk, picardKernel_map_mk] at hc
    obtain ⟨i⟩ := Quotient.exact hc
    exact key Z ⟨i.hom⟩
  let x : Presieve.FamilyOfElements P S₀.arrows := fun Z g hg => (hne Z g hg).some
  have hx : x.Compatible := fun _ _ Z _ _ _ _ _ _ _ => (hsub Z).elim _ _
  obtain ⟨t, -, -⟩ := hP S₀ hS₀ x hx
  have hid : ∀ c, (picardKernel Y j).map (𝟙 (op T)) c = c := fun c => by simp
  rw [← hid (Quotient.mk _ R₁), ← hid (Quotient.mk _ R₂)]
  exact Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm t.down⟩

end Langlands.Ngo.Hitchin
