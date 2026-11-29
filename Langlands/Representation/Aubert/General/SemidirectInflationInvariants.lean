import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Category.SmoothPartAdjunction
import Langlands.Representation.Induction.QuotientInflationInvariants
import Langlands.Representation.Mirabolic.MixedProducts
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Inflation and invariants for a semidirect decomposition

The Hom calculation after Renard VI.9.7 passes from parabolic intertwiners
out of the inflation of a smooth Levi representation to Levi intertwiners
into the unipotent invariants. The quotient adjunction realizes this passage
with an algebraic parabolic target. Smoothing on the Levi side gives the
right adjoint on smooth Levi representations.
-/

noncomputable section

open CategoryTheory

namespace Langlands.Aubert.General.IsSemidirectDecomposition

universe uG uV

variable {G : Type uG} [Group G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U)

/-- The quotient identification underlying the Levi projection. -/
def leviQuotientEquiv :
    letI := h.normal
    P ⧸ U.subgroupOf P ≃* M :=
  letI := h.normal
  h.isComplement'.QuotientMulEquiv.trans (Subgroup.subgroupOfEquivOfLe h.levi_le)

/-- A Levi element represents its inverse image under the quotient identification. -/
theorem leviQuotientEquiv_symm_apply (m : M) :
    letI := h.normal
    h.leviQuotientEquiv.symm m =
      QuotientGroup.mk' (U.subgroupOf P) (Subgroup.inclusion h.levi_le m) := by
  let normal := h.normal
  apply h.leviQuotientEquiv.injective
  rw [MulEquiv.apply_symm_apply]
  exact (h.projection_levi m).symm

/-- The unipotent invariants with the action of the Levi quotient transported to `M`. -/
def leviInvariantsFunctor : Rep.{uV} ℂ P ⥤ Rep.{uV} ℂ M :=
  letI := h.normal
  Rep.quotientToInvariantsFunctor ℂ (U.subgroupOf P) ⋙
    Rep.resFunctor h.leviQuotientEquiv.symm.toMonoidHom

/-- Algebraic inflation along the Levi projection is left adjoint to unipotent invariants. -/
def leviInflationInvariantsAdjunction :
    Rep.resFunctor.{uV} (k := ℂ) h.projection ⊣ h.leviInvariantsFunctor :=
  letI := h.normal
  Induction.quotientInflationInvariantsAdjunction (U.subgroupOf P) h.leviQuotientEquiv

section Smooth

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Inflation of a smooth Levi representation is left adjoint to the smooth
part of the Levi action on the unipotent invariants of an algebraic representation. -/
def inflationSmoothInvariantsAdjunction :
    inflationFunctor.{uG, uV} h ⊣
      h.leviInvariantsFunctor ⋙ SmoothRep.smoothPartFunctor ℂ M :=
  (SmoothRep.toRepSmoothPartAdjunction ℂ M).comp h.leviInflationInvariantsAdjunction

variable (hp : Continuous h.projection)

private def smoothInflationForgetIso :
    inflationFunctor.{uG, uV} h ≅
      MixedProductTensor.pullbackFunctor h.projection hp ⋙ SmoothRep.toRep :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- On smooth parabolic representations the same adjunction uses smooth pullback. -/
def smoothInflationInvariantsAdjunction :
    (MixedProductTensor.pullbackFunctor h.projection hp :
      SmoothRep.{0, uG, uV} ℂ M ⥤ SmoothRep.{0, uG, uV} ℂ P) ⊣
      SmoothRep.toRep ⋙ (h.leviInvariantsFunctor ⋙ SmoothRep.smoothPartFunctor ℂ M) :=
  h.inflationSmoothInvariantsAdjunction.restrictFullyFaithful
    (Functor.FullyFaithful.id _)
    (ObjectProperty.fullyFaithfulι (smoothRepProperty ℂ P))
    ((Functor.leftUnitor _).trans (h.smoothInflationForgetIso hp))
    (Functor.rightUnitor _).symm

/-- Taking smooth Levi invariants gives the same result with or without prior
parabolic smoothing. -/
def smoothLeviInvariantsIso :
    (SmoothRep.smoothPartFunctor ℂ P ⋙
      (SmoothRep.toRep ⋙ (h.leviInvariantsFunctor ⋙ SmoothRep.smoothPartFunctor ℂ M))) ≅
        h.leviInvariantsFunctor.{uG, uV} ⋙ SmoothRep.smoothPartFunctor ℂ M :=
  Adjunction.rightAdjointUniq
    (((h.smoothInflationInvariantsAdjunction hp).comp
      (SmoothRep.toRepSmoothPartAdjunction ℂ P)).ofNatIsoLeft (h.smoothInflationForgetIso hp).symm)
    h.inflationSmoothInvariantsAdjunction

end Smooth

end Langlands.Aubert.General.IsSemidirectDecomposition
