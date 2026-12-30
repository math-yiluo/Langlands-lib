import Langlands.Endoscopy.Rigid.Global.FundamentalSquare
import Langlands.Endoscopy.Rigid.Global.ReductivePair
import Langlands.Endoscopy.Rigid.IsocrystalFactorCocycle
import Langlands.Endoscopy.Rigid.ReductiveLattice
import Langlands.Endoscopy.Rigid.YbarTorsionProof

/-! # Restricting a finite central quotient to maximal tori -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CompatibleChoices

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] {X : ReductiveObject F}
  (h : X.IsValid (AlgebraicClosure F)) (a : CompatibleChoices X.q)

/-- The same finite subgroup, viewed in the source torus. -/
def centerInTorus : X.Z ⟶ a.source.torus.toGrp :=
  (h.central.exists_hom_factor_maximalTorus h.reductive a.source.inclusion a.source.isMaximal).choose

theorem centerInTorus_comp : a.centerInTorus h ≫ a.source.inclusion = X.z :=
  (h.central.exists_hom_factor_maximalTorus h.reductive a.source.inclusion a.source.isMaximal).choose_spec

/-- The torus pair with quotient the compatible maximal torus of the quotient group. -/
def torusPair : TorusObject F :=
  ⟨X.Z, a.source.torus, a.target.torus, a.centerInTorus h, a.torusMap⟩

theorem torusPair_mono : Mono (a.torusPair h).z.hom.hom := by
  have hm : Mono ((a.centerInTorus h).hom.hom ≫ a.source.inclusion.hom.hom) := by
    rw [← Grp.comp_hom_hom, a.centerInTorus_comp]
    exact h.mono
  exact mono_of_mono (a.centerInTorus h).hom.hom a.source.inclusion.hom.hom

variable [CharZero F]

section Points

variable (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K]

local notation "A" => CommAlgCat.of F K

theorem torusPair_kernel (t : affinePoints a.source.torus.toGrp A) :
    affinePointsTarget _ (CommGroupScheme.groupHom a.torusMap) A t = 1 ↔
      t ∈ pointSubgroup K (a.centerInTorus h) := by
  have : Mono a.source.inclusion.hom.hom.left := a.source.isMaximal.2.1.mono
  have : Mono a.source.inclusion.hom.hom := Over.mono_of_mono_left _
  have : Mono a.target.inclusion.hom.hom.left := a.target.isMaximal.2.1.mono
  have : Mono a.target.inclusion.hom.hom := Over.mono_of_mono_left _
  have hk := (reductivePair_valid X h K).ker (affinePointsTarget _ a.source.inclusion A t)
  rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
    ← Grp.comp_hom_hom, a.comm, Grp.comp_hom_hom, ← Category.assoc] at hk
  rw [affinePointsTarget_apply, ← cancel_mono a.target.inclusion.hom.hom, MonObj.one_comp, hk]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, (cancel_mono a.source.inclusion.hom.hom).mp ?_⟩
    rw [affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom, a.centerInTorus_comp]
    exact hz
  · rintro ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc,
      ← Grp.comp_hom_hom, a.centerInTorus_comp]

end Points

open private YbarTorsion.torus_surjective from Langlands.Endoscopy.Rigid.YbarTorsionProof

theorem torusPair_geometric : (a.torusPair h).IsValid (AlgebraicClosure F) :=
  ⟨a.source.isMaximal.1, a.target.isMaximal.1, a.torusPair_mono h, h.finite,
    YbarTorsion.torus_surjective h a.source a.target a.torusMap a.comm,
    a.torusPair_kernel h (AlgebraicClosure F)⟩

theorem torusPair_valid : IsTorusPair (a.torusPair h) := by
  intro L _ _ _
  have hl := reductivePair_valid _ (a.torusPair_geometric h).reductiveObject_valid L
  exact ⟨a.source.isMaximal.1, a.target.isMaximal.1, a.torusPair_mono h, h.finite,
    hl.surjective, hl.ker⟩

end Langlands.Endoscopy.Rigid.Global.CompatibleChoices
