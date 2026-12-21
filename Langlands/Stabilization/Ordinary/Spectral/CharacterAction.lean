import Langlands.Stabilization.Ordinary.Spectral.NormOneAction
import Langlands.TraceFormula.Ordinary.ProjectedTests
import Langlands.TraceFormula.Ordinary.UnitaryClass
import Langlands.Analysis.OperatorTraceProof

/-! # Multiplication of ordinary characters after central projection -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

universe v

namespace UnitaryModel

variable {J : Type*} [Group J] [TopologicalSpace J] (U : UnitaryModel.{_,v} J)

/-- Bundle the action on the irreducible subspace itself. -/
def onSpace : Representation ℂ J U.P.space where
  toFun g := (U.ρ g).restrict (fun x hx => U.P.irreducible.2.2.1 g x hx)
  map_one' := by
    ext x
    change U.ρ 1 x.val = x.val
    rw [map_one]
    rfl
  map_mul' g h := by
    ext x
    change U.ρ (g * h) x.val = U.ρ g (U.ρ h x.val)
    rw [map_mul]
    rfl

theorem continuous_onSpace (x : U.P.space) : Continuous (fun g => U.onSpace g x) :=
  (U.continuous x.val).subtype_mk _

end UnitaryModel

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : TestCompacts F G} {T : (InfiniteAdelicGroupPoints F G → ℂ) →ₗ[ℂ]
    (InfiniteAdelicGroupPoints F G → ℂ)} {c : ℂ}

local notation "H" => normOneSubgroup F G

namespace CentralDatum

variable (A : CentralDatum F G)

/-- A common lifting function for every level of projected tests. -/
def normOneSection : A.project.range →ₗ[ℂ] A.D.normOne :=
  (A.project.rangeRestrict.exists_rightInverse_of_surjective
    A.project.range_rangeRestrict).choose

theorem project_normOneSection (f : A.project.range) : A.project (A.normOneSection f) = f.val :=
  congrArg Subtype.val (DFunLike.congr_fun (A.project.rangeRestrict.exists_rightInverse_of_surjective
    A.project.range_rangeRestrict).choose_spec f)

theorem normOneSection_adelic (L : A.Level) (f : L.space) :
    A.normOneSection (L.adelic f) = L.lift f := rfl

/-- An action on the whole range of central projection, using the same section
as for tests extended from a finite set of places. -/
def projectedAction (hT : A.D.PreservesArch T) : Module.End ℂ A.project.range :=
  A.project.rangeRestrict.comp (hT.normOneAction.comp A.normOneSection)

theorem projectedAction_adelic (hT : A.D.PreservesArch T) (L : A.Level) (f : L.space) :
    (A.projectedAction hT (L.adelic f)).val = A.project (hT.normOneAction (L.lift f)) := rfl

end CentralDatum

variable [LocallyOfFiniteType G.X.hom]

namespace TestCompacts.PreservesArch

theorem integrated_normOneAction (hT : D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure] (U : UnitaryModel.{0,v} H)
    (hs : D.ArchScalar T U.onSpace c) (f : D.normOne) :
    U.integrated m (hT.normOneAction f).val = c • U.integrated m f.val := by
  apply ContinuousLinearMap.ext
  intro x
  rw [smul_apply, U.integrated_apply, U.integrated_apply]
  exact hT.integral_normOneAction hG m U.continuous_onSpace hs f x

/-- The scalar law for the character requires trace class only on the input. -/
theorem character_normOneAction (hT : D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure] (π : UnitaryClass.{0,v} H)
    (hs : D.ArchScalar T π.model.onSpace c) (f : D.normOne) (ht : π.Traceable m f.val) :
    π.Traceable m (hT.normOneAction f).val ∧
      π.character m (hT.normOneAction f).val = c * π.character m f.val := by
  unfold UnitaryClass.Traceable UnitaryClass.character
  rw [hT.integrated_normOneAction hG m π.model hs f]
  exact ⟨isTraceClass_smul c _ ht, operatorTrace_smul c _ ht⟩

end TestCompacts.PreservesArch

namespace CentralDatum

attribute [local instance] invariant finite

variable (A : CentralDatum F G)

local notation "Z" => CentralFibre.kernel (CentralDatum.Z A)
local notation "χ" => MonoidHom.comp (CentralDatum.ζ A) (CentralFibre.inclusion (CentralDatum.Z A))

omit [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem kernel_central : Z ≤ Subgroup.center H := by
  intro z hz
  exact Subgroup.mem_center_iff.mpr fun h => Subtype.ext
    (Subgroup.mem_center_iff.mp (A.central hz) h.val)

/-- Equality after projection suffices to compare integrated operators of
arbitrary norm-one lifts with the prescribed central character. -/
theorem integrated_congr (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν) (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    {f g : A.D.normOne} (he : A.project f = A.project g) :
    π.model.integrated m f.val = π.model.integrated m g.val := by
  exact CentralLift.action_eq_of_project_eq A.dz χ m π.model.isometry π.model.continuous
    π.model.P.space A.kernel_central ((π.model.hasCharacter_iff χ).mp hχ) hν
    ((CentralFibre.project_eq_iff A.Z A.dz A.ζ _ _).mp he)

/-- Any lift of the projected image gives the same scaled operator as the
chosen section, for every lift of the original projected test. -/
theorem integrated_projectedAction (hT : A.D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν) (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) {f g : A.D.normOne}
    (he : A.project g = (A.projectedAction hT (A.project.rangeRestrict f)).val) :
    π.model.integrated m g.val = c • π.model.integrated m f.val := by
  let p := A.normOneSection (A.project.rangeRestrict f)
  have hp : A.project p = A.project f := A.project_normOneSection _
  change A.project g = A.project (hT.normOneAction p) at he
  rw [A.integrated_congr m hν π hχ he, hT.integrated_normOneAction hG m π.model hs p,
    A.integrated_congr m hν π hχ hp]

/-- The multiplier law for characters on the central projection range. -/
theorem character_projectedAction (hT : A.D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν) (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) {f g : A.D.normOne} (ht : π.Traceable m f.val)
    (he : A.project g = (A.projectedAction hT (A.project.rangeRestrict f)).val) :
    π.Traceable m g.val ∧ π.character m g.val = c * π.character m f.val := by
  unfold UnitaryClass.Traceable UnitaryClass.character
  rw [A.integrated_projectedAction hT hG m hν π hχ hs he]
  exact ⟨isTraceClass_smul c _ ht, operatorTrace_smul c _ ht⟩

/-- Iteration gives the powers of the scalar used to isolate a character.
Only the initial test needs a trace-class hypothesis. -/
theorem character_projectedAction_pow (hT : A.D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν) (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) (n : ℕ) {f g : A.D.normOne} (ht : π.Traceable m f.val)
    (he : A.project g = ((A.projectedAction hT ^ n) (A.project.rangeRestrict f)).val) :
    π.Traceable m g.val ∧ π.character m g.val = c ^ n * π.character m f.val := by
  induction n generalizing g with
  | zero =>
    rw [pow_zero] at he
    change A.project g = A.project f at he
    unfold UnitaryClass.Traceable UnitaryClass.character
    rw [A.integrated_congr m hν π hχ he, pow_zero, one_mul]
    exact ⟨ht, rfl⟩
  | succ n ih =>
    let p := (A.projectedAction hT ^ n) (A.project.rangeRestrict f)
    have hp : A.project.rangeRestrict (A.normOneSection p) = p :=
      Subtype.ext (A.project_normOneSection p)
    obtain ⟨htp, hcp⟩ := ih (A.project_normOneSection p)
    rw [pow_succ', Module.End.mul_apply] at he
    have he' : A.project g = (A.projectedAction hT
        (A.project.rangeRestrict (A.normOneSection p))).val := by rw [hp]; exact he
    obtain ⟨htg, hcg⟩ := A.character_projectedAction hT hG m hν π hχ hs htp he'
    exact ⟨htg, by rw [hcg, hcp, pow_succ', mul_assoc]⟩

theorem character_level_pow (hT : A.D.PreservesArch T) (hG : IsConnectedReductive G)
    (m : Measure H) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m A.dz ν) (π : UnitaryClass.{0,v} H) (hχ : π.HasCharacter χ)
    (hs : A.D.ArchScalar T π.model.onSpace c) (n : ℕ)
    {L L' : A.Level} (f : L.space) (g : L'.space) (ht : π.Traceable m (L.lift f).val)
    (he : L'.adelic g = (A.projectedAction hT ^ n) (L.adelic f)) :
    π.Traceable m (L'.lift g).val ∧
      π.character m (L'.lift g).val = c ^ n * π.character m (L.lift f).val := by
  apply A.character_projectedAction_pow hT hG m hν π hχ hs n ht
  have hf : A.project.rangeRestrict (L.lift f) = L.adelic f := Subtype.ext (L.project_lift f)
  rw [L'.project_lift, hf, he]

end CentralDatum
end Langlands.TraceFormula.Ordinary
