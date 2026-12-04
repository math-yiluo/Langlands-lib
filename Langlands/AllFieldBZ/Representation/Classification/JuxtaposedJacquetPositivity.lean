import Langlands.AllFieldBZ.Representation.CuspidalSupport.MinimalJacquetProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.NonassociatedJacquetSubquotientsProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.JacquetSubquotientProof
import Langlands.AllFieldBZ.Representation.CuspidalSupport.JacquetLengthDetector
import Langlands.Representation.Classification.JuxtaposedJacquetPositivity

/-! Nonzero uniform Jacquet modules of step quotients inside a quasicuspidal induction. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

open Representation CategoryTheory

namespace Langlands.AllFieldBZ.Classification.JuxtaposedShuffle

open Langlands.GeneralLinear
open Langlands.CuspidalSupport (IsLeviQuasicuspidal LevisAssociated)
open Langlands.AllFieldBZ.CuspidalSupport.JacquetLength (subtypeMap subtypeMap_injective stepQuotient)
open LocalFieldPackage.TopologicalData
open Langlands.Classification.JuxtaposedShuffle (eq_uniform_of_levisAssociated)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
  {m r : ℕ} (hr : 0 < r)

/-- Every nonzero smooth subquotient of the normalized induction of quasicuspidal
data on the uniform shape has a nonzero normalized Jacquet module along that
shape. -/
theorem nontrivial_jacquet_of_isSubquotient :
    letI := T.topology
    ∀ (σ : SmoothRep.{0, uF, uV} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier)),
      IsLeviQuasicuspidal _ σ.representation →
      ∀ Q : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier),
        SmoothRep.IsSubquotient Q
          ((T.normalizedParabolicInductionFunctor (BlockShape.uniform m r hr)).obj σ) →
        Nontrivial Q →
          Nontrivial ((BlockShape.uniform m r hr).JacquetModule Q.representation) := by
  let := T.topology
  intro σ hσ Q hQ hnt
  obtain ⟨C, hJ, hJq⟩ := Langlands.AllFieldBZ.CuspidalSupport.minimalNonzeroJacquet.{uF,max uF uV} F T _ Q hnt
  by_cases hC : LevisAssociated (F := F.Carrier) (BlockShape.uniform m r hr) C
  · obtain rfl := eq_uniform_of_levisAssociated hr hC
    exact hJ
  · exfalso
    have hsub := Langlands.AllFieldBZ.CuspidalSupport.normalizedJacquetSubquotient.{uF,max uF uV}
      F T _ C _ _ hQ
    have hzero := Langlands.AllFieldBZ.CuspidalSupport.nonassociatedJacquetSubquotients.{uF,uV}
      F T _ _ C σ hσ hC _ hsub hJq
    exact not_subsingleton _ hzero

/-- If `π` embeds into the normalized induction of quasicuspidal data on the
uniform shape, every nonzero step quotient of `π` has a nonzero normalized
Jacquet module along that shape. -/
theorem nontrivial_jacquet_stepQuotient
    (σ : letI := T.topology
      SmoothRep.{0, uF, uV} ℂ ((BlockShape.uniform m r hr).Levi F.Carrier))
    (hσ : letI := T.topology; IsLeviQuasicuspidal _ σ.representation)
    {V : Type (max uF uV)} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GeneralLinear (m * r) F.Carrier) V}
    (i : letI := T.topology; π.IntertwiningMap
      (T.normalizedParabolicInduced (BlockShape.uniform m r hr) σ.representation))
    (hi : Function.Injective i) :
    ∀ X Y : Subrepresentation π, X ≤ Y →
      Nontrivial (Y.toSubmodule ⧸ X.toSubmodule.comap Y.toSubmodule.subtype) →
        Nontrivial ((BlockShape.uniform m r hr).JacquetModule (stepQuotient X Y)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (m * r)
  intro X Y _ hnt
  let A := (T.normalizedParabolicInductionFunctor (BlockShape.uniform m r hr)).obj σ
  have hA : IsSmooth
      (T.normalizedParabolicInduced (BlockShape.uniform m r hr) σ.representation) :=
    T.isSmooth_normalizedParabolicInduced _ σ.representation
  have hπ : IsSmooth π := isSmooth_of_injective i hi hA
  have hY : IsSmooth Y.toRepresentation :=
    isSmooth_of_injective (subtypeMap Y) (subtypeMap_injective Y) hπ
  let qY : Y.toRepresentation.IntertwiningMap (stepQuotient X Y) :=
    { toLinearMap := (X.toSubmodule.comap Y.toSubmodule.subtype).mkQ
      isIntertwining' := fun _ => rfl }
  have hqY : Function.Surjective qY := Submodule.mkQ_surjective _
  have hQ : IsSmooth (stepQuotient X Y) := isSmooth_of_surjective qY hqY hY
  let Ys : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier) :=
    SmoothRep.of _ hY
  let Qs : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (m * r) F.Carrier) :=
    SmoothRep.of _ hQ
  have hsub : SmoothRep.IsSubquotient Qs A :=
    SmoothRep.isSubquotient_iff_exists.mpr
      ⟨Ys, SmoothRep.ofHom (A := Ys) (B := A) (i.comp (subtypeMap Y)),
        SmoothRep.ofHom (A := Ys) (B := Qs) qY,
        hi.comp (subtypeMap_injective Y), hqY⟩
  exact nontrivial_jacquet_of_isSubquotient T hr σ hσ Qs hsub hnt

end Langlands.AllFieldBZ.Classification.JuxtaposedShuffle
