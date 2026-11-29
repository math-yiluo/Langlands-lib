import Langlands.GroupScheme.Descent.FpqcInvariantOpenQuotient
import Langlands.AlgebraicGeometry.SmoothDvrFibreDenseAffineOpen
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFinitenessProof
import Mathlib.AlgebraicGeometry.Noetherian

/-! # An affine fibre-dense open in an effective open over a DVR -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace.ActionQuotientFiniteness
  (quasiCompact_descendsAlong_surjective_inf_quasiCompact)

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Descent.InvariantOpenQuotient

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {S : Scheme.{u}} [IsAffine S] {p : S ⟶ Spec (CommRingCat.of R)}
  {G : GroupScheme S} {D : Datum p G} {W : G.X.left.Opens}
  (Q : InvariantOpenQuotient D W) [Flat p] [Surjective p] [QuasiCompact p]
  [Smooth G.X.hom] [IsSeparated G.X.hom] [NoetherianSpace G.X.left]

include Q in
/-- An effective invariant open over the cover contains an affine fibre-dense
invariant subopen with a cartesian quotient. -/
theorem exists_fibreDense_affineOpen (hp : Function.Injective p) :
    ∃ V : G.X.left.Opens, V ≤ W ∧ IsAffineOpen V ∧
      FibreGenerizationDense (W.ι ≫ G.X.hom) (W.ι ⁻¹' (V : Set G.X.left)) ∧
      Nonempty (InvariantOpenQuotient D V) := by
  let P : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hP : P p := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have : Smooth Q.obj.hom := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Smooth) Q.square hP inferInstance
  have : IsSeparated Q.obj.hom := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @IsSeparated) Q.square hP inferInstance
  have : NoetherianSpace W.toScheme := W.ι.isOpenEmbedding.isInducing.noetherianSpace
  let := quasiCompact_descendsAlong_surjective_inf_quasiCompact
  have : QuasiCompact Q.obj.hom := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @QuasiCompact) (Q := @Surjective ⊓ @QuasiCompact) Q.square
    ⟨inferInstance, inferInstance⟩ (quasiCompact_of_noetherianSpace_source _)
  have : IsAffineHom Q.proj := MorphismProperty.of_isPullback (P := @IsAffineHom) Q.square
    inferInstance
  let U := smoothDvrFibreDenseAffineOpen R Q.obj.left Q.obj.hom
  let V := W.ι ''ᵁ Q.proj ⁻¹ᵁ U.val
  refine ⟨V, W.ι_image_le _, (U.property.1.preimage Q.proj).image_of_isOpenImmersion W.ι,
    ?_, ⟨Q.restrictOpen U.val⟩⟩
  intro x
  obtain ⟨z, hz, hzb, hzx⟩ := U.property.2 (Q.proj x)
  obtain ⟨y, hyx, hyz⟩ := Flat.generalizingMap Q.proj hzx
  have hU : y ∈ Q.proj ⁻¹ᵁ U.val := by
    change Q.proj y ∈ U.val
    rwa [hyz]
  have hw (w : W.toScheme) : p ((W.ι ≫ G.X.hom) w) = Q.obj.hom (Q.proj w) :=
    congrArg (fun f : W.toScheme ⟶ Spec (CommRingCat.of R) ↦ f w) Q.square.w
  refine ⟨y, ⟨y, hU, rfl⟩, hp ?_, hyx⟩
  rw [hw, hw, hyz, hzb]

end Langlands.GroupScheme.Descent.InvariantOpenQuotient
