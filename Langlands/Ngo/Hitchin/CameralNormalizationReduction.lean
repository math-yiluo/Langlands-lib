import Langlands.Ngo.Hitchin.CameralNormalization
import Langlands.Ngo.Hitchin.CameralReducedProof
import Langlands.AlgebraicGeometry.ClosedFibreOpenIntegrality
import Langlands.AlgebraicGeometry.SmoothPureDimensionProof
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange

/-! # The cameral family on the generically regular open -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.GroupScheme
open scoped AlgebraicGeometry

universe u

namespace Langlands.Ngo.Hitchin

section RegularFiber

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
    (rs : C.left.Opens) (a : Parameter X C A) (s : A.left)

/-- The regular semisimple locus in the curve over the residue field at `s`. -/
noncomputable def regularOpenFiber : ((projection X A).fiber s).Opens :=
  (projection X A).fiberι s ⁻¹ᵁ regularOpen X rs a

/-- Meeting the regular open over a parameter is equivalent to nonemptiness
on its residue-field fibre. -/
theorem mem_genericallyRegular_iff_nonempty_regularOpenFiber [Smooth X.hom] :
    s ∈ genericallyRegular X rs a ↔
      (regularOpenFiber X rs a s : Set ((projection X A).fiber s)).Nonempty := by
  rw [mem_genericallyRegular]
  constructor
  · rintro ⟨y, hy, hys⟩
    obtain ⟨z, rfl⟩ := ((projection X A).range_fiberι s).ge (show
      y ∈ projection X A ⁻¹' {s} from hys)
    exact ⟨z, hy⟩
  · rintro ⟨z, hz⟩
    exact ⟨(projection X A).fiberι s z, hz, ((projection X A).range_fiberι s).le ⟨z, rfl⟩⟩

/-- For a smooth geometrically connected family, generic regularity is
equivalent to density of the regular semisimple locus on the fibre. -/
theorem mem_genericallyRegular_iff_dense_regularOpenFiber [Smooth X.hom]
    [GeometricallyConnected X.hom] :
    s ∈ genericallyRegular X rs a ↔
      Dense (regularOpenFiber X rs a s : Set ((projection X A).fiber s)) := by
  have : GeometricallyIntegral (projection X A) :=
    geometricallyIntegral_of_smooth_geometricallyConnected _
  rw [mem_genericallyRegular_iff_nonempty_regularOpenFiber]
  exact ⟨(regularOpenFiber X rs a s).isOpen.dense, Dense.nonempty⟩

end RegularFiber

/-- A parameter regular somewhere in each fibre defines a generically étale
curve cover over its entire base. -/
theorem cameralCover_isGenericallyEtaleCurveCover {B : Scheme.{u}} (X : Over B)
    [SmoothOfRelativeDimension 1 X.hom] [GeometricallyConnected X.hom]
    (hX : StacksIsProjective X.hom) {A : Over B} {T C : Over X.left}
    (π : T ⟶ C) [IsFinite π.left] [Flat π.left] [Surjective π.left]
    (rs : C.left.Opens) [Etale (π.left ∣_ rs)] (a : Parameter X C A) :
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    genericallyRegular X rs a = ⊤ →
    IsGenericallyEtaleCurveCover (cameralCover X π a).hom (projection X A) := by
  intro ha
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  refine ⟨hX.pullback_fst A.hom, inferInstance, ?_, inferInstance, inferInstance,
    inferInstanceAs (Surjective (pullback.snd π.left a.left)), regularOpen X rs a,
    CameralReducedProof.etale_restrict_pullbackSnd π.left a.left rs, ?_⟩
  · exact (SchemeFiberGeometry.nonemptyGeometricallyConnectedPureDimensionFibers_iff
      (projection X A)).mpr ⟨inferInstance, smoothPureDimension.2 _ _ _ 1 inferInstance⟩
  · intro s
    exact (mem_genericallyRegular_iff_dense_regularOpenFiber X rs a s).mp (by simp [ha])

/-- Relative equivariant normalization applied to the restricted family gives
fine moduli for simultaneous cameral normalizations. -/
theorem cameralNormalization_of_relativeEquivariantNormalization
    (relative : RelativeEquivariantNormalizationStatement.{u}) :
    CameralNormalizationStatement.{u} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ W _ _ ρ hπ a
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let c := regularParameter X rs a
  have hc := cameralCover_isGenericallyEtaleCurveCover X hX π rs c
    (genericallyRegular_regularParameter X rs a)
  refine ⟨hc, ?_⟩
  have : IsNoetherian A.left :=
    { __ := LocallyOfFiniteType.isLocallyNoetherian A.hom
      __ := QuasiCompact.compactSpace_of_compactSpace A.hom }
  have : IsNoetherian U.left := by
    change IsNoetherian (genericallyRegular X rs a).toScheme
    exact
      { toIsLocallyNoetherian := inferInstance
        toCompactSpace := isCompact_iff_compactSpace.mp
          (TopologicalSpace.NoetherianSpace.isCompact (genericallyRegular X rs a : Set A.left)) }
  have : LocallyOfFiniteType U.hom :=
    inferInstanceAs (LocallyOfFiniteType ((genericallyRegular X rs a).ι ≫ A.hom))
  let W' := (baseChange (family X U).hom).obj W
  have : IsFinite W'.X.hom :=
    inferInstanceAs (IsFinite (pullback.snd W.X.hom (family X U).hom))
  have : Etale W'.X.hom :=
    inferInstanceAs (Etale (pullback.snd W.X.hom (family X U).hom))
  obtain ⟨N, p, M, hp, hft, hqc, hM, hbij⟩ := relative _ _ U.left
    (cameralCover X π c).hom (projection X U) W' (cameralAction X c ρ π hπ) hc
  exact ⟨N, p, M, hM, hp, hft, hqc, inferInstance, inferInstance, hbij⟩

end Langlands.Ngo.Hitchin
