import Langlands.Endoscopy.Rigid.Global.TateCocycle
import Langlands.Galois.RestrictedRamification.Localization
import Langlands.ClassFieldTheory.Global.IdeleSemilocal
import Langlands.ClassFieldTheory.Global.LocalCocycleMap
import Langlands.Global.AdelicFunctoriality.LocalDegree

/-! # The chosen finite decomposition group and the completed extension

Identify the local quotient at a rigid index with the automorphisms of the
completion singled out by the chosen embedding of algebraic closures.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField IsDedekindDomain Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "E" => i.field

/-- The decomposition homomorphism with target the actual Galois group of the level. -/
abbrev toGal (v : Place F) : (i.atPlace ι v).Quot →* Gal(E/F) :=
  i.galEquiv.toMonoidHom.comp (i.incl ι v)

theorem toGal_injective (v : Place F) : Function.Injective (i.toGal ι v) :=
  i.galEquiv.injective.comp (i.incl_injective ι v)

theorem toGal_mk (v : Place F) (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : E) : (i.toGal ι v (QuotientGroup.mk σ) x : AlgebraicClosure F) = decomp ι v σ x :=
  quotientEquivGal_mk_apply i.level.subgroup (decomp ι v σ) x

variable (v : HeightOneSpectrum (𝓞 F))

/-- The finite place of the level field cut out by the chosen embedding. -/
abbrev finiteAbove : FinitePlacesAbove E v :=
  placeOfAlgHom ((ι.finite v).comp i.field.val)

local notation "w" => Subtype.val (i.finiteAbove ι v)
local notation "Fv" => v.adicCompletion F
local notation "Ew" => HeightOneSpectrum.adicCompletion E w
local notation "D" => Level.Quot (i.atPlace ι (Sum.inr v))

/-- The induced embedding of the completed level field. -/
abbrev finiteEmbedding : Ew →ₐ[Fv] AlgebraicClosure Fv :=
  completionEmbeddingOfAlgHom ((ι.finite v).comp i.field.val)

theorem finiteEmbedding_apply (x : E) :
    i.finiteEmbedding ι v (algebraMap E Ew x) = ι.finite v x :=
  completionEmbeddingOfAlgHom_algebraMap _ x

/-- Absolute local restriction to the chosen completion. -/
def finiteRestriction : Gal(AlgebraicClosure Fv/Fv) →* CompletionGalois v w :=
  letI := isGalois_adicCompletion v w
  (Galois.decompositionHom Fv (i.finiteEmbedding ι v)).toMonoidHom

theorem finiteRestriction_apply (σ : Gal(AlgebraicClosure Fv/Fv)) (x : Ew) :
    i.finiteEmbedding ι v (i.finiteRestriction ι v σ x) = σ (i.finiteEmbedding ι v x) := by
  let _ := isGalois_adicCompletion v w
  exact Galois.decompositionHom_apply (i.finiteEmbedding ι v) σ x

theorem finiteRestriction_surjective : Function.Surjective (i.finiteRestriction ι v) := by
  intro τ
  obtain ⟨σ, hσ⟩ := exists_algEquiv_comp_eq (v := v) (i.finiteEmbedding ι v)
    ((i.finiteEmbedding ι v).comp τ.toAlgHom)
  refine ⟨σ, AlgEquiv.ext fun x => (i.finiteEmbedding ι v).injective ?_⟩
  exact (i.finiteRestriction_apply ι v σ x).trans (hσ x).symm

theorem toGal_finite (σ : Gal(AlgebraicClosure Fv/Fv)) :
    i.toGal ι (.inr v) (QuotientGroup.mk σ) =
      FundamentalClass.decompositionHom v w (i.finiteRestriction ι v σ) := by
  apply AlgEquiv.ext
  intro x
  apply (ι.finite v).injective.comp i.field.val.injective
  change ι.finite v (i.toGal ι (.inr v) (QuotientGroup.mk σ) x) =
    ι.finite v (FundamentalClass.decompositionHom v w (i.finiteRestriction ι v σ) x)
  refine (congrArg (ι.finite v) (i.toGal_mk ι (.inr v) σ x)).trans ?_
  refine (Galois.decompositionHom_apply (ι.finite v) σ x).trans ?_
  symm
  rw [← i.finiteEmbedding_apply ι v, algebraMap_decompositionHom,
    finiteRestriction_apply, finiteEmbedding_apply]

theorem toGal_range :
    (i.toGal ι (.inr v)).range = (FundamentalClass.decompositionHom v w).range := by
  ext g
  constructor
  · rintro ⟨d, rfl⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective d
    exact ⟨_, (i.toGal_finite ι v σ).symm⟩
  · rintro ⟨τ, rfl⟩
    obtain ⟨σ, rfl⟩ := i.finiteRestriction_surjective ι v τ
    exact ⟨_, i.toGal_finite ι v σ⟩

/-- The local quotient is the Galois group of the chosen completed extension. -/
def finiteDecomposition : D ≃* CompletionGalois v w :=
  (MonoidHom.ofInjective (i.toGal_injective ι (.inr v))).trans
    ((MulEquiv.subgroupCongr (i.toGal_range ι v)).trans
      (MonoidHom.ofInjective (decompositionHom_injective v w)).symm)

theorem finiteDecomposition_spec (d : D) :
    FundamentalClass.decompositionHom v w (i.finiteDecomposition ι v d) = i.toGal ι (.inr v) d :=
  MonoidHom.apply_ofInjective_symm (decompositionHom_injective v w)
    ((MulEquiv.subgroupCongr (i.toGal_range ι v))
      (MonoidHom.ofInjective (i.toGal_injective ι (.inr v)) d))

theorem finiteDecomposition_mk (σ : Gal(AlgebraicClosure Fv/Fv)) :
    i.finiteDecomposition ι v (QuotientGroup.mk σ) = i.finiteRestriction ι v σ := by
  apply decompositionHom_injective v w
  rw [finiteDecomposition_spec, toGal_finite]

end Langlands.Endoscopy.Rigid.Global.Index
