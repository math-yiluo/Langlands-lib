import Langlands.Covering.KazhdanPatterson.CoverBorelGeometry
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Aubert.General.FirstAdjointness
import Langlands.Representation.Aubert.General.JacquetCokernelTransport
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup
import Langlands.Representation.CuspidalSupport.JacquetVanishingHelpers

/-! # Frobenius reciprocity and Jacquet exactness for a covered block shape -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect (Triple trivialRadicalCharacter)
open scoped Pointwise

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape r)

/-- The covered block Jacquet functor before restricting to genuine objects. -/
abbrev kpNormalizedJacquetSmoothFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, v} ℂ σ.Extension ⥤
      SmoothRep.{0, u, v} ℂ (kpParabolicTriple σ D hn B).M := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  exact (trivialRadicalCharacter (kpParabolicTriple σ D hn B)).normalizedLocalizationFunctor

/-- Normalized Jacquet restriction for every covered block shape preserves
actual short exact sequences. -/
theorem kpNormalizedJacquetSmoothFunctor_exact :
    letI : TopologicalSpace σ.Extension := D.topology
    Derivative.Mirabolic.MapsShortExactIntertwiners
      (kpNormalizedJacquetSmoothFunctor.{u, v} σ D hn B) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  exact Aubert.General.jacquetFunctor_mapsShortExactIntertwiners
    T.isSemidirectDecomposition T.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B)

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- Normalized induction for the actual covered block parabolic is right
adjoint to normalized Jacquet restriction on genuine objects, as an
equivalence of the spaces of intertwiners. -/
def kpNormalizedFrobenius
    (X : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI : TopologicalSpace σ.Extension := D.topology
    X.obj.representation.IntertwiningMap
        ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation ≃ₗ[ℂ]
      ((kpNormalizedJacquet σ D hn ε B).obj X).obj.representation.IntertwiningMap
        τ.obj.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let T := kpParabolicTriple σ D hn B
  let d := T.isSemidirectDecomposition
  let hδ := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B)
  let i := SmoothRep.equivOfIso
    ((trivialRadicalCharacter T).normalizedInductionIso d rfl hδ τ.obj)
  let E : X.obj.representation.IntertwiningMap
        ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation ≃ₗ[ℂ]
      X.obj.representation.IntertwiningMap
        ((Aubert.General.normalizedInductionFunctor d T.closed_U).obj τ.obj).representation :=
    { toFun := fun f => i.toIntertwiningMap.comp f
      invFun := fun f => i.symm.toIntertwiningMap.comp f
      left_inv := fun f => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => i.symm_apply_apply (f x))
      right_inv := fun f => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => i.apply_symm_apply (f x))
      map_add' := fun f g => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => (i.toLinearEquiv.map_add (f x) (g x)))
      map_smul' := fun a f => Representation.IntertwiningMap.ext
        (LinearMap.ext fun x => (i.toLinearEquiv.map_smul a (f x))) }
  exact E.trans (Aubert.General.FirstAdjointness.equiv d T.closed_U hδ X.obj τ.obj)

/-- The simple inducing object is a quotient of the actual Jacquet module of
every simple subrepresentation of its normalized induction. -/
theorem kpNormalizedJacquet_hasInducingQuotient
    (X : KPGenuineSmoothRep.{u, u} σ D.topology ε)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hX : letI := D.topology; X.obj.IsIrreducible)
    (hτ : letI := D.topology; τ.obj.IsIrreducible)
    (j : letI := D.topology; X.obj.representation.IntertwiningMap
      ((kpNormalizedInduction σ D hn ε B).obj τ).obj.representation)
    (hj : letI := D.topology; Function.Injective j) :
    letI := D.topology
    SmoothRep.IsQuotient τ.obj ((kpNormalizedJacquet σ D hn ε B).obj X).obj := by
  let : TopologicalSpace σ.Extension := D.topology
  let e := kpNormalizedFrobenius σ D hn B ε X τ
  let : X.obj.representation.IsIrreducible := hX
  let : τ.obj.representation.IsIrreducible := hτ
  let : Nontrivial X.obj := CuspidalSupport.nontrivial_of_isIrreducible X.obj.representation
  have hj₀ : j ≠ 0 := by
    intro h
    exact LinearMap.ne_zero_of_injective hj
      (congrArg Representation.IntertwiningMap.toLinearMap h)
  have he₀ : e j ≠ 0 := fun h => hj₀ (e.injective (h.trans e.map_zero.symm))
  exact ⟨SmoothRep.ofHom (e j),
    (Representation.IsIrreducible.surjective_or_eq_zero (e j)).resolve_right he₀⟩

end Langlands.KazhdanPatterson
