import Langlands.Covering.KazhdanPatterson.RefinedCoverModulus
import Langlands.Representation.Aubert.General.JacquetCoinvariantModel
import Langlands.Representation.Aubert.General.JacquetFiniteGeneration
import Langlands.Representation.Clifford.CoatomQuotient
import Langlands.Representation.Exponents.JacquetExponentRestriction
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # The smooth Jacquet representation of a covered refinement -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)
open ClosedSemidirect

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "C" => B.flatten S
local notation "M" => leviPreimage B σ
local notation "L" => (leviPreimage C σ).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn (fun a => Subtype.ext a.property) σ
local notation "T" => kpParabolicTriple σ D hn C
local notation "d" => refinedCoveredDecomposition B S σ D hn

theorem isClosed_coveredLevi :
    letI : TopologicalSpace σ.Extension := D.topology
    IsClosed (M : Set σ.Extension) :=
  letI : TopologicalSpace σ.Extension := D.topology
  (B.isClosed_leviSubgroup F).preimage D.continuous_projection

/-- Local compactness of the covered Levi in its induced topology. -/
theorem coveredLeviLocallyCompactSpace :
    letI : TopologicalSpace σ.Extension := D.topology
    LocallyCompactSpace M := by
  let : TopologicalSpace σ.Extension := D.topology
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact (isClosed_coveredLevi B σ D).locallyCompactSpace

/-- The inverse half-modulus for the actual relative radical. -/
def refinedCoveredJacquetCharacter :
    letI : TopologicalSpace σ.Extension := D.topology
    L →* ℂˣ := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  exact HaarModulus.closedInverseHalfCharacter R ((T).closed_U.preimage continuous_subtype_val)
    L (d).levi_le_normalizer

/-- The normalized Jacquet functor acting on the fine Levi as a subgroup
of the coarse covered Levi. -/
def refinedCoveredJacquetFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, v} ℂ M ⥤ SmoothRep.{0, u, v} ℂ L := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  exact jacquetFunctor d ((T).closed_U.preimage continuous_subtype_val)

/-- Transport the normalized relative Jacquet action to the fine Levi
viewed as an actual subgroup of the ambient cover. -/
def refinedCoveredFineJacquetFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, v} ℂ M ⥤ SmoothRep.{0, u, v} ℂ (leviPreimage C σ) := by
  letI : TopologicalSpace σ.Extension := D.topology
  exact refinedCoveredJacquetFunctor B S σ D hn ⋙
    SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)).symm

/-- Acting on ordinary radical coinvariants gives the same smooth
Jacquet representation with the relative normalizing character. -/
def refinedCoveredJacquetCoinvariantEquiv
    (A : letI : TopologicalSpace σ.Extension := D.topology; SmoothRep.{0, u, v} ℂ M) :
    letI : TopologicalSpace σ.Extension := D.topology
    Representation.Equiv ((refinedCoveredJacquetFunctor B S σ D hn).obj A).representation
      (Jacquet.characterTwistedAction A.representation R L (d).levi_le_normalizer
        (refinedCoveredJacquetCharacter B S σ D hn)) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  exact normalizedJacquetCoinvariantEquiv R L ((T).closed_U.preimage continuous_subtype_val)
    (d).levi_le_normalizer A

/-- Jacquet restriction in a compact relative parabolic quotient takes
an irreducible coarse representation to a finitely generated fine action. -/
theorem refinedCoveredJacquet_finite_asModule
    (A : letI : TopologicalSpace σ.Extension := D.topology; SmoothRep.{0, u, v} ℂ M)
    (hA : letI : TopologicalSpace σ.Extension := D.topology; A.IsIrreducible) :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient ((T).P.subgroupOf M)) →
    Module.Finite (MonoidAlgebra ℂ L)
      (Jacquet.characterTwistedAction A.representation R L (d).levi_le_normalizer
        (refinedCoveredJacquetCharacter B S σ D hn)).asModule := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  intro hcompact
  let : CompactSpace (Induction.LeftQuotient ((T).P.subgroupOf M)) := hcompact
  have : Module.Finite (MonoidAlgebra ℂ L)
      ((refinedCoveredJacquetFunctor B S σ D hn).obj A).representation.asModule :=
    JacquetFiniteGeneration.finite_of_hasFiniteLength_of_compactQuotient d
      ((T).closed_U.preimage continuous_subtype_val) A (SmoothRep.hasFiniteLength_of_isIrreducible hA)
  let e := refinedCoveredJacquetCoinvariantEquiv B S σ D hn A
  let f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ e.toIntertwiningMap
  exact Module.Finite.of_surjective f e.surjective

/-- The genuine normalized Jacquet action in an individual block,
expressed on ordinary radical coinvariants. -/
def kpNormalizedJacquetCoinvariantEquiv
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (A : KPGenuineSmoothRep.{v, u} σ D.topology ε) :
    letI : TopologicalSpace σ.Extension := D.topology
    let T₀ := kpParabolicTriple σ D hn B
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    Representation.Equiv ((kpNormalizedJacquet σ D hn ε B).obj A).obj.representation
      (Jacquet.characterTwistedAction A.obj.representation T₀.U T₀.M T₀.normalizes T₀.inverseHalfModulus) := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact normalizedLocalizationCoinvariantEquiv (kpParabolicTriple σ D hn B)
    (trivialRadicalCharacter (kpParabolicTriple σ D hn B)) rfl A.obj

/-- The inverse half-modulus in an individual covered block. -/
def kpBlockJacquetCharacter : leviPreimage B σ →* ℂˣ := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  exact (kpParabolicTriple σ D hn B).inverseHalfModulus

local notation "χ" => refinedCoveredJacquetCharacter B S σ D hn

/-- Regard an element of the ambient center as a point of the fine Levi
inside the coarse Levi. -/
def refinedJacquetCenterElement (z : Subgroup.center σ.Extension) : L :=
  ⟨⟨z.val, center_le_leviPreimage B σ z.property⟩, center_le_leviPreimage C σ z.property⟩

/-- Jacquet normalization preserves the ambient center's scalar action. -/
theorem refinedCoveredJacquet_center_smul
    (A : letI : TopologicalSpace σ.Extension := D.topology; SmoothRep.{0, u, v} ℂ M)
    (z : Subgroup.center σ.Extension) (b : ℂ)
    (hb : letI : TopologicalSpace σ.Extension := D.topology;
      ∀ w, A.representation (refinedJacquetCenterElement B S σ z).val w = b • w) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ x, Jacquet.characterTwistedAction A.representation R L (d).levi_le_normalizer χ
      (refinedJacquetCenterElement B S σ z) x = b • x := by
  let : TopologicalSpace σ.Extension := D.topology
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  have hz : (refinedJacquetCenterElement B S σ z).val ∈ Subgroup.center M := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp z.property x.val
  have hχ : χ (refinedJacquetCenterElement B S σ z) = 1 :=
    closedInverseHalfCharacter_eq_one_of_mem_center R L ((T).closed_U.preimage continuous_subtype_val)
      (d).levi_le_normalizer (refinedJacquetCenterElement B S σ z) hz
  have key : (Jacquet.characterTwistedAction A.representation R L (d).levi_le_normalizer χ
        (refinedJacquetCenterElement B S σ z)) ∘ₗ Jacquet.mk A.representation R =
      (b • LinearMap.id) ∘ₗ Jacquet.mk A.representation R := by
    apply LinearMap.ext
    intro w
    have h1 := Jacquet.characterTwistedAction_mk A.representation R L (d).levi_le_normalizer χ
      (refinedJacquetCenterElement B S σ z) w
    have e1 : ((χ (refinedJacquetCenterElement B S σ z) : ℂˣ) : ℂ) = 1 := by
      rw [hχ, Units.val_one]
    exact h1.trans ((congrArg (· • Jacquet.mk A.representation R
        (A.representation (refinedJacquetCenterElement B S σ z).val w)) e1).trans
      ((one_smul ℂ _).trans ((congrArg (Jacquet.mk A.representation R) (hb w)).trans
        (map_smul (Jacquet.mk A.representation R) b w))))
  intro x
  exact LinearMap.congr_fun (Representation.Coinvariants.hom_ext key) x

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (τ : KPGenuineLeviSmoothRep.{v, u} σ D.topology ε B)

local notation "J" => Jacquet.characterTwistedAction τ.obj.representation R L (d).levi_le_normalizer χ

/-- The quotient of the covered relative Jacquet action by an invariant
subspace is smooth and genuine on the actual fine Levi. -/
def refinedCoveredJacquetGenuineQuotient
    (V : letI : TopologicalSpace σ.Extension := D.topology; Subrepresentation J) :
    KPGenuineLeviSmoothRep.{v, u} σ D.topology ε C := by
  letI : TopologicalSpace σ.Extension := D.topology
  let J' := (refinedCoveredJacquetFunctor B S σ D hn).obj τ.obj
  let eJ := refinedCoveredJacquetCoinvariantEquiv B S σ D hn τ.obj
  have hjs : IsSmooth J := isSmooth_of_surjective eJ.toIntertwiningMap eJ.surjective J'.isSmooth
  let q := Clifford.quotientIntertwining V
  have hqs : IsSmooth V.quotient :=
    isSmooth_of_surjective q (Clifford.quotientIntertwining_surjective V) hjs
  let e := (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)).symm
  let X := SmoothRep.of (V.quotient.comp e.toMonoidHom) (isSmooth_comp
    e.toMonoidHom e.continuous hqs)
  refine ⟨X, fun a v => ?_⟩
  let z : Subgroup.center σ.Extension :=
    ⟨NormalizedTwoCocycle.Extension.inl σ a, σ.inl_mem_center a⟩
  have hc := refinedCoveredJacquet_center_smul B S σ D hn τ.obj z (ε.val a : ℂ) (τ.property a)
  have key : V.quotient (refinedJacquetCenterElement B S σ z) ∘ₗ q.toLinearMap =
      ((ε.val a : ℂ) • LinearMap.id) ∘ₗ q.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (q.isIntertwining' (refinedJacquetCenterElement B S σ z)) x).symm.trans
      ((congrArg q.toLinearMap (hc x)).trans (map_smul q.toLinearMap _ x))
  exact LinearMap.congr_fun
    ((LinearMap.cancel_right (Clifford.quotientIntertwining_surjective V)).mp key) v

/-- The quotient map from the actual normalized relative Jacquet module
to the genuine quotient on the fine Levi. -/
def refinedCoveredJacquetGenuineQuotientHom
    (V : letI : TopologicalSpace σ.Extension := D.topology; Subrepresentation J) :
    letI : TopologicalSpace σ.Extension := D.topology
    (refinedCoveredFineJacquetFunctor B S σ D hn).obj τ.obj ⟶
      (refinedCoveredJacquetGenuineQuotient B S σ D hn ε τ V).obj := by
  letI : TopologicalSpace σ.Extension := D.topology
  let e := refinedCoveredJacquetCoinvariantEquiv B S σ D hn τ.obj
  let q := (Clifford.quotientIntertwining V).comp e.toIntertwiningMap
  let γ := (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)).symm
  exact SmoothRep.ofHom ⟨q.toLinearMap, fun z => q.isIntertwining' (γ z)⟩

theorem refinedCoveredJacquetGenuineQuotientHom_surjective
    (V : letI : TopologicalSpace σ.Extension := D.topology; Subrepresentation J) :
    letI : TopologicalSpace σ.Extension := D.topology
    Function.Surjective (SmoothRep.hom (refinedCoveredJacquetGenuineQuotientHom B S σ D hn ε τ V)) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact (Clifford.quotientIntertwining_surjective V).comp
    (refinedCoveredJacquetCoinvariantEquiv B S σ D hn τ.obj).surjective


/-- On the genuine quotient, an element of the ambient center acts by the
scalar by which it acts on the coarse representation. -/
theorem refinedCoveredJacquetGenuineQuotient_center_smul
    (V : letI : TopologicalSpace σ.Extension := D.topology; Subrepresentation J)
    (z : Subgroup.center σ.Extension) (b : ℂ)
    (hb : letI : TopologicalSpace σ.Extension := D.topology;
      ∀ w, τ.obj.representation (refinedJacquetCenterElement B S σ z).val w = b • w) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ x, (refinedCoveredJacquetGenuineQuotient B S σ D hn ε τ V).obj.representation
      (⟨(z : σ.Extension), center_le_leviPreimage C σ z.property⟩ : leviPreimage C σ) x =
        b • x := by
  let : TopologicalSpace σ.Extension := D.topology
  let q := Clifford.quotientIntertwining V
  have hc := refinedCoveredJacquet_center_smul B S σ D hn τ.obj z b hb
  have key : V.quotient (refinedJacquetCenterElement B S σ z) ∘ₗ q.toLinearMap =
      (b • LinearMap.id) ∘ₗ q.toLinearMap := by
    apply LinearMap.ext
    intro x
    exact (LinearMap.congr_fun (q.isIntertwining' (refinedJacquetCenterElement B S σ z)) x).symm.trans
      ((congrArg q.toLinearMap (hc x)).trans (map_smul q.toLinearMap _ x))
  exact fun x => LinearMap.congr_fun
    ((LinearMap.cancel_right (Clifford.quotientIntertwining_surjective V)).mp key) x

end Langlands.KazhdanPatterson
