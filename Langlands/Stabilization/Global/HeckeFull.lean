import Langlands.Stabilization.Global.HeckeEnlargement
import Langlands.Stabilization.Global.HeckeLocalCharacter
import Langlands.Stabilization.Global.HeckeTraceClass
import Langlands.Global.AdelicCanonicalL2CentralCharacter

/-! # Full ordinary joint spectra from the canonical right action -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global.HeckeStage
universe r
variable {F : Type} [Field F] [NumberField F]

/-- The identity automorphism and trivial twisting character with the given
archimedean compact subgroup. -/
def ordinaryTwist (X : HeckeStage F) [LocallyOfFiniteType X.G.X.hom]
    {d : ℕ} (hs : SmoothOfRelativeDimension d X.G.X.hom) : AdelicTwist F X.G where
  dim := d
  smooth := hs
  theta := 1
  omega := 1
  continuous_omega := continuous_const
  rational_omega := fun _ _ => rfl
  K := X.D.K
  compact := X.D.compact

/-- A common archimedean normalization and one compact open product, with
the local parametrization of spherical characters. -/
structure OrdinaryInputs (X : HeckeStage F) [LocallyOfFiniteType X.G.X.hom] where
  reductive : IsConnectedReductive X.G
  central : X.D.X = ⊥
  ordinary : X.D.θ = .refl _
  dim : ℕ
  smooth : SmoothOfRelativeDimension dim X.G.X.hom
  norms : AdelicSpectralNorms (X.ordinaryTwist smooth)
  outside : CompactOpenLevel (awayPoints F X.G X.V)
  level : outside.subgroup.map (awayPoints F X.G X.V).subtype =
    CanonicalSelectedTrace.outside (G := X.G) X.U.K X.V
  satake : X.U.SatakeSurjective

namespace OrdinaryInputs
variable {X : HeckeStage F} [LocallyOfFiniteType X.G.X.hom] (I : OrdinaryInputs X)

def levels : AdelicLevels F X.G :=
  AdelicLevels.ofOutside X.U.K X.U.compact I.outside I.level

abbrev Pair (S : Finset (FinitePlace F)) :=
  CanonicalInfinitesimalCharacter F X.G I.smooth ×
    (LevelHeckeAlgebra ℂ (I.levels.away S).subgroup →ₐ[ℂ] ℂ)

/-- Include precisely the pairs selecting at least one isotypic part. -/
def occurring (S : Finset (FinitePlace F)) : Set (I.Pair S) :=
  {a | (levelSelectedParts I.reductive I.smooth a.1 X.U.K S
    (awayHeckeValue (awayPoints F X.G S) (I.levels.away S) a.2)).Nonempty}

theorem exists_family (S : Finset (FinitePlace F)) (hS : X.V ⊆ S) (a : I.occurring S) :
    ∃ d : X.U.CAAt X.D S, ∀ v (hv : v ∉ S) g,
      (heckeLabel I.smooth S (I.levels.away S) a.val).c (atOnePlace F X.G v g) =
        X.U.eval v (d.val.value v hv) g := by
  obtain ⟨_, V, hV, _⟩ := a.property
  obtain ⟨x, hx, hne, hf, _⟩ := hV.2.1
  obtain ⟨ζ⟩ := nonempty_canonicalL2CentralCharacter I.reductive V hV.1
  refine X.U.exists_compatible_family _ I.satake (X.good.trans hS)
    (norm_canonicalL2RightAction I.reductive) hV.2.2.2 hx hne hf X.D ζ.character
    (fun z hz => ζ.trivial_on_quotient_subgroup z
      (principal_le_rationalSubgroup F X.G _ _ hz)) ?_
    (fun z => ζ.acts z x hx)
  intro z
  have hz : z = 1 := Subtype.ext (Subgroup.mem_bot.mp (I.central ▸ z.property))
  subst z
  exact (map_one ζ.character).trans (map_one X.D.χ).symm

/-- Even if the pair occurs on several isotypic parts, separation of
Frobenius classes forces the same family at every retained place. -/
theorem unique_family (S : Finset (FinitePlace F)) (hS : X.V ⊆ S) (a : I.occurring S) :
    ∃! d : X.U.CAAt X.D S, ∀ v (hv : v ∉ S) g,
      (heckeLabel I.smooth S (I.levels.away S) a.val).c (atOnePlace F X.G v g) =
        X.U.eval v (d.val.value v hv) g := by
  obtain ⟨d, hd⟩ := I.exists_family S hS a
  refine ⟨d, hd, ?_⟩
  intro e he
  have eq : e.val.value = d.val.value := by
    funext v hv
    apply X.U.separates v (fun h => hv (hS (X.good h)))
    funext g
    exact (he v hv g).symm.trans (hd v hv g)
  apply Subtype.ext
  generalize e.val = b, d.val = c at eq ⊢
  cases b
  cases c
  exact congrArg (HeckeSpectrum.Family.mk _) eq

variable [IsAffineHom X.G.X.hom]

/-- The joint spectrum at one admissible level with the actual occurring pairs. -/
def joint (S : Finset (FinitePlace F)) (hS : X.V ⊆ S) : HeckeJoint X S where
  good := hS
  twist := X.ordinaryTwist I.smooth
  theta x := by
    rw [I.ordinary]
    exact (AdelicGroupAutomorphism.adelicAut_one_apply F x).symm
  compact := rfl
  norms := I.norms
  K := I.levels.away S
  level := I.levels.away_eq S
  pairs := I.occurring S
  family a := (I.exists_family S hS a).choose
  satake a := (I.exists_family S hS a).choose_spec

/-- All levels at once with the same archimedean data. -/
def discrete : HeckeDiscrete X where
  reductive := I.reductive
  central := I.central
  ordinary := I.ordinary
  level := I.joint
  omega _ _ := rfl
  test f := f.property.1.1.integrable_of_hasCompactSupport
    (X.D.toCompactTest I.central f).property.2.1

theorem commonNorms : I.discrete.CommonNorms := fun _ _ _ _ => rfl

theorem full (S : Finset (FinitePlace F)) (hS : X.V ⊆ S) :
    (I.discrete.level S hS).Full I.discrete.reductive :=
  fun _ ha => ha

/-- Keep the initial set if all remaining local level algebras commute. -/
theorem partition_of_spherical (hp : HeckePartitionStatement.{r})
    (h : Ordinary.OutsideAlgebra.SphericalOff I.discrete.adelicLevels X.V) :
    I.discrete.Selections ∧
      ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q), I.discrete.Partition q :=
  hp X I.discrete I.commonNorms (I.discrete.characters_of_spherical h) I.full

/-- With no commutativity hypothesis, adjoin the exceptional places. -/
theorem partition (hp : HeckePartitionStatement.{r}) :
    (I.discrete.enlarge I.discrete.subset_exceptionalPlaces).Selections ∧
      ∀ {Q : Type r} (q : ↥(X.U.CA X.D) → Q),
        (I.discrete.enlarge I.discrete.subset_exceptionalPlaces).Partition q :=
  I.discrete.partition_enlarge hp I.commonNorms _ (Finset.Subset.refl _)
    (fun S h => I.full S (I.discrete.subset_exceptionalPlaces.trans h))

end OrdinaryInputs
end Langlands.Stabilization.Global.HeckeStage
