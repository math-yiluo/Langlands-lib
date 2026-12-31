import Langlands.Endoscopy.Global.FundamentalGroupInertia
import Langlands.Galois.Local.InertiaFixedFieldStrictTrait
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.Stabilization.Elliptic.LocalTorusTransport
import Langlands.Stabilization.Ordinary.EllipticComparison

/-! # Transport to a split maximal torus over the inertia fixed field -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Galois Langlands.Stabilization.Geometric
open Langlands.Stabilization.Elliptic.LocalTorusComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Global

namespace FundamentalGroupInertia

/-- Use a split maximal torus to compute the action in any presentation. -/
private theorem split_action {L : Type} [Field L] [CharZero L]
    {H : GroupScheme (Spec (CommRingCat.of L))} (a : Choice L H)
    (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ H)
    (hs : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i)
    (τ : Gal(AlgebraicClosure L/L)) (x : a.atChoice (AlgebraicClosure L)) :
    a.galoisRepresentation (AlgebraicClosure L) τ x = x := by
  let c : Choice L H := { a with torus := T, inclusion := i, isMaximal := hi }
  obtain ⟨-, -, hbij, hgal, -⟩ := (algebraicFundamentalGroupComparison L (AlgebraicClosure L)
    H a.isCover.isConnectedReductive).1 a c
  apply hbij.injective
  rw [hgal]
  obtain ⟨ν, hν⟩ := (c.corootImage (AlgebraicClosure L)).mkQ_surjective
    (a.comparison (AlgebraicClosure L) c x)
  rw [← hν]
  obtain ⟨u, rfl⟩ := (hs.cocharacterLattice_baseChange_bijective
    (algebraBaseMap L (AlgebraicClosure L)) T).surjective ν
  exact congrArg (c.projection (AlgebraicClosure L))
    (cocharacterLattice.galoisRepresentation_baseChange L (AlgebraicClosure L) T τ u)

section Extension

variable {F : Type} [Field F] (L : Type) [Field L] [Algebra F L]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G)

local notation "B" => GroupScheme.baseChange (algebraBaseMap F L)
local notation "C" => CommGroupScheme.baseChange (algebraBaseMap F L)
local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure L

/-- Extend the given presentation to a larger ground field. -/
private def extend : Choice L ((B).obj G) where
  torus := (C).obj a.torus
  inclusion := (B).map a.inclusion
  isMaximal := by
    have := a.isCover.isConnectedReductive.smooth
    have := a.isCover.isConnectedReductive.isAffineHom
    exact (maximalTorusBaseChange F L G a.torus a.inclusion a.isMaximal.1
      a.isMaximal.2.1).mp a.isMaximal
  derived := (B).obj a.derived
  cover := (B).obj a.cover
  derivedInclusion := (B).map a.derivedInclusion
  covering := (B).map a.covering
  isCover := a.isCover.fieldBaseChange L

private theorem pullback_snd {H S : GroupScheme (Spec (CommRingCat.of F))}
    (p : H ⟶ G) (i : S ⟶ G) (q : (B).obj H ⟶ (B).obj G) (hq : (B).map p = q) :
    ∃ e : (B).obj (subgroupIntersection p i) ≅ subgroupIntersection q ((B).map i),
      e.hom ≫ subgroupIntersectionSnd q ((B).map i) = (B).map (subgroupIntersectionSnd p i) := by
  subst q
  exact ⟨subgroupIntersectionBaseChangeIso _ p i, Limits.PreservesPullback.iso_hom_snd _ _ _⟩

private theorem extend_sc :
    ∃ e : (C).obj a.scTorus ≅ (extend L a).scTorus,
      e.hom ≫ (extend L a).scToTorus = (C).map a.scToTorus := by
  obtain ⟨e, he⟩ := pullback_snd L (a.covering ≫ a.derivedInclusion) a.inclusion
    ((B).map a.covering ≫ (B).map a.derivedInclusion) (Functor.map_comp _ _ _)
  exact ⟨CommGroupScheme.isoOfGroupIso e, congrArg Additive.ofMul he⟩

variable [NumberField F]

/-- The two cocharacter comparisons carry the image of the simply connected
preimage torus onto the corresponding image over `L`. -/
private theorem chart_coroot (j : K →ₐ[F] M) :
    (a.corootImage K).map (chart F L a.torus j a.isMaximal.1).toLinearEquiv.toLinearMap =
      (extend L a).corootImage M := by
  obtain ⟨e, he⟩ := extend_sc L a
  let D := chart F L a.scTorus j a.scPreimage_isTorus
  let E := cocharacterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap L M)).mapIso e)
  have h (x : a.scLattice K) :
      chart F L a.torus j a.isMaximal.1 (a.corootMap K x) =
        (extend L a).corootMap M (E (D x)) := by
    refine (chart_map F L j a.scToTorus a.scPreimage_isTorus a.isMaximal.1 x).trans ?_
    change D x ≫ (CommGroupScheme.baseChange (algebraBaseMap L M)).map ((C).map a.scToTorus) =
      (D x ≫ (CommGroupScheme.baseChange (algebraBaseMap L M)).map e.hom) ≫
        (CommGroupScheme.baseChange (algebraBaseMap L M)).map (extend L a).scToTorus
    rw [Category.assoc, ← Functor.map_comp, he]
  apply le_antisymm
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨E (D x), (h x).symm⟩
  · rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := E.surjective y
    obtain ⟨x, rfl⟩ := D.surjective z
    exact ⟨_, ⟨x, rfl⟩, h x⟩

/-- Restriction along an embedding into the closure of a splitting field
acts trivially on the original quotient. -/
theorem fixed_of_split_extension [CharZero L] (j : K →ₐ[F] M)
    (T : CommGroupScheme (Spec (CommRingCat.of L))) (i : T.toGrp ⟶ (B).obj G)
    (hs : IsSplitTorus T.toGrp) (hi : IsMaximalTorus i) (τ : Gal(M/L)) (x : a.atChoice K) :
    a.galoisRepresentation K (decompositionMonoidHom L j τ) x = x := by
  let D := chart F L a.torus j a.isMaximal.1
  let Q := Submodule.Quotient.equiv _ _ D.toLinearEquiv (chart_coroot L a j)
  apply Q.injective
  obtain ⟨y, rfl⟩ := (a.corootImage K).mkQ_surjective x
  refine Eq.trans ?_ (split_action (extend L a) T i hs hi τ ((extend L a).projection M (D y)))
  exact congrArg ((extend L a).projection M) (LinearMap.congr_fun (D.isIntertwining' τ) y)

end Extension

open Langlands.LocalGalois.Separable

/-- Realize the separable inertia fixed field in the algebraic closure
used by the local absolute Galois group. -/
private theorem fixed_embedding (K : Type) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (σ : Gal(AlgebraicClosure K/K)) (hσ : σ ∈ LocalGalois.absoluteInertia K) :
    ∃ f : inertiaFixedField K →ₐ[K] AlgebraicClosure K, ∀ x, σ (f x) = f x := by
  let e := IsSepClosure.equiv K (SeparableClosure K) (AlgebraicClosure K)
  let E := LocalGalois.SepClosed.absoluteInertiaFixedField K (AlgebraicClosure K)
  let t := LocalGalois.SepClosed.absoluteInertiaFixedFieldEquiv K (AlgebraicClosure K) e
  refine ⟨E.val.comp t.toAlgHom, fun x => ?_⟩
  exact (t x).property ⟨σ, hσ⟩

/-- Regard the given local automorphism as an automorphism over `L` by
transport through a fixed embedding, without changing its restriction to `F`. -/
private theorem restrict_through {F K L : Type} [Field F] [CharZero F] [Field K] [Field L]
    [Algebra F K] [Algebra K L] [Algebra F L] [IsScalarTower F K L]
    (b : ClosureMap F K) (σ : Gal(AlgebraicClosure K/K))
    (f : L →ₐ[K] AlgebraicClosure K) (hf : ∀ x, σ (f x) = f x) :
    ∃ (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (τ : Gal(AlgebraicClosure L/L)),
      decompositionMonoidHom L j τ = b.res σ := by
  let : Algebra L (AlgebraicClosure K) := f.toRingHom.toAlgebra
  have : IsScalarTower K L (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have : IsScalarTower F L (AlgebraicClosure K) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F K L, ← IsScalarTower.algebraMap_apply K L,
      ← IsScalarTower.algebraMap_apply F K]
  let : IsAlgClosure L (AlgebraicClosure K) :=
    ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := K) L⟩
  let e := IsAlgClosure.equiv L (AlgebraicClosure K) (AlgebraicClosure L)
  let s : Gal(AlgebraicClosure K/L) := { σ.toRingEquiv with commutes' := hf }
  let j := (e.restrictScalars F).toAlgHom.comp b.fieldEmbedding
  refine ⟨j, e.autCongr s, (decompositionMonoidHom_eq_iff j _ _).mpr ?_⟩
  intro x
  have hx := (decompositionMonoidHom_eq_iff b.fieldEmbedding σ _).mp (b.fieldEmbedding_res σ) x
  change e (b.fieldEmbedding ((b.res σ).toAlgHom x)) =
    e (σ (e.symm (e (b.fieldEmbedding x))))
  rw [e.symm_apply_apply]
  exact congrArg e hx

private theorem local_action {F K : Type} [Field F] [NumberField F] [Field K] [CharZero K]
    [Algebra F K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (a : Choice F G) (b : ClosureMap F K)
    (hu : Stabilization.Conventions.groupUnramified
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G))
    (σ : Gal(AlgebraicClosure K/K)) (hσ : σ ∈ LocalGalois.absoluteInertia K)
    (x : a.atChoice (AlgebraicClosure F)) :
    a.galoisRepresentation (AlgebraicClosure F) (b.res σ) x = x := by
  let L := ↥(inertiaFixedField K)
  let : Algebra F L := ((algebraMap K L).comp (algebraMap F K)).toAlgebra
  have : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨f, hf⟩ := fixed_embedding K σ hσ
  obtain ⟨j, τ, hj⟩ := restrict_through (L := L) b σ f hf
  obtain ⟨T, i, hs, hi⟩ := hu.2
  let e := StarActionFiniteStage.groupTowerIsoOf (algebraBaseMap F K) (algebraBaseMap K L)
    (algebraBaseMap F L) Lie.algebraBaseMap_tower G
  rw [← hj]
  exact fixed_of_split_extension L a j T (i ≫ e.inv) hs (hi.comp_iso e.symm) τ x

end FundamentalGroupInertia

/-- Inertia acts trivially on the global algebraic fundamental group
through the specified restriction at an unramified finite place. -/
theorem fundamentalGroupInertia : FundamentalGroupInertiaStatement := by
  intro F _ _ G hG v b hu σ hσ x
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  exact FundamentalGroupInertia.local_action (chosenChoice F G hG) b hu σ hσ x

end Langlands.Endoscopy.Global
