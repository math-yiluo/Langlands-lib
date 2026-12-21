import Langlands.Endoscopy.Weighted.OrderLattice
import Langlands.Geometry.Building.KPZeroNormKernel
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.GroupScheme.Torus.SplittingDescentHelpers
import Langlands.Representation.Plancherel.RationalImageLattice
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof

/-! # Character orders on points of a torus under scalar extension -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.TorusOrders
open GroupScheme GroupScheme.GaloisPointComparison Plancherel
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The integral dual of the rational character group. -/
abbrev Dual := rationalCharacters T.toGrp →ₗ[ℤ] ℤ

/-- Character orders as a linear map on the additive group of torus points. -/
def orders : Additive (rationalPoints T.toGrp) →ₗ[ℤ] Dual T :=
  (show Additive (rationalPoints T.toGrp) →+ Dual T from
    { toFun := fun x => (rationalCharacterValuation T.toGrp x.toMul).toAdd.toIntLinearMap
      map_zero' := by simp; rfl
      map_add' := by intro x y; simp; rfl }).toIntLinearMap

theorem orders_eq_zero (x : rationalPoints T.toGrp) :
    orders T (Additive.ofMul x) = 0 ↔ x ∈ rationalCommonNormKernel T.toGrp := by
  rw [mem_rationalCommonNormKernel_iff_valuation]
  exact ⟨fun h χ => DFunLike.congr_fun h χ, fun h => LinearMap.ext h⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem finite (hT : IsTorus T.toGrp) : Module.Finite ℤ (Dual T) := by
  have := (rationalCharacterLattice F T.toGrp hT.isConnectedReductive_of_fieldSplitting).2
  infer_instance

theorem torsionOrder_pos (hT : IsTorus T.toGrp) :
    0 < TranslationLattice.torsionOrder (LinearMap.range (orders T)) := by
  have := finite T hT
  exact TranslationLattice.torsionOrder_pos _

variable (E : Type u) [Field E] [Algebra F E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E]

abbrev extended := (CommGroupScheme.baseChange (baseMap F E)).obj T

/-- Upper character orders evaluated only on characters from the base. -/
def restricted : Additive (rationalPoints (extended T E).toGrp) →ₗ[ℤ] Dual T :=
  (LinearMap.lcomp ℤ ℤ
    (rationalCharacters.baseChange (G := T.toGrp) (baseMap F E)).toIntLinearMap).comp
    (orders (extended T E))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem restricted_eq_zero
    (hs : Function.Surjective (rationalCharacters.baseChange (G := T.toGrp) (baseMap F E)))
    (x : rationalPoints (extended T E).toGrp) :
    restricted T E (Additive.ofMul x) = 0 ↔
      x ∈ rationalCommonNormKernel (extended T E).toGrp := by
  rw [mem_rationalCommonNormKernel_iff_valuation]
  constructor
  · intro h χ
    obtain ⟨ψ, rfl⟩ := hs χ
    exact DFunLike.congr_fun h ψ
  · intro h
    exact LinearMap.ext fun χ => h (rationalCharacters.baseChange (baseMap F E) χ)

theorem extend (h : ∀ x : F, FML.ord E (algebraMap F E x) = FML.ord F x)
    (x : rationalPoints T.toGrp) :
    restricted T E (Additive.ofMul (rationalExtend F E T.toGrp x)) =
      orders T (Additive.ofMul x) := by
  apply LinearMap.ext
  intro χ
  change (rationalCharacterValuation (baseChanged F E T.toGrp)
    (rationalExtend F E T.toGrp x)).toAdd (rationalCharacters.baseChange (baseMap F E) χ) =
      (rationalCharacterValuation T.toGrp x).toAdd χ
  apply WithTop.coe_injective
  rw [← rationalCharacterValuation_ord, ← rationalCharacterValuation_ord,
    rationalCharacterEval_extend]
  exact h (rationalCharacterEval χ x)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem conjugate (σ : E ≃ₐ[F] E) (hσ : ∀ y : E, FML.ord E (σ y) = FML.ord E y)
    (x : rationalPoints (extended T E).toGrp) :
    restricted T E (Additive.ofMul (rationalConjugate F E T.toGrp σ x)) =
      restricted T E (Additive.ofMul x) := by
  apply LinearMap.ext
  intro χ
  let ψ := rationalCharacters.baseChange (baseMap F E) χ
  change (rationalCharacterValuation (baseChanged F E T.toGrp)
    (rationalConjugate F E T.toGrp σ x)).toAdd ψ =
      (rationalCharacterValuation (baseChanged F E T.toGrp) x).toAdd ψ
  dsimp only [ψ]
  apply WithTop.coe_injective
  rw [← rationalCharacterValuation_ord, ← rationalCharacterValuation_ord,
    rationalCharacterEval_conjugate]
  exact hσ (rationalCharacterEval ψ x)

variable [IsAffine T.X.left] [FiniteDimensional F E] [IsGalois F E]

theorem norm (h : ∀ x : F, FML.ord E (algebraMap F E x) = FML.ord F x)
    (hσ : ∀ (σ : E ≃ₐ[F] E) (y : E), FML.ord E (σ y) = FML.ord E y)
    (x : rationalPoints (extended T E).toGrp) :
    orders T (Additive.ofMul (rationalNorm F E T x)) =
      Module.finrank F E • restricted T E (Additive.ofMul x) := by
  rw [← extend T E h, rationalExtend_norm, ofMul_prod, map_sum]
  simp only [conjugate T E _ (hσ _), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank]

local instance pointTopology {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (S : CommGroupScheme (Spec (CommRingCat.of k)))
    [IsAffine S.X.left] : TopologicalSpace (rationalPoints S.toGrp) :=
  rationalPointTopology k S.X

variable {G : Type*} [Group G] [TopologicalSpace G] {H : Subgroup G} {K : Subgroup H}

theorem largest (hT : IsTorus T.toGrp) (j : rationalPoints T.toGrp ≃ₜ* H)
    (hc : IsCompact (K : Set H)) (hm : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K)
    (x : rationalPoints T.toGrp) :
    j x ∈ K ↔ x ∈ rationalCommonNormKernel T.toGrp := by
  have : Smooth T.toGrp.X.hom := hT.smooth
  constructor
  · intro hx
    apply compactSubgroup_le_rationalCommonNormKernel T.toGrp
      (K.comap j.toMulEquiv.toMonoidHom) (j.toHomeomorph.isCompact_preimage.mpr hc)
    exact hx
  · intro hx
    have h : IsCompact (rationalCommonNormKernel T.toGrp : Set (rationalPoints T.toGrp)) :=
      torusNormKernelCompactness F T.toGrp hT
    exact hm ((rationalCommonNormKernel T.toGrp).map j.toMulEquiv.toMonoidHom)
      (h.image j.continuous) ⟨x, hx, rfl⟩

/-- The parameter group, independent of the extension. -/
abbrev Parameters := Multiplicative (LinearMap.range (orders T))

/-- Coherent representatives for the valuation image. -/
def representative (hT : IsTorus T.toGrp) : Parameters T →* rationalPoints T.toGrp := by
  have := finite T hT
  exact TranslationLattice.sectionHom (orders T)

/-- A translation complement in a stabilizer identified with the torus. -/
def baseLattice (hT : IsTorus T.toGrp) (j : rationalPoints T.toGrp ≃ₜ* H)
    (hc : IsCompact (K : Set H)) (hm : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K) :
    TranslationLattice K (Parameters T) := by
  have := finite T hT
  exact TranslationLattice.ofValuation (orders T) j.toMulEquiv
    (fun x => (largest T hT j hc hm x).trans (orders_eq_zero T x).symm)

theorem baseLattice_trans (hT : IsTorus T.toGrp) (j : rationalPoints T.toGrp ≃ₜ* H)
    (hc : IsCompact (K : Set H)) (hm : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K)
    (l : Parameters T) :
    (baseLattice T hT j hc hm).trans l = (j (representative T hT l)).val := rfl

variable [IsAffine (extended T E).X.left]

/-- The scalar extension of the original translations still complements
the largest compact if no new characters appear and the degree is coprime
to the torsion order of the base valuation cokernel. -/
def extendedLattice (hT : IsTorus T.toGrp)
    (j : rationalPoints (extended T E).toGrp ≃ₜ* H)
    (hc : IsCompact (K : Set H)) (hm : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K)
    (hs : Function.Surjective (rationalCharacters.baseChange (G := T.toGrp) (baseMap F E)))
    (h : ∀ x : F, FML.ord E (algebraMap F E x) = FML.ord F x)
    (hσ : ∀ (σ : E ≃ₐ[F] E) (y : E), FML.ord E (σ y) = FML.ord E y)
    (hn : Nat.Coprime (Module.finrank F E)
      (TranslationLattice.torsionOrder (LinearMap.range (orders T)))) :
    TranslationLattice K (Parameters T) := by
  have := finite T hT
  have hU : IsTorus (extended T E).toGrp := IsTorus.baseChange_of_isAlgebraic F E T.toGrp hT
  refine TranslationLattice.ofNorm (orders T) (restricted T E) j.toMulEquiv
    (fun x => (largest (extended T E) hU j hc hm x).trans (restricted_eq_zero T E hs x).symm)
    (rationalExtend F E T.toGrp) (extend T E h) (Module.finrank_pos) hn ?_
  exact fun x => ⟨Additive.ofMul (rationalNorm F E T x.toMul), norm T E h hσ x.toMul⟩

theorem extendedLattice_trans (hT : IsTorus T.toGrp)
    (j : rationalPoints (extended T E).toGrp ≃ₜ* H)
    (hc : IsCompact (K : Set H)) (hm : ∀ J : Subgroup H, IsCompact (J : Set H) → J ≤ K)
    (hs : Function.Surjective (rationalCharacters.baseChange (G := T.toGrp) (baseMap F E)))
    (h : ∀ x : F, FML.ord E (algebraMap F E x) = FML.ord F x)
    (hσ : ∀ (σ : E ≃ₐ[F] E) (y : E), FML.ord E (σ y) = FML.ord E y)
    (hn : Nat.Coprime (Module.finrank F E)
      (TranslationLattice.torsionOrder (LinearMap.range (orders T)))) (l : Parameters T) :
    (extendedLattice T E hT j hc hm hs h hσ hn).trans l =
      (j (rationalExtend F E T.toGrp (representative T hT l))).val := rfl

end Langlands.Endoscopy.Weighted.TorusOrders
