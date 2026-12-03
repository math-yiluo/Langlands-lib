import Langlands.Geometry.Building.TameDescent.FiniteUnramifiedFixedField
import Langlands.Geometry.Building.MaximalUnramifiedValuation

/-! # The common maximal unramified field -/

noncomputable section

open IsLocalRing ValuativeRel
open scoped NNReal
open Langlands.LocalGalois Langlands.LocalGalois.Separable

universe u v w

namespace Langlands.Geometry.Building

private theorem mem_inertia_iff_spectral_sub
    {K : Type u} {L : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L] (σ : L ≃ₐ[K] L) :
    σ ∈ inertia K L ↔ ∀ x : L, spectralValuation K L x ≤ 1 →
      spectralValuation K L (σ x - x) < 1 := by
  rw [mem_inertia_iff]
  constructor
  · intro hs x hx
    have h := hs ⟨x, hx⟩
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
    exact h
  · intro hs x
    rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact hs x x.2

private theorem spectralValuation_algEquiv
    {K : Type u} {L : Type v} {L' : Type w} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]
    [Field L'] [Algebra K L'] [Algebra.IsAlgebraic K L'] (e : L ≃ₐ[K] L') (x : L) :
    spectralValuation K L' (e x) = spectralValuation K L x := by
  apply NNReal.eq
  change spectralValue (minpoly K (e x)) = spectralValue (minpoly K x)
  rw [minpoly.algEquiv_eq]

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l] [Algebra F l]

local instance inertiaComparisonBaseNormed : NontriviallyNormedField F := localNormedField F
local instance inertiaComparisonBaseUltrametric : IsUltrametricDist F := localNormedField_ultrametric F
local instance inertiaComparisonBaseComplete : CompleteSpace F := localNormedField_complete F
local instance inertiaComparisonExtNormed : NontriviallyNormedField l := localNormedField l
local instance inertiaComparisonExtUltrametric : IsUltrametricDist l := localNormedField_ultrametric l
local instance inertiaComparisonExtComplete : CompleteSpace l := localNormedField_complete l

section Closures

variable [Algebra l (SeparableClosure F)] [IsScalarTower F l (SeparableClosure F)]
  [FiniteDimensional F l]

private theorem mem_separableInertia_iff_of_commutes
    (h : IsRamificationIndex F l 1) (e : SeparableClosure l ≃ₐ[l] SeparableClosure F)
    (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (τ : SeparableClosure l ≃ₐ[l] SeparableClosure l)
    (he : ∀ x, σ (e x) = e (τ x)) :
    σ ∈ separableInertia F ↔ τ ∈ separableInertia l := by
  have : Algebra.IsSeparable l (SeparableClosure F) :=
    Algebra.isSeparable_tower_top_of_isSeparable F l (SeparableClosure F)
  have hcomp : (spectralValuation l (SeparableClosure l)).IsEquiv
      ((spectralValuation F (SeparableClosure F)).comap e.toRingEquiv.toRingHom) := by
    intro x y
    change spectralValuation l (SeparableClosure l) x ≤ spectralValuation l (SeparableClosure l) y ↔
      spectralValuation F (SeparableClosure F) (e x) ≤ spectralValuation F (SeparableClosure F) (e y)
    rw [← spectralValuation_algEquiv e x, ← spectralValuation_algEquiv e y]
    exact (h.spectralValuation_isEquiv_tower (L := SeparableClosure F)).symm.le_iff_le
  change σ ∈ inertia F (SeparableClosure F) ↔ τ ∈ inertia l (SeparableClosure l)
  rw [mem_inertia_iff_spectral_sub, mem_inertia_iff_spectral_sub]
  constructor
  · intro hσ x hx
    have hd := hσ (e x) (hcomp.le_one_iff_le_one.mp hx)
    rw [he, ← map_sub] at hd
    exact hcomp.lt_one_iff_lt_one.mpr hd
  · intro hτ y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he, ← map_sub]
    exact hcomp.lt_one_iff_lt_one.mp (hτ x (hcomp.le_one_iff_le_one.mpr hy))

variable [Algebra l (inertiaFixedField F)] [IsScalarTower l (inertiaFixedField F) (SeparableClosure F)]

/-- In a common separable closure, the two inertia fixed fields for an unramified
tower agree, via the resulting algebra equivalence over the finite field. -/
def IsRamificationIndex.inertiaFixedFieldEquiv (h : IsRamificationIndex F l 1) :
    inertiaFixedField l ≃ₐ[l] inertiaFixedField F := by
  have : IsSepClosure l (SeparableClosure F) :=
    ⟨inferInstance, Algebra.isSeparable_tower_top_of_isSeparable F l (SeparableClosure F)⟩
  let e := IsSepClosure.equiv l (SeparableClosure l) (SeparableClosure F)
  have hmem (x : SeparableClosure l) : e x ∈ inertiaFixedField F ↔ x ∈ inertiaFixedField l := by
    rw [mem_inertiaFixedField_iff, mem_inertiaFixedField_iff]
    constructor
    · intro hx τ hτ
      let σ := (e.autCongr τ).restrictScalars F
      have he (y : SeparableClosure l) : σ (e y) = e (τ y) := by
        change e (τ (e.symm (e y))) = _
        rw [e.symm_apply_apply]
      have hσ := (mem_separableInertia_iff_of_commutes h e σ τ he).mpr hτ
      exact e.injective ((he x).symm.trans (hx σ hσ))
    · intro hx σ hσ
      have hσl (a : l) : σ (algebraMap l (SeparableClosure F) a) =
          algebraMap l (SeparableClosure F) a := by
        rw [IsScalarTower.algebraMap_apply l (inertiaFixedField F) (SeparableClosure F)]
        exact (mem_inertiaFixedField_iff F _).mp
          (algebraMap l (inertiaFixedField F) a).2 σ hσ
      let τ := e.trans ((AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) hσl).trans e.symm)
      have he (y : SeparableClosure l) : σ (e y) = e (τ y) :=
        (e.apply_symm_apply _).symm
      have hτ := (mem_separableInertia_iff_of_commutes h e σ τ he).mp hσ
      exact (he x).trans (congrArg e (hx τ hτ))
  exact {
    toFun := fun x => ⟨e x, (hmem x).mpr x.2⟩
    invFun := fun x => ⟨e.symm x, (hmem (e.symm x)).mp (by simp)⟩
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x)
    map_mul' := fun x y => Subtype.ext (e.map_mul x y)
    map_add' := fun x y => Subtype.ext (e.map_add x y)
    commutes' := fun a => Subtype.ext <| (e.commutes a).trans
      (IsScalarTower.algebraMap_apply l (inertiaFixedField F) (SeparableClosure F) a) }

end Closures

section FixedFieldTower

variable [Algebra l (inertiaFixedField F)] [IsScalarTower F l (inertiaFixedField F)]

/-- Every algebra equivalence over the finite unramified field between the two
inertia fixed fields preserves their normalized integer valuations. -/
theorem IsRamificationIndex.inertiaFixedFieldEquiv_valuation
    (h : IsRamificationIndex F l 1) (e : inertiaFixedField l ≃ₐ[l] inertiaFixedField F)
    (x : inertiaFixedField l) :
    MaximalUnramified.valuation F (e x) = MaximalUnramified.valuation l x := by
  let w := (MaximalUnramified.valuation l).comap e.symm.toRingEquiv.toRingHom
  have hw (a : F) : w (algebraMap F (inertiaFixedField F) a) =
      FML.normalizedMultiplicativeValuation F a := by
    change MaximalUnramified.valuation l (e.symm (algebraMap F (inertiaFixedField F) a)) = _
    rw [IsScalarTower.algebraMap_apply F l (inertiaFixedField F), e.symm.commutes,
      MaximalUnramified.valuation_base, h.normalizedValuation_map]
  have hw' := spectralValuation_isEquiv_normalized w hw
  rw [← fixedFieldValuation_eq_spectralValuation] at hw'
  have hcomp := (MaximalUnramified.valuation_isEquiv F).trans hw'
  obtain ⟨a, ha⟩ := FML.normalizedMultiplicativeValuation_surjective F
    (MaximalUnramified.valuation F (e x))
  have ha' : MaximalUnramified.valuation F (algebraMap F (inertiaFixedField F) a) =
      MaximalUnramified.valuation F (e x) := (MaximalUnramified.valuation_base F a).trans ha
  have hwa := hcomp.eq_iff.mp ha'
  rw [hw] at hwa
  change FML.normalizedMultiplicativeValuation F a =
    MaximalUnramified.valuation l (e.symm (e x)) at hwa
  rw [e.symm_apply_apply] at hwa
  exact ha.symm.trans hwa

omit [ValuativeRel l] [TopologicalSpace l] [IsNonarchimedeanLocalField l] in
/-- The kernel of restriction to the finite Galois field consists exactly of
the automorphisms over that field. -/
theorem inertiaFixedField_restrictNormalHom_ker [IsGalois F l] :
    (AlgEquiv.restrictNormalHom l :
      (inertiaFixedField F ≃ₐ[F] inertiaFixedField F) →* (l ≃ₐ[F] l)).ker =
        (AlgEquiv.restrictScalarsHom F :
          (inertiaFixedField F ≃ₐ[l] inertiaFixedField F) →*
            (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)).range := by
  ext σ
  rw [MonoidHom.mem_ker, MonoidHom.mem_range]
  change σ.restrictNormal l = 1 ↔ ∃ τ : inertiaFixedField F ≃ₐ[l] inertiaFixedField F,
    τ.restrictScalars F = σ
  constructor
  · intro hσ
    have hcomm (a : l) : σ (algebraMap l (inertiaFixedField F) a) =
        algebraMap l (inertiaFixedField F) a := by
      rw [← σ.restrictNormal_commutes l a, hσ, AlgEquiv.one_apply]
    exact ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) hcomm, AlgEquiv.ext fun _ => rfl⟩
  · rintro ⟨τ, rfl⟩
    apply AlgEquiv.ext
    intro a
    apply (algebraMap l (inertiaFixedField F)).injective
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply, τ.commutes,
      AlgEquiv.one_apply]

end FixedFieldTower

end Langlands.Geometry.Building
