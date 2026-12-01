import Langlands.Cohomology.DivisibleSystem.DerivedReductionSequence

/-! # Classes of adic étale cohomology vanishing at a torsion stage

For an `ℓ`-divisible system `T` of étale sheaves of `R`-modules, if the reduction sequence
`(lim_m H^q(X, T m)) / ℓ ^ r ⟶ H^q(X, T r) ⟶ (lim_m H^(q+1)(X, T m))[ℓ ^ r]` is short exact, a
class of `lim_m H^q(X, T m)` whose projection to `H^q(X, T r)` vanishes is divisible by `ℓ ^ r`.
See `EtaleAdicReductionKernel.md`.
-/

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.Cohomology.DivisibleSystem

open _root_.AlgebraicGeometry Langlands.Geometry

universe u w w'

variable {X : Scheme.{u}} {R : Type u} [CommRing R]
  [HasDerivedCategory.{w} (EtaleDerivedSections.ModuleSheaf X R)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} R)]
  {ℓ : ℕ} (T : DivisibleSystem (EtaleDerivedSections.ModuleSheaf X R) ℓ)

/-- If the étale reduction sequence of `T` in degree `q` and stage `r` is short exact, every
class of `lim_m H^q(X, T m)` whose projection to `H^q(X, T r)` vanishes is `ℓ ^ r` times a
class. -/
theorem exists_eq_pow_smul_of_adicCohomologyπ_eq_zero {r q : ℕ}
    (hSE : (etaleReductionSequence X R T r q).ShortExact)
    (x : (EtaleAdicCohomology.adicCohomology X R q).obj T.tower)
    (hx : (EtaleAdicCohomology.adicCohomologyπ q T.tower r).hom x = 0) :
    ∃ y : (EtaleAdicCohomology.adicCohomology X R q).obj T.tower, x = ((ℓ : R) ^ r) • y := by
  let M : ModuleCat.{u} R := (EtaleAdicCohomology.adicCohomology X R q).obj T.tower
  have hinj : Function.Injective (etaleReductionSequence X R T r q).f.hom :=
    hSE.moduleCat_injective_f
  have hcomp := T.reductionπ_derivedAdicReductionSequence_f
    (EtaleDerivedSections.sections X R) r q
  have h0 : (reductionπ ℓ M r).hom x = 0 := by
    have h1 : (etaleReductionSequence X R T r q).f.hom ((reductionπ ℓ M r).hom x) = 0 :=
      (congrArg (fun φ => φ.hom x) hcomp).trans hx
    exact hinj (h1.trans (map_zero _).symm)
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (powSMul ℓ r M) (reductionπ ℓ M r) (powSMul_comp_reductionπ ℓ M r)
  have hS : S.Exact := S.exact_of_g_is_cokernel (reductionπIsCokernel ℓ M r)
  obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff S).mp hS x h0
  refine ⟨y, ?_⟩
  rw [← hy]
  change (powSMul ℓ r M).hom y = _
  change ModuleCat.Hom.hom ((ℓ ^ r) • 𝟙 M) y = _
  rw [ModuleCat.hom_nsmul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ← Nat.cast_smul_eq_nsmul R, Nat.cast_pow]

end Langlands.Cohomology.DivisibleSystem
