import Langlands.Covering.KazhdanPatterson.KPSeparatedFactorRestriction
import Langlands.Covering.KazhdanPatterson.KPStarSignRingEquiv
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

/-! # The star sign of one factor under restriction of scalars -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial LocalClassField LocalField ValuativeRel Classical
open ClassFieldTheory.Local.Artin
open private extension_valuation_eq_one_iff base_norm_eq_one_iff from
  Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

variable {F L : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L] [FiniteDimensional F L]

local instance baseNormedField : NontriviallyNormedField F := LocalGalois.localNormedField F
local instance baseUltra : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
local instance baseComplete : CompleteSpace F := LocalGalois.localNormedField_complete F
local instance closureField : NontriviallyNormedField (AlgebraicClosure F) :=
  spectralNorm.nontriviallyNormedField F _
local instance closureAlgebra : NormedAlgebra F (AlgebraicClosure F) := spectralNorm.normedAlgebra F _

private theorem val_norm_of_eq {N : Type} [Field N] [Algebra F N] [FiniteDimensional F N]
    (y z : N) (h : letI := FiniteExtension.normedField F N
                   ‖y‖ = ‖z‖) : valuation F (Algebra.norm F y) = valuation F (Algebra.norm F z) := by
  let := FiniteExtension.normedField F N
  let E := AlgebraicClosure F
  have he (σ : N →ₐ[F] E) (u : N) : ‖σ u‖ = ‖u‖ := by
    change spectralNorm F E (σ u) = spectralNorm F N u
    rw [spectralNorm, minpoly.algHom_eq σ σ.injective, ← spectralNorm]
  rw [le_antisymm_iff, ← LocalGalois.localNormedField_le, ← LocalGalois.localNormedField_le,
    ← le_antisymm_iff, ← norm_algebraMap' E, ← norm_algebraMap' E (Algebra.norm F z),
    Algebra.norm_eq_prod_embeddings _ _ y, Algebra.norm_eq_prod_embeddings _ _ z, norm_prod, norm_prod]
  exact Finset.prod_congr rfl fun σ _ => (he σ y).trans (h.trans (he σ z).symm)

private theorem map_eval {K M E : Type} [Field K] [Field M] [Field E] [Algebra K M]
    (f : M →+* E) (P : K[X]) (a : M) :
    f (aeval a P) = (P.map (f.comp (algebraMap K M))).eval (f a) := by
  rw [aeval_def, eval₂_eq_eval_map, ← Polynomial.map_map, eval_map_apply]

/-- In a matched pair of root fields the two factors have the same sign, and the
second norms have equal valuations after the tower norm to the base. -/
def RestrictedStarFactor (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L] [FiniteDimensional F L] : Prop :=
  valuation F (2 : F) = 1 → ∀ (r d : ℕ) (P : F[X]) (Q p : L[X]),
    Irreducible p → p.Monic → p ∣ Q →
    (∀ σ τ : L →ₐ[F] AlgebraicClosure F, σ ≠ τ → IsCoprime (Q.map σ.toRingHom) (Q.map τ.toRingHom)) →
    (∀ (σ : L →ₐ[F] AlgebraicClosure F) a, (Q.map σ.toRingHom).IsRoot a → ‖a‖ = 1 ∧
      ‖(P.map (algebraMap F (AlgebraicClosure F))).eval (-a)‖ = ‖(Q.map σ.toRingHom).eval (-a)‖) →
    kpStarSignFactor r P (restrictFactor F p) = kpStarSignFactor d Q p ∧
    valuation F ((kpStarFactorNorms r P (restrictFactor F p)).2 : F) =
      valuation F (Algebra.norm F ((kpStarFactorNorms d Q p).2 : L))

set_option maxHeartbeats 1200000 in
theorem restrictedStarFactor : RestrictedStarFactor F L := by
  intro h₂ r d P Q p hp hm hd hc he
  let q := restrictFactor F p
  have hq : Irreducible q := (restrictFactor_monic_irreducible hp).2
  obtain ⟨e, heq⟩ := (restrictFactor_map (F := F) hp hm fun σ τ h =>
    ((hc σ τ h).of_isCoprime_of_dvd_left (Polynomial.map_dvd σ.toRingHom hd)).of_isCoprime_of_dvd_right
      (Polynomial.map_dvd τ.toRingHom hd)).2
  let M := AdjoinRoot p
  let N := AdjoinRoot q
  let E := AlgebraicClosure F
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Fact (Irreducible q) := ⟨hq⟩
  let : FiniteDimensional L M := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : FiniteDimensional F M := Module.Finite.trans L _
  let : FiniteDimensional F N := (AdjoinRoot.powerBasis hq.ne_zero).finite
  let := FiniteExtension.normedField F N
  let := FiniteExtension.valuativeRel F N
  have := FiniteExtension.isLocalField F N
  let := FiniteExtension.normedField L M
  let := FiniteExtension.valuativeRel L M
  have := FiniteExtension.isLocalField L M
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L M).injective
  have : CharZero N := charZero_of_injective_algebraMap (algebraMap F N).injective
  let x : N := AdjoinRoot.root q
  let b : M := AdjoinRoot.root p
  let y := kpStarSecondEntry r P x
  let w := kpStarSecondEntry d Q b
  let z := e.symm w
  let τ : N →ₐ[F] E := IsAlgClosed.lift
  let ψ : M →ₐ[F] E := τ.comp e.symm.toAlgHom
  let σ : L →ₐ[F] E := ψ.comp (IsScalarTower.toAlgHom F L M)
  have hψ : ψ b = τ x := congrArg τ (e.symm_apply_eq.mpr heq.symm)
  have hσ : ψ.toRingHom.comp (algebraMap L M) = σ.toRingHom := rfl
  have hbq : (Q.map σ.toRingHom).IsRoot (τ x) := by
    have hb : aeval b Q = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_eq_zero]
      exact hd
    change (Q.map σ.toRingHom).eval (τ x) = 0
    rw [← hψ, ← hσ]
    exact (map_eval ψ.toRingHom Q b).symm.trans (by rw [hb, map_zero])
  obtain ⟨ha, heval⟩ := he σ _ hbq
  have ht (u : N) : ‖τ u‖ = ‖u‖ := by
    change spectralNorm F E (τ u) = spectralNorm F N u
    rw [spectralNorm, minpoly.algHom_eq τ τ.injective, ← spectralNorm]
  have hx : ‖x‖ = 1 := (ht x).symm.trans ha
  have hx0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have hb0 : b ≠ 0 := by rw [show b = e x from heq.symm]; exact (map_ne_zero_iff e e.injective).mpr hx0
  have hyz : ‖y‖ = ‖z‖ := by
    rw [← ht, ← ht z]
    change ‖τ.toRingHom (kpStarSecondEntry r P x)‖ = ‖ψ.toRingHom (kpStarSecondEntry d Q b)‖
    simp only [kpStarSecondEntry, map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat,
      map_eval, hσ, norm_div, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul]
    rw [show τ.toRingHom.comp (algebraMap F N) = algebraMap F E from τ.comp_algebraMap,
      show ψ.toRingHom b = τ.toRingHom x from hψ]
    exact congrArg (· / (‖(2 : E)‖ * ‖τ x‖)) heval
  have hw : w ≠ 0 ↔ y ≠ 0 := by
    rw [← map_ne_zero_iff e.symm e.symm.injective, ← norm_ne_zero_iff, ← norm_ne_zero_iff (a := y), hyz]
  rw [kpStarSignFactor, dite_eq_left hq, kpStarSignFactor, dite_eq_left hp,
    kpStarFactorNorms, dite_eq_left hq, kpStarFactorNorms, dite_eq_left hp]
  by_cases hy : y ≠ 0
  · have hw0 := hw.mpr hy
    have hxy : x ≠ 0 ∧ y ≠ 0 := ⟨hx0, hy⟩
    have hbw : b ≠ 0 ∧ w ≠ 0 := ⟨hb0, hw0⟩
    erw [dite_eq_left hxy, dite_eq_left hbw, dite_eq_left hxy, dite_eq_left hbw]
    constructor
    · let X := Units.mk0 x hx0
      let Y := Units.mk0 y hy
      let W := Units.mk0 w hw0
      let Z := Units.map e.symm.toRingEquiv.toMonoidHom W
      rw [← kpQuadraticSymbol_ringEquiv e.symm.toRingEquiv, show
        Units.map e.symm.toRingEquiv.toMonoidHom (Units.mk0 b hb0) = X from
          Units.ext (e.symm_apply_eq.mpr heq.symm)]
      change hilbertSymbol N X Y = hilbertSymbol N X Z
      apply div_eq_one.mp
      rw [← _root_.map_div]
      apply hilbertSymbol_eq_one_of_valuation_eq_one
      · apply (extension_valuation_eq_one_iff (F := F) _).2
        rw [← ht, map_ofNat, ← map_ofNat (algebraMap F E), norm_algebraMap', (base_norm_eq_one_iff _).2 h₂]
      · exact (extension_valuation_eq_one_iff (F := F) x).2 hx
      · apply (extension_valuation_eq_one_iff (F := F) _).2
        simp only [div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val]
        rw [← div_eq_mul_inv]
        change ‖y / z‖ = 1
        rw [norm_div, ← hyz, div_self (norm_ne_zero_iff.mpr hy)]
    · change valuation F (Algebra.norm F y) = valuation F (Algebra.norm F (Algebra.norm L w))
      rw [Algebra.norm_norm, ← Algebra.norm_eq_of_algEquiv e.symm w]
      exact val_norm_of_eq y z hyz
  · have hxy : ¬(x ≠ 0 ∧ y ≠ 0) := fun h => hy h.2
    have hbw : ¬(b ≠ 0 ∧ w ≠ 0) := fun h => hy (hw.mp h.2)
    erw [dite_eq_right hxy, dite_eq_right hbw, dite_eq_right hxy, dite_eq_right hbw]
    simp

end Langlands.KazhdanPatterson.BlockStar
