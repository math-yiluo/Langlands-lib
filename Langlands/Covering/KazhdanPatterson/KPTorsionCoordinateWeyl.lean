import Langlands.Covering.KazhdanPatterson.KPSplitFactorRelativeUnit
import Langlands.BaseChange.ScalarCoordinateWeyl
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight
import Langlands.Covering.KazhdanPatterson.KPTorsionRootSeparation
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.GaloisCohomology.Local.Arithmetic.Extension
import Langlands.LocalField.FiniteExtension

/-! # The normalized Weyl product from a torsion limit in field coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Filter ValuativeRel BaseChange _root_.Matrix _root_.Polynomial JacquetLanglands
open scoped _root_.Topology

attribute [local instance] LocalFieldTopology.t2Space

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Compatible valuations give the module topology for each finite factor field. -/
theorem kpFactorModuleTopology (F L : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [FiniteDimensional F L]
    [(valuation F).HasExtension (valuation L)] : IsModuleTopology F L := by
  let : ValuativeExtension F L := ⟨fun a b => by
    rw [(valuation L).vle_iff_le, (valuation F).vle_iff_le]
    exact (Valuation.HasExtension.val_isEquiv_comap (vR := valuation F)
      (vA := valuation L) a b).symm⟩
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  exact isModuleTopologyOfFiniteDimensional

/-- When powers converge in field coordinates to a generating torsion scalar, the
residue-normalized square-root Weyl discriminant factors over the coordinate fields. -/
def KPTorsionCoordinateWeyl (F : Type*) [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (r : ℕ) : Prop :=
  ∀ (ι : Type*) [Fintype ι] (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, (valuation F).HasExtension (valuation (L i))]
    (d : ι → ℕ) (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i)) (x : ∀ i, (L i)ˣ),
    IsRegularSemisimple g → (∀ v i, e (g.val *ᵥ v) i = (B i).val *ᵥ e v i) →
    Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) →
    ∀ (m : ℕ), valuation F (m : F) = 1 → (∀ i, x i ^ m = 1) →
    ∀ (q : ℕ → ℕ), (∀ j, 0 < q j) →
    (∀ i, Tendsto (fun j => B i ^ q j) atTop (𝓝 (scalar (x i)))) →
    kpWeylDiscriminantFactor g = ∏ i, kpWeylDiscriminantFactor (B i)

set_option maxHeartbeats 800000 in
theorem kpTorsionCoordinateWeyl [CharZero F] {r : ℕ} : KPTorsionCoordinateWeyl F r := by
  classical
  intro ι _ L _ _ _ _ _ _ _ d e g B x hg he hx m hm hxm q hq hlim
  let (i : ι) : IsModuleTopology F (L i) := kpFactorModuleTopology F (L i)
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let E := AlgebraicClosure F
  let : NontriviallyNormedField E := spectralNorm.nontriviallyNormedField F E
  let : NormedAlgebra F E := spectralNorm.normedAlgebra F E
  let : IsUltrametricDist E := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    exact isNonarchimedean_spectralNorm
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hm
  have hmE : ‖(m : E)‖ = 1 := by
    rw [← map_natCast (algebraMap F E), norm_algebraMap', ← norm_one (α := F),
      le_antisymm_iff, LocalGalois.localNormedField_le, LocalGalois.localNormedField_le, hm, map_one]
    exact ⟨le_rfl, le_rfl⟩
  have hpow (i) (σ : L i →ₐ[F] E) : σ (x i) ^ m = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hxm, Units.val_one, map_one]
  have hc (i) (σ : L i →ₐ[F] E) : Continuous σ.toRingHom :=
    σ.toLinearMap.continuous_of_finiteDimensional
  have hD : ‖algebraMap F E (weylDiscriminant g)‖ =
      ‖algebraMap F E (∏ i, Algebra.norm F (weylDiscriminant (B i)))‖ := by
    refine scalarCoordinateWeyl (F := F) (r := r) (NormedField.toAbsoluteValue E)
      ι L d e g B (fun i => (x i : L i)) hg he hx ?_
    intro i j σ τ hne a b ha hb
    exact kpTorsionRootSeparation (E := E) q m a b _ _ hq hm0 hmE (hpow i σ) (hpow j τ) hne
      (tendsto_root_powers_of_scalar_limit _ (hc i σ) (hlim i) ha)
      (tendsto_root_powers_of_scalar_limit _ (hc j τ) (hlim j) hb)
  rw [norm_algebraMap', norm_algebraMap', le_antisymm_iff, LocalGalois.localNormedField_le,
    LocalGalois.localNormedField_le, ← le_antisymm_iff] at hD
  rw [kpWeylDiscriminantFactor, Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq hD,
    map_prod, Real.sqrt_prod _ (fun _ _ => AbsoluteValue.nonneg _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [TwistedLocalDescent.residueNormalizedAbsoluteValue_norm]
  rfl

/-- The same torsion limit computes both Weyl factors in the power comparison. -/
theorem kpTorsionCoordinateWeyl_pair {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
    {ι : Type*} [Fintype ι] {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] [∀ i, (valuation F).HasExtension (valuation (L i))]
    {d : ι → ℕ} (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i)) (x : ∀ i, (L i)ˣ)
    (hg : IsRegularSemisimple (g ^ n)) (he : ∀ v i, e (g.val *ᵥ v) i = (B i).val *ᵥ e v i)
    (hx : Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)))
    {m : ℕ} (hm : valuation F (m : F) = 1) (hxm : ∀ i, x i ^ m = 1)
    (q : ℕ → ℕ) (hq : ∀ j, 0 < q j)
    (hlim : ∀ i, Tendsto (fun j => (B i ^ n) ^ q j) atTop (𝓝 (scalar (x i)))) :
    kpWeylDiscriminantFactor (g ^ n) = ∏ i, kpWeylDiscriminantFactor (B i ^ n) ∧
    kpWeylDiscriminantFactor g = ∏ i, kpWeylDiscriminantFactor (B i) := by
  have he' (k : ℕ) (v) (i) : e ((g ^ k).val *ᵥ v) i = (B i ^ k).val *ᵥ e v i := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ← mulVec_mulVec, ih, he, pow_succ,
        Units.val_mul, ← mulVec_mulVec]
  refine ⟨kpTorsionCoordinateWeyl (F := F) (r := r) ι L d e (g ^ n) (fun i => B i ^ n) x
    hg (he' n) hx m hm hxm q hq hlim, ?_⟩
  refine kpTorsionCoordinateWeyl (F := F) (r := r) ι L d e g B x (kp_regular_of_power hg)
    he hx m hm hxm (fun j => n * q j) (fun j => Nat.mul_pos (NeZero.pos n) (hq j)) ?_
  intro i
  simpa only [pow_mul] using hlim i

end Langlands.KazhdanPatterson
