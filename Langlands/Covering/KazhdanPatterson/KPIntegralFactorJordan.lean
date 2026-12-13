import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerHilbertWeight
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.BaseChange.OrbitalIntegral
import Langlands.Covering.KazhdanPatterson.KPScalarPowerRank
import Langlands.BaseChange.ScalarCoordinateRegularity

/-! # Jordan decomposition in the factors of a torsion centralizer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel KTheory _root_.Matrix BaseChange
open CharZeroLocalField (residueChar residueChar_prime)
open scoped _root_.Topology

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

/-- The Hilbert weight is trivial whenever the scalar has an `n`th root in the factor field. -/
theorem kpIntegralHilbertWeight_eq_one_of_root {F E : Type*} [Field F] [Field E]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (hζE : (primitiveRoots n E).Nonempty) (k : ℤ) {x : Eˣ} (hx : ∃ y : E, y ^ n = x) :
    kpIntegralHilbertWeight hζ hζE k x = 1 := by
  obtain ⟨y, hy⟩ := hx
  have hy0 : y ≠ 0 := by
    intro h
    exact x.ne_zero (by rw [← hy, h, zero_pow (NeZero.ne n)])
  have he : x = (Units.mk0 y hy0) ^ n := Units.ext (by simpa using hy.symm)
  have hp : hilbertNormResiduePairing hζE x = 1 := by
    rw [he, map_pow]
    ext b : 1
    exact Subtype.ext ((mem_rootsOfUnity _ _).mp
      (hilbertNormResiduePairing hζE (Units.mk0 y hy0) b).property)
  simp [kpIntegralHilbertWeight, hp]

private theorem factor_jordan {G : Type*} [Group G] [TopologicalSpace G]
    {ι : Type*} {N : ι → Type*} [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]
    {p : ℕ} {M : Subgroup G} (f : M ≃ₜ* (∀ i, N i)) (g s u : M)
    (h : IsTopologicalJordanDecomposition p g.val s.val u.val) (i : ι) :
    IsTopologicalJordanDecomposition p (f g i) (f s i) (f u i) := by
  obtain ⟨hg, hsu, ⟨m, hm, hpm, hs⟩, hu⟩ := h
  have hs' : s ^ m = 1 := Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hs)
  have hu' : Tendsto (fun j : ℕ => u ^ (p ^ j)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hu
  refine ⟨?_, ?_, ⟨m, hm, hpm, ?_⟩, ?_⟩
  · rw [show g = s * u from Subtype.ext hg, map_mul, Pi.mul_apply]
  · have h' : s * u = u * s := Subtype.ext hsu.eq
    change f s i * f u i = f u i * f s i
    rw [← Pi.mul_apply, ← map_mul, h', map_mul, Pi.mul_apply]
  · rw [← Pi.pow_apply, ← map_pow, hs', map_one, Pi.one_apply]
  · have hfc : Continuous f := f.continuous
    simpa only [Function.comp_def, map_pow, Pi.pow_apply, map_one, Pi.one_apply] using
      ((continuous_apply i).comp hfc).continuousAt.tendsto.comp hu'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]
  {ι : Type} [Fintype ι] {L : ι → Type} [∀ i, Field (L i)]
  [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]
  [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
  [∀ i, IsNonarchimedeanLocalField (L i)] {d : ι → ℕ}

/-- The factor data used to distinguish ordinary comparisons from the possible weighted one. -/
def KPIntegralFactorJordan (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (k : ℤ) {ι : Type} {L : ι → Type} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)] [∀ i, IsNonarchimedeanLocalField (L i)]
    {d : ι → ℕ} (x : ∀ i, (L i)ˣ) (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty)
    (G U : ∀ i, GeneralLinear (d i) (L i)) : Prop :=
    Set.Subsingleton {i | ¬ ∃ y : L i, y ^ n = x i} ∧
    ∃ S : ∀ i, GeneralLinear (d i) (L i), ∀ i,
      IsTopologicalJordanDecomposition (residueChar F) (G i) (S i) (U i) ∧
      S i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer ∧
      U i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer ∧
      JacquetLanglands.IsRegularSemisimple (G i ^ n) ∧
      (S i).val ^ n = algebraMap (L i) _ (x i) ∧
      (((∃ y : L i, y ^ n = x i) ∧ (S i).val.charpoly.Splits ∧
        kpIntegralHilbertWeight hζ (hζL i) k (x i) = 1) ∨
        (Irreducible (S i).val.charpoly ∧ d i ∣ n ∧ (d i).Prime ∧ r < 2 * d i ∧
          Module.finrank F (L i) = 1))

set_option maxHeartbeats 800000 in
/-- Transport the Jordan data to the factors. Apart from at most one factor, the torsion
part splits and the Hilbert weight is trivial. The exceptional factor
has prime rank and its coefficient field has degree one. -/
theorem kpIntegralFactorJordan
    (hc : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty) (k : ℤ)
    {g s u : GeneralLinear r F} (hgK : g ∈ integralSubgroup (Fin r) (FML.ringOfIntegers F))
    (h : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hreg : JacquetLanglands.IsRegularSemisimple (g ^ n))
    (hg : g ∈ glCentralizer (s ^ n)) (hu : u ∈ glCentralizer (s ^ n))
    (hd : ∀ i, 0 < d i) (x : ∀ i, (L i)ˣ) (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty)
    (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (f : glCentralizer (s ^ n) ≃ₜ* (∀ i, GeneralLinear (d i) (L i)))
    (he : ∀ v i, e ((s ^ n).val *ᵥ v) i = (x i : L i) • e v i)
    (hf : ∀ (b : glCentralizer (s ^ n)) v i, e (b.val.val *ᵥ v) i = (f b i).val *ᵥ e v i)
    (hJ : ∀ b : glCentralizer (s ^ n), b.val ∈ integralSubgroup (Fin r) (FML.ringOfIntegers F) ↔
      ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer) :
    KPIntegralFactorJordan F r n hζ k x hζL (f ⟨g, hg⟩) (f ⟨u, hu⟩) := by
  classical
  let s' : glCentralizer (s ^ n) := ⟨s, by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Commute.refl s).pow_right n⟩
  have hp (i : ι) : (f s' i).val ^ n = algebraMap (L i) _ (x i) := by
    rw [Matrix.ext_iff_mulVec]
    intro w
    have H := hf (s' ^ n) (e.symm (Pi.single i w)) i
    rw [Subgroup.coe_pow, show s'.val = s from rfl, he, LinearEquiv.apply_symm_apply,
      Pi.single_eq_same, map_pow, Pi.pow_apply, Units.val_pow_eq_pow_val] at H
    rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, H]
  obtain ⟨hr, huniq⟩ := kpScalarPowerRank_product hd e hc hn
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec) (fun i => (f s' i).val) x hp
  have hK : IsClosed (integralSubgroup (Fin r) (FML.ringOfIntegers F) : Set (GeneralLinear r F)) :=
    (GeneralLinearGroup.isCompact_integralSubgroup (Fin r) (valuation F).integer
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)).isClosed
  obtain ⟨hsK, huK⟩ := (h.mem_subgroup_iff (residueChar_prime F).pos _ hK).mp hgK
  refine ⟨huniq, f s', fun i => ⟨factor_jordan f ⟨g, hg⟩ s' ⟨u, hu⟩ h i,
    (hJ s').mp hsK i, (hJ ⟨u, hu⟩).mp huK i, ?_, hp i, ?_⟩⟩
  · apply regularSemisimple_scalarCoordinate e (g ^ n) (fun j => f ⟨g, hg⟩ j ^ n) _ hreg i
    intro v j
    simpa only [Subgroup.coe_pow, map_pow, Pi.pow_apply] using hf (⟨g, hg⟩ ^ n) v j
  · rcases hr i with ⟨hy, hsplit⟩ | hexc
    · exact Or.inl ⟨hy, hsplit, kpIntegralHilbertWeight_eq_one_of_root hζ (hζL i) k hy⟩
    · exact Or.inr hexc

end Langlands.KazhdanPatterson
