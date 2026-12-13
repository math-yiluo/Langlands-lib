import Langlands.Covering.KazhdanPatterson.KPIntegralTorsionCentralizerCharacter
import Langlands.Covering.KazhdanPatterson.KPRelativeUnitProduct
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases

/-! # Reduction to weighted unit comparisons over the factor fields -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel KTheory _root_.Matrix _root_.Polynomial BaseChange MeasureTheory
open CharZeroLocalField (residueChar residueChar_prime valuation_natCast_eq_one)

attribute [local instance] trivialCoefficientAction
attribute [local instance] glMeasurableSpace glBorelSpace LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
open MeasureTheory.Measure

private theorem factor_commute {M : Type*} [Group M] [TopologicalSpace M]
    {ι : Type*} {N : ι → Type*} [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]
    (f : M ≃ₜ* (∀ i, N i)) (g : M)
    (h : ∀ x y : M, Commute x g → Commute y g → Commute x y)
    (i : ι) (x y : Subgroup.centralizer ({f g i} : Set (N i))) : x * y = y * x := by
  classical
  let j (z : N i) : M := f.symm (Pi.mulSingle i z)
  have hj (z : Subgroup.centralizer ({f g i} : Set (N i))) : Commute (j z.val) g := by
    change j z.val * g = g * j z.val
    apply f.injective
    simp only [map_mul, j, f.apply_symm_apply]
    funext l
    rw [Pi.mul_apply, Pi.mul_apply]
    by_cases hl : l = i
    · subst l
      rw [Pi.mulSingle_eq_same]
      exact Subgroup.mem_centralizer_singleton_iff.mp z.property
    rw [Pi.mulSingle_eq_of_ne hl, one_mul, mul_one]
  apply Subtype.ext
  have he := congrFun (congrArg f (h _ _ (hj x) (hj y)).eq) i
  change x.val * y.val = y.val * x.val
  simpa only [map_mul, j, f.apply_symm_apply, Pi.mul_apply, Pi.mulSingle_eq_same] using he

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n r : ℕ}

local notation "G" => GeneralLinear (r + 1) F
local notation "K" => integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F)

private theorem relativeComparison_factors {ι : Type} [Fintype ι] {L : ι → Type}
    [∀ i, Field (L i)] [∀ i, ValuativeRel (L i)] [∀ i, TopologicalSpace (L i)]
    [∀ i, IsNonarchimedeanLocalField (L i)] {d : ι → ℕ}
    (M : Subgroup G) (g u : M) (hreg : JacquetLanglands.IsRegularSemisimple (g.val ^ n))
    (f : M ≃ₜ* (∀ i, GeneralLinear (d i) (L i)))
    (hJ : ∀ b : M, b.val ∈ K ↔ ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer)
    (ω : (∀ i, GeneralLinear (d i) (L i)) →* ℂˣ)
    (χ : ∀ i, GeneralLinear (d i) (L i) →* ℂˣ) (hχ : ∀ x, ω x = ∏ i, χ i (x i))
    (a b : ι → ℂ) (z : ℂ)
    (hcomp : ∀ i, RelativeUnitComparison (integralSubgroup (Fin (d i)) (valuation (L i)).integer)
      (f g i) (f u i) (χ i) (a i) (b i)) :
    RelativeUnitComparison ((K).subgroupOf M) g u (ω.comp f.toMonoidHom)
      (z * ∏ i, a i) (z * ∏ i, b i) := by
  have hc (x : M) (hx : Commute x g) : x.val ∈ glCentralizer (g.val ^ n) := by
    rw [glCentralizer_pow_of_regular hreg, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff]
    exact congrArg (fun y : M => y.val) hx.eq
  have hcomm (x y : M) (hx : Commute x g) (hy : Commute y g) : Commute x y := by
    exact Subtype.ext (congrArg (fun t : glCentralizer (g.val ^ n) => t.val)
      (glCentralizer_mul_comm hreg ⟨_, hc x hx⟩ ⟨_, hc y hy⟩))
  let J (i : ι) := integralSubgroup (Fin (d i)) (valuation (L i)).integer
  let D (i : ι) := Subgroup.centralizer ({f g i} : Set (GeneralLinear (d i) (L i)))
  let : ∀ i, LocallyCompactSpace (D i) := fun i => (Set.isClosed_centralizer {f g i}).locallyCompactSpace
  let μ (i : ι) : Measure (GeneralLinear (d i) (L i)) := Measure.haar
  let : ∀ i, (μ i).IsHaarMeasure := fun _ => inferInstance
  let : ∀ i, (μ i).IsMulRightInvariant := fun i => generalLinear_haar_rightInvariant _ _ (μ i)
  let τ (i : ι) : Measure (D i) := Measure.haar
  let : ∀ i, (τ i).IsHaarMeasure := fun _ => inferInstance
  let : ∀ i, (τ i).IsMulRightInvariant := fun i => ⟨fun x => by
    have he : (· * x) = (x * ·) := funext fun y => factor_commute f g hcomm i y x
    rw [he, map_mul_left_eq_self]⟩
  have hk (x : M) : x ∈ (K).subgroupOf M ↔ f x ∈ Subgroup.pi Set.univ J := by
    simp only [Subgroup.mem_subgroupOf, Subgroup.mem_pi, Set.mem_univ, true_implies]
    exact hJ x
  have hp := RelativeUnitComparison.pi J (f g) (f u) ω χ hχ a b hcomp μ τ
  have he := RelativeUnitComparison.of_equiv (ω := ω.comp f.toMonoidHom) f hk (fun _ => rfl) hp
  intro C hg hu hw ν hν hr
  rw [mul_assoc, mul_assoc]
  exact congrArg (z * ·) (he C hg hu hw ν hν hr)

/-- The factorwise weighted comparisons and the compatibility of their coefficients
with the ambient Weyl factors and star coefficient. -/
def KPIntegralFactorComparisons {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c k : ℤ)
    (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  ∀ g ∈ integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F), ∀ s u : GeneralLinear (r + 1) F,
    IsTopologicalJordanDecomposition (residueChar F) g s u →
    ¬ n.Coprime (orderOf s) → JacquetLanglands.IsRegularSemisimple (g ^ n) →
    ∀ (hg : g ∈ glCentralizer (s ^ n)) (hu : u ∈ glCentralizer (s ^ n))
      (m : ℕ), valuation F (m : F) = 1 → s ^ m = 1 →
    ∀ (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Field (L i)]
      [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]
      [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
      [∀ i, IsNonarchimedeanLocalField (L i)]
      [∀ i, (valuation F).HasExtension (valuation (L i))]
      (d : ι → ℕ), (∀ i, 0 < d i) → ∀ (x : ∀ i, (L i)ˣ)
      (hζL : ∀ i, (primitiveRoots n (L i)).Nonempty)
      (e : (Fin (r + 1) → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
      (f : glCentralizer (s ^ n) ≃ₜ* (∀ i, GeneralLinear (d i) (L i))),
      Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) →
      (∀ i, x i ^ m = 1) →
      (∀ v i, e ((s ^ n).val *ᵥ v) i = (x i : L i) • e v i) →
      (∀ v, (∀ j, valuation F (v j) ≤ 1) ↔ ∀ i j, valuation (L i) (e v i j) ≤ 1) →
      (∀ (b : glCentralizer (s ^ n)) v i, e (b.val.val *ᵥ v) i = (f b i).val *ᵥ e v i) →
      (∀ b : glCentralizer (s ^ n), b.val ∈ integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F) ↔
        ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer) →
      ∃ (a b : ι → ℂ) (z : ℂ),
        (kpWeylDiscriminantFactor (g ^ n) : ℂ) * (↑(ε (kpTwistedStarCoefficient hn H c g))⁻¹ : ℂ) =
          z * ∏ i, a i ∧
        (kpWeylDiscriminantFactor g : ℂ) = z * ∏ i, b i ∧
        ∀ i, RelativeUnitComparison (integralSubgroup (Fin (d i)) (valuation (L i)).integer)
          (f ⟨g, hg⟩ i) (f ⟨u, hu⟩ i)
          (ε.comp ((kpIntegralHilbertWeight hζ (hζL i) k (x i)).comp
            (determinant (n := d i))))⁻¹ (a i) (b i)


set_option maxHeartbeats 1000000 in
/-- Assemble the weighted comparisons from the factor fields in the noncoprime case. -/
theorem kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons [CharZero F] [NeZero n]
    (hn : (n : F) ≠ 0) (hnp : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c k : ℤ)
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist H c))))
    (hD : D.base.toSubgroup = K) (ε : rootsOfUnity n F →* ℂˣ)
    (hσ : ∀ t u : Fin (r + 1) → Fˣ, (κ.pointwiseMul (determinantTwist H c))
      (diagonalUnits t, diagonalUnits u) = torusPairing (hilbertNormResiduePairing hζ ^ k) c t u)
    (hfac : KPIntegralFactorComparisons (r := r) hn hζ H c k ε) :
    KPIntegralNoncoprimeCentralizerIdentity hn κ H c D ε := by
  intro g hg s u h hnc hreg
  have hp := residueChar_prime F
  have hK : IsClosed (K : Set G) :=
    (GeneralLinearGroup.isCompact_integralSubgroup (Fin (r + 1)) (valuation F).integer
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)).isClosed
  have hs : s ∈ D.base := by
    change s ∈ D.base.toSubgroup
    rw [hD]; exact ((h.mem_subgroup_iff hp.pos K hK).mp hg).1
  have hgM : g ∈ glCentralizer (s ^ n) := by
    apply glCentralizer_le_pow_jordanPart h n
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
  have huM : u ∈ glCentralizer (s ^ n) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact h.2.1.symm.pow_right n
  obtain ⟨m, _, hpm, hsm⟩ := h.2.2.1
  have hn' := valuation_natCast_eq_one F (hp.coprime_iff_not_dvd.mp hnp.symm)
  have hm := valuation_natCast_eq_one F (hp.coprime_iff_not_dvd.mp hpm)
  obtain ⟨ι, _, L, _, _, _, _, _, _, _, d, hd, x, hζL, e, f, hx, hxm, he, hl, hf, hj, hω⟩ :=
    kpIntegralTorsionCentralizerCharacter hζ _ c k hσ hn' D hD s hs m hm hsm
  have hJ (b : glCentralizer (s ^ n)) : b.val ∈ K ↔
      ∀ i, f b i ∈ integralSubgroup (Fin (d i)) (valuation (L i)).integer := by
    rw [← hD]; exact hj b
  obtain ⟨a, b, z, ha, hb, hac⟩ := hfac g hg s u h hnc hreg hgM huM m hm hsm ι L d hd x hζL
    e f hx hxm he hl hf hJ
  let ω := (ε.comp (kpIntegralHilbertProduct (d := d) hζ hζL k x))⁻¹
  let χ (i : ι) := (ε.comp ((kpIntegralHilbertWeight hζ (hζL i) k (x i)).comp
    (determinant (n := d i))))⁻¹
  have hχ (y : ∀ i, GeneralLinear (d i) (L i)) : ω y = ∏ i, χ i (y i) := by
    simp only [ω, χ, MonoidHom.inv_apply, MonoidHom.comp_apply, kpIntegralHilbertProduct,
      MonoidHom.coe_mk, OneHom.coe_mk, map_prod, Finset.prod_inv_distrib]
  refine kpIntegralCentralizerIdentity_of_relativeUnitComparison hn κ H c D ε hD hnp hs h hreg
    hgM huM (ω.comp f.toMonoidHom) ?_ ?_
  · intro y hy
    rw [hω y hy]
    rfl
  · rw [ha, hb]
    exact relativeComparison_factors (F := F) (n := n) (r := r) (d := d) (L := L)
      (glCentralizer (s ^ n)) ⟨g, hgM⟩ ⟨u, huM⟩ hreg f hJ ω χ hχ a b z hac

end Langlands.KazhdanPatterson
