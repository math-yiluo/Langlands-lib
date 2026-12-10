import Langlands.Shimura.Unitary.KottwitzGoodPrimesAdelic
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularLevel

/-! # The local image of a compact open under an integral chart -/

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped NumberField TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global Langlands.Shimura.AlgebraInvolution

section LocalEvaluation

variable {A : Type w} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable (ρ : AlgebraInvolution ℚ A) {ι : Type*} (b : Module.Basis ι ℚ A)

private theorem repr_finiteLocalMap (p : FinitePlace ℚ) (g : ρ.FiniteAdelicPoints) (i : ι) :
    (b.baseChange (FiniteCompletion ℚ p)).repr (ρ.finiteLocalMap p g).1.1.val i =
      ((b.baseChange (FiniteAdeles ℚ)).repr g.1.1.val i) p :=
  repr_changeCoefficients b (finiteEvaluation p) g.1.1.val i

omit [Module.Finite ℚ A] in
private theorem continuous_adelicCoordinate (i : ι) :
    Continuous (fun g : ρ.FiniteAdelicPoints => (b.baseChange (FiniteAdeles ℚ)).repr g.1.1.val i) := by
  let S := FiniteAdeles ℚ
  let : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)
  let L : (S ⊗[ℚ] A) →ₗ[S] S := (Finsupp.lapply i).comp (b.baseChange S).repr.toLinearMap
  exact (IsModuleTopology.continuous_of_linearMap L).comp
    (Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val))

variable [Fintype ι]

/-- Compactness bounds the local coordinates of every element of a level uniformly. -/
private theorem eventually_integral_finiteLocalMap (J : CompactOpenLevel ρ.FiniteAdelicPoints) :
    ∀ᶠ p : FinitePlace ℚ in cofinite, ∀ g ∈ J.subgroup, ∀ i,
      (b.baseChange (FiniteCompletion ℚ p)).repr (ρ.finiteLocalMap p g).1.1.val i ∈
        p.adicCompletionIntegers ℚ := by
  have h (i : ι) : ∀ᶠ p : FinitePlace ℚ in cofinite, ∀ g ∈ J.subgroup,
      (b.baseChange (FiniteCompletion ℚ p)).repr (ρ.finiteLocalMap p g).1.1.val i ∈
        p.adicCompletionIntegers ℚ := by
    obtain ⟨T, hT⟩ := exists_finset_integral_of_isCompact
      (J.isCompact.image (continuous_adelicCoordinate ρ b i))
    filter_upwards [T.eventually_cofinite_notMem] with p hp g hg
    rw [repr_finiteLocalMap]
    exact hT _ ⟨g, hg, rfl⟩ p hp
  exact (eventually_all.mpr h).mono fun _ hp g hg i => hp i g hg

/-- Openness includes every point supported at a single sufficiently good place whose
unit, inverse and multiplier data are integral. -/
private theorem eventually_mem_of_supported (J : CompactOpenLevel ρ.FiniteAdelicPoints) :
    ∀ᶠ p : FinitePlace ℚ in cofinite, ∀ g : ρ.FiniteAdelicPoints,
      (∀ q : FinitePlace ℚ, q ≠ p → ρ.finiteLocalMap q g = 1) →
      (∀ i, (b.baseChange (FiniteCompletion ℚ p)).repr (ρ.finiteLocalMap p g).1.1.val i ∈
        p.adicCompletionIntegers ℚ) →
      (∀ i, (b.baseChange (FiniteCompletion ℚ p)).repr (ρ.finiteLocalMap p g⁻¹).1.1.val i ∈
        p.adicCompletionIntegers ℚ) →
      (ρ.finiteLocalMap p g).1.2.val ∈ p.adicCompletionIntegers ℚ →
      (ρ.finiteLocalMap p g⁻¹).1.2.val ∈ p.adicCompletionIntegers ℚ → g ∈ J.subgroup := by
  have hJ : (J.subgroup : Set ρ.FiniteAdelicPoints) ∈ 𝓝 1 :=
    J.openSubgroup.isOpen.mem_nhds J.subgroup.one_mem
  obtain ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, ht₃, ht₄, ht⟩ :=
    points_exists_of_mem_nhds_one ρ b (FiniteAdeles ℚ) hJ
  have hN {a : FiniteAdeles ℚ} {t : Set (FiniteAdeles ℚ)} (h : t ∈ 𝓝 a) :
      ∀ᶠ p : FinitePlace ℚ in cofinite, ∀ z : FiniteAdeles ℚ,
        (∀ q, q ≠ p → z q = a q) →
        z p ∈ p.adicCompletionIntegers ℚ → a p ∈ p.adicCompletionIntegers ℚ → z ∈ t := by
    obtain ⟨T, hT⟩ := exists_finset_single_mem_of_mem_nhds h
    filter_upwards [T.eventually_cofinite_notMem] with p hp z hz hzint haint
    exact hT p hp z hz (sub_mem hzint haint)
  have h1 := eventually_all.mpr fun i => hN (ht₁ i)
  have h2 := eventually_all.mpr fun i => hN (ht₂ i)
  have hbase := eventually_all.mpr fun i => FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
    ((algebraMap ℚ (FiniteAdeles ℚ)) (b.repr 1 i))
  filter_upwards [h1, h2, hN ht₃, hN ht₄, hbase] with p hp₁ hp₂ hp₃ hp₄ hpbase g hg hpos hneg hm hmi
  have hsupp (z : ρ.FiniteAdelicPoints) (hz : ∀ q, q ≠ p → ρ.finiteLocalMap q z = 1)
      (q : FinitePlace ℚ) (hq : q ≠ p) (i : ι) :
      ((b.baseChange (FiniteAdeles ℚ)).repr z.1.1.val i) q =
        (algebraMap ℚ (FiniteAdeles ℚ) (b.repr 1 i)) q := by
    rw [← repr_finiteLocalMap ρ b, hz q hq]
    exact repr_one b (FiniteCompletion ℚ q) i
  have hgInv (q : FinitePlace ℚ) (hq : q ≠ p) : ρ.finiteLocalMap q g⁻¹ = 1 := by
    rw [map_inv, hg q hq, inv_one]
  refine ht g ?_ ?_ ?_ ?_
  · intro i
    exact hp₁ i _ (fun q hq => hsupp g hg q hq i)
      (repr_finiteLocalMap ρ b p g i ▸ hpos i) (hpbase i)
  · intro i
    exact hp₂ i _ (fun q hq => hsupp g⁻¹ hgInv q hq i)
      (repr_finiteLocalMap ρ b p g⁻¹ i ▸ hneg i) (hpbase i)
  · exact hp₃ _ (fun q hq => congrArg (fun z : ρ.Points (FiniteCompletion ℚ q) => z.1.2.val)
      (hg q hq)) hm (one_mem _)
  · exact hp₄ _ (fun q hq => congrArg (fun z : ρ.Points (FiniteCompletion ℚ q) => z.1.2.val)
      (hgInv q hq)) hmi (one_mem _)


end LocalEvaluation

section GoodPrimes

variable {E : Type u} {K : Type v} {A : Type}
variable [Field E] [NumberField E] [NumberField.IsTotallyReal E]
variable [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {ι : Type*} (b : Module.Basis ι ℚ A)
variable {n : ℕ} {σ : SecondKindInvolution E K A} {p : FinitePlace ℚ}

variable (σ p)

private theorem mem_level_iff_coordinates {c : UnramifiedChart σ p n}
    (hc : c.isIntegralIn b) (g : LocalPoints σ p) :
    g ∈ c.level ↔
      (∀ i, (b.baseChange (p.adicCompletion ℚ)).repr g.1.1.val i ∈ p.adicCompletionIntegers ℚ) ∧
      (∀ i, (b.baseChange (p.adicCompletion ℚ)).repr (g⁻¹ : LocalPoints σ p).1.1.val i ∈
        p.adicCompletionIntegers ℚ) := by
  change ((pointUnit c.charts g : MatrixProduct K p n) ∈ integralMatrices K p n ∧
    ((pointUnit c.charts g)⁻¹ : (MatrixProduct K p n)ˣ).val ∈ integralMatrices K p n) ↔ _
  rw [← map_inv]
  change (chartEquiv c.charts g.1.1.val ∈ integralMatrices K p n ∧
    chartEquiv c.charts (g⁻¹ : LocalPoints σ p).1.1.val ∈ integralMatrices K p n) ↔ _
  rw [hc _, hc _]

/-- The similitude equation and preservation of the integral matrices by the involution
force the multiplier to be integral whenever a coordinate of `1` is an integer unit. -/
private theorem multiplier_integral_of_mem_level {c : UnramifiedChart σ p n}
    (hc : c.isIntegralIn b) {i : ι} (hi : b.repr 1 i ≠ 0)
    (hiInv : algebraMap ℚ (p.adicCompletion ℚ) (b.repr 1 i)⁻¹ ∈ p.adicCompletionIntegers ℚ)
    {g : LocalPoints σ p} (hg : g ∈ c.level) : g.1.2.val ∈ p.adicCompletionIntegers ℚ := by
  let ρ := σ.rationalInvolution.baseChange (p.adicCompletion ℚ)
  let X := chartEquiv c.charts g.1.1.val
  have hX : X ∈ integralMatrices K p n := hg.1
  have hθ : transportedInvolution σ c.charts X ∈ integralMatrices K p n := by
    intro q a d
    rw [c.involution_eq]
    exact c.conj_integer q _ (hX _ _ _)
  have hprod := mul_mem hX hθ
  have hscalar : g.1.1.val * ρ g.1.1.val = algebraMap (p.adicCompletion ℚ)
      (p.adicCompletion ℚ ⊗[ℚ] A) g.1.2.val := (ρ.mem_similitudes_iff g.1).mp g.2
  change X * chartEquiv c.charts (ρ ((chartEquiv c.charts).symm X)) ∈
    integralMatrices K p n at hprod
  rw [show (chartEquiv c.charts).symm X = g.1.1.val from RingEquiv.symm_apply_apply _ _,
    ← _root_.map_mul, hscalar] at hprod
  have hm := (hc _).mp hprod i
  rw [repr_algebraMap] at hm
  have h := mul_mem hm hiInv
  rwa [mul_assoc, ← _root_.map_mul, mul_inv_cancel₀ hi, _root_.map_one, mul_one] at h

variable [Module.Finite ℚ A] [Fintype ι]

/-- Outside a finite set, an integral chart realizes the local projection of a
fixed compact open level. -/
theorem exists_integralChart_localImage_of_cofinite (D : CentralSimpleUnitaryData E K A n)
    (hcharts : ∀ᶠ p : FinitePlace ℚ in cofinite, IsUnramifiedAt p K ∧
      ∃ c : UnramifiedChart D.toSecondKindInvolution p n, c.isIntegralIn b)
    (J : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) :
    ∃ S : Finset ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ∉ S →
      IsUnramifiedAt (rationalPrimePlace ℓ) K ∧
      ∃ c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace ℓ) n,
        c.isIntegralIn b ∧
          (c.level : Set (LocalPoints D.toSecondKindInvolution (rationalPrimePlace ℓ))) =
            (fun g => (localSplit ℓ D.rationalInvolution g).1) ''
              (J.subgroup : Set D.rationalInvolution.FiniteAdelicPoints) := by
  classical
  let ρ := D.rationalInvolution
  let : IsSimpleRing A := D.simple
  obtain ⟨i, hi⟩ : ∃ i, b.repr 1 i ≠ 0 := by
    by_contra! h
    have he : b.repr 1 = b.repr 0 := by ext j; simp [h j]
    exact one_ne_zero (b.repr.injective he)
  have hInv := FiniteAdeleRing.cofinite_mem_adicCompletionIntegers
    (algebraMap ℚ (FiniteAdeles ℚ) (b.repr 1 i)⁻¹)
  have hgood := hcharts.and ((eventually_integral_finiteLocalMap ρ b J).and
    ((eventually_mem_of_supported ρ b J).and hInv))
  let bad := (eventually_cofinite.mp hgood).toFinset
  let e : FinitePlace ℚ ≃ Nat.Primes := Rat.HeightOneSpectrum.primesEquiv
  refine ⟨bad.image (fun p => (e p).1), ?_⟩
  intro ℓ hℓ hnot
  let p := rationalPrimePlace ℓ
  have hpb : p ∉ bad := by
    intro hp
    exact hnot (Finset.mem_image.mpr ⟨p, hp,
      congrArg Subtype.val (e.apply_symm_apply ⟨ℓ, hℓ.out⟩)⟩)
  obtain ⟨⟨hunram, c, hc⟩, hupper, hlower, hiInv⟩ :=
    not_not.mp (fun hb => hpb ((Set.Finite.mem_toFinset _).mpr hb))
  refine ⟨hunram, c, hc, ?_⟩
  ext x
  constructor
  · intro hx
    let g := localInclusion ℓ ρ x
    have hg : (localSplit ℓ ρ g).1 = x := by
      change (localSplit ℓ ρ (localInclusion ℓ ρ x)).1 = x
      rw [localInclusion_apply, ContinuousMulEquiv.apply_symm_apply]
    have he : ρ.finiteLocalMap p g = x := (localSplit_apply_fst ℓ ρ g).symm.trans hg
    have hg' : ρ.finiteLocalMap p g ∈ c.level := he.symm ▸ hx
    have hgi : ρ.finiteLocalMap p g⁻¹ ∈ c.level := by
      rw [map_inv]
      exact c.level.inv_mem hg'
    have hcoords (z : ρ.FiniteAdelicPoints) (hz : ρ.finiteLocalMap p z ∈ c.level) :=
      (mem_level_iff_coordinates b D.toSecondKindInvolution p hc _).mp hz |>.1
    have hm (z : ρ.FiniteAdelicPoints) (hz : ρ.finiteLocalMap p z ∈ c.level) :=
      multiplier_integral_of_mem_level b D.toSecondKindInvolution p hc hi hiInv hz
    have hgJ := hlower g (fun q hq => finiteLocalMap_localInclusion_of_not_mem ρ ℓ q
      (fun h => hq (eq_rationalPrimePlace ℓ h)) x)
      (hcoords g hg') (hcoords g⁻¹ hgi) (hm g hg') (hm g⁻¹ hgi)
    exact ⟨g, hgJ, hg⟩
  · rintro ⟨g, hg, rfl⟩
    change (localSplit ℓ ρ g).1 ∈ c.level
    rw [localSplit_apply_fst]
    refine (mem_level_iff_coordinates b D.toSecondKindInvolution p hc _).2 ⟨hupper g hg, ?_⟩
    rw [← map_inv]
    exact hupper g⁻¹ (J.subgroup.inv_mem hg)

end GoodPrimes

end Langlands.Shimura.KottwitzUnramified
