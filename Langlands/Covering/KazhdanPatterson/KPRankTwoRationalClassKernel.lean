import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitCutoffOrbit
import Langlands.TraceFormula.GeneralLinearCompactClassFiniteness
import Langlands.TraceFormula.TwistedKernelOperator
import Langlands.TraceFormula.TwistedGeometricSide

noncomputable section
open MeasureTheory Set
open scoped CompactlySupported Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.Global.EisensteinConstantTerm (AmbientCosets)
open private exists_isCompatible_count_inf from Langlands.TraceFormula.TwistedGeometricSide
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {A G : Type*} [Group A] [Group G] (Γ : Subgroup G) (σ : A →* G)

/-- The part of the ordinary diagonal kernel indexed by a given rational conjugacy class. -/
def rationalClassKernel (u : G → ℂ) (D : ConjClasses A) (p : LeftQuotient Γ) : ℂ :=
  ∑' x : {x : A // ConjClasses.mk x = D}, u (p.out⁻¹ * σ x.val * p.out)

/-- Classes with some ambient conjugate in the support of the test. -/
def rationalClassSupport (u : G → ℂ) : Set (ConjClasses A) :=
  {D | ∃ x : A, ConjClasses.mk x = D ∧ ∃ g : G, u (g⁻¹ * σ x * g) ≠ 0}

theorem rationalClassKernel_eq_zero (u : G → ℂ) {D : ConjClasses A}
    (h : D ∉ rationalClassSupport σ u) (p : LeftQuotient Γ) :
    rationalClassKernel Γ σ u D p = 0 := by
  unfold rationalClassKernel
  refine (tsum_congr fun x => ?_).trans tsum_zero
  by_contra hx
  exact h ⟨x.val,x.property,p.out,hx⟩

variable {Γ σ} (hi : Function.Injective σ) (hΓ : σ.range = Γ)

private theorem quotient_eq_iff (Z : Subgroup G) (δ : G)
    (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * δ * g = δ) (x y : Γ) :
    LeftCosetSpace.mk ((Γ ⊓ Z : Subgroup G).subgroupOf Γ) x =
    LeftCosetSpace.mk ((Γ ⊓ Z : Subgroup G).subgroupOf Γ) y ↔
    x.val⁻¹ * δ * x.val = y.val⁻¹ * δ * y.val := by
  rw [LeftCosetSpace.mk_eq_mk_iff]
  change (y.val * x.val⁻¹ ∈ Γ ∧ y.val * x.val⁻¹ ∈ Z) ↔ _
  rw [and_iff_right (Γ.mul_mem y.property (Γ.inv_mem x.property)), hZ]
  constructor
  · intro h
    calc
      _ = x.val⁻¹ * ((y.val * x.val⁻¹)⁻¹ * δ * (y.val * x.val⁻¹)) * x.val := by rw [h]
      _ = _ := by group
  · intro h
    calc
      _ = x.val * (y.val⁻¹ * δ * y.val) * x.val⁻¹ := by group
      _ = _ := by rw [← h]; group

include hi hΓ in
/-- Periodization over centralizer cosets counts the rational class exactly once. -/
theorem rationalClassKernel_eq_series (Z : Subgroup G) (δ : A)
    (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * σ δ * g = σ δ) (u : G → ℂ)
    {f : LeftQuotient Z → ℂ} (hf : ∀ g, f (leftQuotientMap Z g) = u (g⁻¹ * σ δ * g)) :
    rationalClassKernel Γ σ u (ConjClasses.mk δ) = rationalOrbitSeries Γ Z f := by
  let B := {x : A // ConjClasses.mk x = ConjClasses.mk δ}
  let L := (Γ ⊓ Z : Subgroup G).subgroupOf Γ
  have hex (x : B) : ∃ k : Γ, k.val⁻¹ * σ δ * k.val = σ x.val := by
    obtain ⟨a,ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp x.property.symm)
    refine ⟨⟨σ a⁻¹, hΓ ▸ (show σ a⁻¹ ∈ σ.range from ⟨_,rfl⟩)⟩,?_⟩
    change (σ a⁻¹)⁻¹ * σ δ * σ a⁻¹ = _
    rw [← ha, map_mul, map_mul, map_inv, inv_inv]
  choose k hk using hex
  let j := fun x => LeftCosetSpace.mk L (k x)
  have hj : Function.Bijective j := by
    constructor
    · intro x y he
      have h := (quotient_eq_iff Z (σ δ) hZ (k x) (k y)).mp he
      rw [hk,hk] at h
      exact Subtype.ext (hi h)
    · intro c
      obtain ⟨a,ha⟩ := show c.out.val ∈ σ.range from hΓ.symm ▸ c.out.property
      let x : B := ⟨a⁻¹ * δ * a, (ConjClasses.mk_eq_mk_iff_isConj.mpr
        (isConj_iff.mpr ⟨a⁻¹,by rw [inv_inv]⟩)).symm⟩
      refine ⟨x, Eq.trans ((quotient_eq_iff Z (σ δ) hZ (k x) c.out).mpr ?_) (Quotient.out_eq c)⟩
      rw [hk, ← ha]
      exact by simp only [x, map_mul, map_inv]
  funext p
  let e : B ≃ AmbientCosets Γ (Γ ⊓ Z) := Equiv.ofBijective j hj
  unfold rationalClassKernel rationalOrbitSeries LeftCosetSpace.periodization
  rw [← e.tsum_eq]
  apply tsum_congr
  intro x
  have hm : LeftCosetSpace.mk L (k x) = LeftCosetSpace.mk L (e x).out := (Quotient.out_eq (e x)).symm
  have h := (quotient_eq_iff Z (σ δ) hZ _ _).mp hm
  dsimp only
  rw [hf, ← hk x, h, mul_inv_rev]
  simp only [mul_assoc]

variable [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [DiscreteTopology Γ]

include hi hΓ in
theorem hasSum_rationalClassKernel (u : C_c(G, ℂ)) (p : LeftQuotient Γ) :
    HasSum (fun D => rationalClassKernel Γ σ u D p)
      (twistedKernelDiagonal Γ (MonoidHom.id _) (fun _ h => h) u p) := by
  let i := fun x : A => (⟨σ x,hΓ ▸ (show σ x ∈ σ.range from ⟨_,rfl⟩)⟩ : Γ)
  have hb : Function.Bijective i := by
    refine ⟨fun _ _ h => hi (congrArg Subtype.val h), ?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨a,ha⟩ := show x ∈ σ.range from hΓ.symm ▸ hx
    exact ⟨a,Subtype.ext ha⟩
  let v := fun γ : Γ => u (p.out⁻¹ * γ.val * p.out)
  have hs : Summable v := by
    apply summable_of_hasFiniteSupport
    exact (finite_twistedKernel_support Γ (MonoidHom.id G) continuous_id u
      (isCompact_singleton (x := p.out)) (isCompact_singleton (x := p.out))).subset
      fun γ h => ⟨p.out,rfl,p.out,rfl,h⟩
  have ht : HasSum v (twistedKernelDiagonal Γ (MonoidHom.id _) (fun _ h => h) u p) := by
    convert hs.hasSum using 1
    conv_lhs => rw [← Quotient.out_eq p]
    rfl
  exact ((Equiv.ofBijective i hb).hasSum_iff.mpr ht).tsum_fiberwise ConjClasses.mk

section Finiteness
variable {F : Type*} [Field F] [NumberField F] {n : ℕ}

omit [IsTopologicalGroup G] [T2Space G] in
theorem finite_rationalClassSupport (ι : RationalGL F n →* G) (P : G →* AdelicGL F n)
    (hP : Continuous P) (he : ∀ x, P (ι x) = AdelicGL.rational F n x) (u : C_c(G, ℂ)) :
    (rationalClassSupport ι u).Finite := by
  obtain ⟨R,hR⟩ := generalLinearCompactClassFiniteness F n _ (u.hasCompactSupport.image hP)
  apply (R.finite_toSet.image ConjClasses.mk).subset
  rintro D ⟨x,rfl,g,hg⟩
  have hm : (P g)⁻¹ * AdelicGL.rational F n x * P g ∈ P '' tsupport u := by
    exact ⟨_,subset_tsupport u hg, by rw [map_mul, map_mul, map_inv, he]⟩
  obtain ⟨r,hr,y,hy⟩ := hR x ⟨P g,hm⟩
  exact ⟨r,hr,(ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨y⁻¹, by rw [inv_inv,hy]⟩)).symm⟩
end Finiteness

variable [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {ν : Measure (LeftQuotient Γ)} (hν : IsCompatible Γ μ Measure.count ν)
include hi hΓ hν

theorem integrableOn_rationalClassKernel (u : C_c(G, ℂ)) (D : ConjClasses A)
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) :
    IntegrableOn (rationalClassKernel Γ σ u D) C ν := by
  obtain ⟨δ,rfl⟩ := ConjClasses.exists_rep D
  let Z := twistedCentralizer (MonoidHom.id G) (σ δ)
  let a : Γ := ⟨σ δ,hΓ ▸ (show σ δ ∈ σ.range from ⟨_,rfl⟩)⟩
  have hZ : ∀ g, g ∈ Z ↔ g⁻¹ * σ δ * g = σ δ := fun _ => Iff.rfl
  let f := LeftCosetSpace.lift Z (fun g => u (g⁻¹ * σ δ * g))
    (fun z g => congrArg u (twistedConj_left_mul (MonoidHom.id G) (σ δ) z g))
  have hf : ∀ g, f (leftQuotientMap Z g) = u (g⁻¹ * σ δ * g) := fun _ => rfl
  rw [rationalClassKernel_eq_series hi hΓ Z δ hZ u hf]
  obtain ⟨νL,hνL⟩ := exists_isCompatible_count_inf μ Γ Z
  exact (integral_rationalOrbitSeries Γ Z (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance)
    hν hνL a hZ u hf hC).1

/-- The compact cutoff can be integrated class by class with a fixed finite support. -/
theorem integral_eq_sum_rationalClassKernel (u : C_c(G, ℂ))
    (h : (rationalClassSupport σ u).Finite) {C : Set (LeftQuotient Γ)} (hC : IsCompact C) :
    (∫ p in C, twistedKernelDiagonal Γ (MonoidHom.id _) (fun _ h => h) u p ∂ν) =
      ∑ D ∈ h.toFinset, ∫ p in C, rationalClassKernel Γ σ u D p ∂ν := by
  rw [← integral_finsetSum _ (fun D _ => integrableOn_rationalClassKernel hi hΓ hν u D hC)]
  apply integral_congr_ae
  filter_upwards with p
  rw [← (hasSum_rationalClassKernel hi hΓ u p).tsum_eq]
  exact tsum_eq_sum fun D hD => rationalClassKernel_eq_zero Γ σ u (fun h' => hD (h.mem_toFinset.mpr h')) p

end Langlands.KazhdanPatterson.RankTwoMoments
