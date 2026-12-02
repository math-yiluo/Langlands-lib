import Langlands.Shimura.Unitary.KottwitzGoodPrimesStatement
import Langlands.Algebra.ReducedNormEvaluation

/-! # Good primes of a compact open level from integral standard charts

Fix a `ℚ`-basis `b` of the algebra `A`. Suppose that at all but finitely many finite places
`v` of `ℚ` the CM field is unramified and some standard unramified chart carries the
`ℤ_v`-span of `b` exactly onto the integral matrices `Π_{w ∣ v} M_n(O_w)`. Then
`KottwitzGoodPrimesCofiniteStatement σ` holds (`kottwitzGoodPrimesCofinite_of_integralCharts`).
See `KottwitzGoodPrimesAdelic.md`.
-/

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Filter Topology
open scoped NumberField TensorProduct RestrictedProduct

set_option autoImplicit false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global Langlands.Shimura.AlgebraInvolution

section Coordinates

variable {A : Type w} [Ring A] [Algebra ℚ A] {ι : Type*} (b : Module.Basis ι ℚ A)

/-- Coordinates in the scalar extension of a basis commute with a change of coefficients. -/
theorem repr_changeCoefficients {S T : Type*} [CommRing S] [Algebra ℚ S] [CommRing T]
    [Algebra ℚ T] (f : S →ₐ[ℚ] T) (x : S ⊗[ℚ] A) (i : ι) :
    (b.baseChange T).repr (changeCoefficients (A := A) f x) i =
      f ((b.baseChange S).repr x i) :=
  Langlands.ReducedNorm.coordinates_naturality b f x i

/-- The coordinates of a scalar are the scalar times the rational coordinates of `1`. -/
theorem repr_algebraMap (S : Type*) [CommRing S] [Algebra ℚ S] (s : S) (i : ι) :
    (b.baseChange S).repr (algebraMap S (S ⊗[ℚ] A) s) i = s * algebraMap ℚ S (b.repr 1 i) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_comm]

theorem repr_one (S : Type*) [CommRing S] [Algebra ℚ S] (i : ι) :
    (b.baseChange S).repr (1 : S ⊗[ℚ] A) i = algebraMap ℚ S (b.repr 1 i) := by
  have h := repr_algebraMap b S 1 i
  rwa [_root_.map_one, one_mul] at h

end Coordinates

section Adeles

/-- The finite adeles whose components outside `T` are integral form an open set. -/
theorem isOpen_setOf_integral_outside (T : Set (FinitePlace ℚ)) :
    IsOpen {a : FiniteAdeles ℚ | ∀ v, v ∉ T → a v ∈ v.adicCompletionIntegers ℚ} :=
  RestrictedProduct.isOpen_forall_imp_mem
    (R := fun v : FinitePlace ℚ => v.adicCompletion ℚ)
    (A := fun v : FinitePlace ℚ => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ)))
    (fun _ => Valued.isOpen_valuationSubring _) (p := fun v => v ∉ T)

/-- A compact set of finite adeles is integral outside a finite set of places. -/
theorem exists_finset_integral_of_isCompact {C : Set (FiniteAdeles ℚ)} (hC : IsCompact C) :
    ∃ T : Finset (FinitePlace ℚ), ∀ a ∈ C, ∀ v, v ∉ T → a v ∈ v.adicCompletionIntegers ℚ := by
  classical
  let U : Finset (FinitePlace ℚ) → Set (FiniteAdeles ℚ) := fun T =>
    {a | ∀ v, v ∉ T → a v ∈ v.adicCompletionIntegers ℚ}
  have hU (T : Finset (FinitePlace ℚ)) : IsOpen (U T) :=
    isOpen_setOf_integral_outside (T : Set (FinitePlace ℚ))
  have hcover : C ⊆ ⋃ T, U T := by
    intro a _
    have hfin : {v : FinitePlace ℚ | ¬ a v ∈ v.adicCompletionIntegers ℚ}.Finite :=
      Filter.eventually_cofinite.mp (FiniteAdeleRing.cofinite_mem_adicCompletionIntegers a)
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset, fun v hv => ?_⟩
    by_contra h
    exact hv (hfin.mem_toFinset.mpr h)
  have hdir : Directed (· ⊆ ·) U := fun T₁ T₂ =>
    ⟨T₁ ∪ T₂, fun a ha v hv => ha v fun h => hv (Finset.mem_union_left _ h),
      fun a ha v hv => ha v fun h => hv (Finset.mem_union_right _ h)⟩
  obtain ⟨T, hT⟩ := hC.elim_directed_cover U hU hcover hdir
  exact ⟨T, fun a ha => hT ha⟩

/-- A neighbourhood of `0` in the finite adeles contains, at all but finitely many places `v`,
every adele supported at `v` with integral component there. -/
theorem exists_finset_single_mem_of_mem_nhds_zero {N : Set (FiniteAdeles ℚ)}
    (hN : N ∈ 𝓝 (0 : FiniteAdeles ℚ)) :
    ∃ T : Finset (FinitePlace ℚ), ∀ v, v ∉ T → ∀ a : FiniteAdeles ℚ,
      (∀ u, u ≠ v → a u = 0) → a v ∈ v.adicCompletionIntegers ℚ → a ∈ N := by
  classical
  have hopen : ∀ v : FinitePlace ℚ,
      IsOpen ((v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) :=
    fun v => Valued.isOpen_valuationSubring _
  have h0 := RestrictedProduct.nhds_zero_eq_map_structureMap
    (R := fun v : FinitePlace ℚ => v.adicCompletion ℚ)
    (B := fun v : FinitePlace ℚ => v.adicCompletionIntegers ℚ) hopen
  let f : (Π v : FinitePlace ℚ, (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) →
      FiniteAdeles ℚ := RestrictedProduct.structureMap (fun v : FinitePlace ℚ => v.adicCompletion ℚ)
        (fun v : FinitePlace ℚ => (v.adicCompletionIntegers ℚ : Set (v.adicCompletion ℚ))) Filter.cofinite
  have hN' : N ∈ Filter.map f (𝓝 0) := h0 ▸ hN
  change f ⁻¹' N ∈ 𝓝 0 at hN'
  rw [nhds_pi, Filter.mem_pi] at hN'
  obtain ⟨I, hI, t, ht, hsub⟩ := hN'
  refine ⟨hI.toFinset, fun v hv a ha hav => ?_⟩
  let x : Π u : FinitePlace ℚ, (u.adicCompletionIntegers ℚ : Set (u.adicCompletion ℚ)) :=
    fun u => ⟨a u, by
      by_cases hu : u = v
      · subst hu; exact hav
      · rw [ha u hu]; exact zero_mem _⟩
  have hx : x ∈ Set.pi I t := by
    intro u hu
    have huv : u ≠ v := fun h => hv (hI.mem_toFinset.mpr (h ▸ hu))
    have hx0 : x u = 0 := Subtype.ext (ha u huv)
    rw [hx0]
    exact mem_of_mem_nhds (ht u)
  have := hsub hx
  exact this

/-- The translated form: a neighbourhood of `a₀` contains, at all but finitely many places `v`,
every adele agreeing with `a₀` outside `v` and differing from it by an integer at `v`. -/
theorem exists_finset_single_mem_of_mem_nhds {a₀ : FiniteAdeles ℚ} {N : Set (FiniteAdeles ℚ)}
    (hN : N ∈ 𝓝 a₀) :
    ∃ T : Finset (FinitePlace ℚ), ∀ v, v ∉ T → ∀ a : FiniteAdeles ℚ,
      (∀ u, u ≠ v → a u = a₀ u) → a v - a₀ v ∈ v.adicCompletionIntegers ℚ → a ∈ N := by
  have hN0 : (fun z : FiniteAdeles ℚ => z + a₀) ⁻¹' N ∈ 𝓝 (0 : FiniteAdeles ℚ) := by
    apply (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
    simpa using hN
  obtain ⟨T, hT⟩ := exists_finset_single_mem_of_mem_nhds_zero hN0
  refine ⟨T, fun v hv a ha hav => ?_⟩
  have := hT v hv (a - a₀) (fun u hu => by
    change a u - a₀ u = 0
    rw [ha u hu, sub_self]) hav
  simpa using this

end Adeles

section Points

variable {A : Type w} [Ring A] [Algebra ℚ A] (ρ : AlgebraInvolution ℚ A)

/-- A neighbourhood of a unit contains every unit whose value and inverse lie in suitable
neighbourhoods. -/
theorem units_exists_of_mem_nhds {M : Type*} [Monoid M] [TopologicalSpace M] {x : Mˣ}
    {W : Set Mˣ} (hW : W ∈ 𝓝 x) :
    ∃ X₁ ∈ 𝓝 (x : M), ∃ X₂ ∈ 𝓝 ((x⁻¹ : Mˣ) : M),
      ∀ y : Mˣ, (y : M) ∈ X₁ → ((y⁻¹ : Mˣ) : M) ∈ X₂ → y ∈ W := by
  rw [Units.isInducing_embedProduct.nhds_eq_comap, Filter.mem_comap] at hW
  obtain ⟨t, ht, hsub⟩ := hW
  obtain ⟨X₁, hX₁, Y, hY, hprod⟩ := mem_nhds_prod_iff.mp ht
  refine ⟨X₁, hX₁, MulOpposite.op ⁻¹' Y,
    MulOpposite.continuous_op.continuousAt.preimage_mem_nhds hY, fun y hy₁ hy₂ => hsub ?_⟩
  exact hprod ⟨hy₁, hy₂⟩

variable {ι : Type*} [Fintype ι] (b : Module.Basis ι ℚ A)

/-- A neighbourhood of `1` in the point group contains every point whose coordinates, the
coordinates of its inverse, its multiplier and the inverse of its multiplier lie in suitable
neighbourhoods of the corresponding coordinates of `1`. -/
theorem points_exists_of_mem_nhds_one (S : Type*) [CommRing S] [Algebra ℚ S] [TopologicalSpace S]
    [IsTopologicalRing S] {J : Set (ρ.Points S)} (hJ : J ∈ 𝓝 (1 : ρ.Points S)) :
    ∃ (t₁ t₂ : ι → Set S) (t₃ t₄ : Set S),
      (∀ i, t₁ i ∈ 𝓝 (algebraMap ℚ S (b.repr 1 i))) ∧
      (∀ i, t₂ i ∈ 𝓝 (algebraMap ℚ S (b.repr 1 i))) ∧ t₃ ∈ 𝓝 (1 : S) ∧ t₄ ∈ 𝓝 (1 : S) ∧
      ∀ g : ρ.Points S,
        (∀ i, (b.baseChange S).repr (g.1.1 : S ⊗[ℚ] A) i ∈ t₁ i) →
        (∀ i, (b.baseChange S).repr ((g.1.1⁻¹ : (S ⊗[ℚ] A)ˣ) : S ⊗[ℚ] A) i ∈ t₂ i) →
        ((g.1.2 : Sˣ) : S) ∈ t₃ → ((g.1.2⁻¹ : Sˣ) : S) ∈ t₄ → g ∈ J := by
  let : TopologicalSpace (S ⊗[ℚ] A) := moduleTopology S (S ⊗[ℚ] A)
  have : ContinuousAdd (S ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd S _
  have hJ' : J ∈ @nhds (ρ.Points S)
      (TopologicalSpace.induced (Subtype.val : ρ.Points S → (S ⊗[ℚ] A)ˣ × Sˣ) inferInstance)
      1 := hJ
  rw [mem_nhds_induced] at hJ'
  obtain ⟨W, hW, hWJ⟩ := hJ'
  obtain ⟨W₁, hW₁, W₂, hW₂, hW⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨X₁, hX₁, X₂, hX₂, hX⟩ := units_exists_of_mem_nhds hW₁
  obtain ⟨t₃, ht₃, t₄, ht₄, ht⟩ := units_exists_of_mem_nhds hW₂
  -- coordinates
  let e := (b.baseChange S).equivFun
  have he : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hcoord (X : Set (S ⊗[ℚ] A)) (hX : X ∈ 𝓝 (1 : S ⊗[ℚ] A)) :
      ∃ t : ι → Set S, (∀ i, t i ∈ 𝓝 (algebraMap ℚ S (b.repr 1 i))) ∧
        ∀ y : S ⊗[ℚ] A, (∀ i, (b.baseChange S).repr y i ∈ t i) → y ∈ X := by
    have h1 : e.symm ⁻¹' X ∈ 𝓝 (e 1) := by
      apply he.continuousAt.preimage_mem_nhds
      rwa [LinearEquiv.symm_apply_apply]
    rw [nhds_pi, Filter.mem_pi] at h1
    obtain ⟨I, _, t, ht, hsub⟩ := h1
    refine ⟨t, fun i => ?_, fun y hy => ?_⟩
    · have := ht i
      rwa [Module.Basis.equivFun_apply, repr_one] at this
    · have : e y ∈ Set.pi I t := fun i _ => by
        rw [Module.Basis.equivFun_apply]
        exact hy i
      have := hsub this
      simpa using this
  obtain ⟨t₁, ht₁, h₁⟩ := hcoord X₁ (by simpa using hX₁)
  obtain ⟨t₂, ht₂, h₂⟩ := hcoord X₂ (by simpa using hX₂)
  refine ⟨t₁, t₂, t₃, t₄, ht₁, ht₂, by simpa using ht₃, by simpa using ht₄,
    fun g hg₁ hg₂ hg₃ hg₄ => hWJ ?_⟩
  exact hW ⟨hX _ (h₁ _ hg₁) (h₂ _ hg₂), ht _ hg₃ hg₄⟩

end Points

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

variable {b ρ}

/-- The factor on the side of a rational prime has trivial image at every other place. -/
private theorem finiteLocalMap_split_symm_one (ℓ : ℕ) {hℓ : ℓ ≠ 0} (q : FinitePlace ℚ)
    (hq : (ℓ : 𝓞 ℚ) ∉ q.asIdeal) (x : ρ.DividingPoints ℓ) :
    ρ.finiteLocalMap q ((ρ.finiteAdelicPointsSplit ℓ hℓ).symm (x, 1)) = 1 := by
  let f : PrimeToFiniteAdeles ℓ →ₐ[ℚ] FiniteCompletion ℚ q :=
    { toRingHom := RestrictedProduct.evalRingHom (fun v : PrimeToFinitePlace ℓ => FiniteCompletion ℚ v.1)
        ⟨q, hq⟩, commutes' := fun _ => rfl }
  let g := (ρ.finiteAdelicPointsSplit ℓ hℓ).symm (x, 1)
  have hf : f.comp (primeToFiniteRestriction ℓ).toAlgHom = finiteEvaluation q :=
    AlgHom.ext fun _ => rfl
  change ρ.pointsMap (finiteEvaluation q) g = 1
  rw [← hf, ← pointsMap_apply_apply, ← finiteAdelicPointsSplit_apply_snd ρ ℓ hℓ g]
  simpa only [g, ContinuousMulEquiv.apply_symm_apply] using (ρ.pointsMap f).map_one

end LocalEvaluation

section GoodPrimes

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [NumberField.IsTotallyReal E]
variable [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {ι : Type*} (b : Module.Basis ι ℚ A)
variable {n : ℕ} {σ : SecondKindInvolution E K A} {p : FinitePlace ℚ}

/-- A chart is integral in a rational basis when its integral matrices correspond precisely
to elements with integral base-changed coordinates. -/
def UnramifiedChart.isIntegralIn (c : UnramifiedChart σ p n) : Prop :=
  ∀ x : p.adicCompletion ℚ ⊗[ℚ] A, chartEquiv c.charts x ∈ integralMatrices K p n ↔
    ∀ i, (b.baseChange (p.adicCompletion ℚ)).repr x i ∈ p.adicCompletionIntegers ℚ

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

/-- A cofinite family of integral standard charts gives good primes for every compact open
level. Compactness gives containment in the chart levels and openness includes the copy of
each chart level supported at the corresponding place. -/
theorem kottwitzGoodPrimesCofinite_of_integralCharts (D : CentralSimpleUnitaryData E K A n)
    (hcharts : ∀ᶠ p : FinitePlace ℚ in cofinite, IsUnramifiedAt p K ∧
      ∃ c : UnramifiedChart D.toSecondKindInvolution p n, c.isIntegralIn b) :
    KottwitzGoodPrimesCofiniteStatement D := by
  classical
  intro J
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
  refine ⟨bad.image (fun p => (e p).1), fun ℓ hℓ hnot => ?_⟩
  let p := e.symm ⟨ℓ, hℓ⟩
  have hpb : p ∉ bad := by
    intro hp
    apply hnot
    exact Finset.mem_image.mpr ⟨p, hp, congrArg Subtype.val (e.apply_symm_apply ⟨ℓ, hℓ⟩)⟩
  obtain ⟨⟨hunram, c, hc⟩, hupper, hlower, hiInv⟩ :=
    not_not.mp (fun hb => hpb ((Set.Finite.mem_toFinset _).mpr hb))
  have hmem : (ℓ : 𝓞 ℚ) ∈ p.asIdeal := by
    simp only [p, e, Rat.HeightOneSpectrum.primesEquiv]
    rw [← map_natCast (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)).symm]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span rfl)
  let v : {v : FinitePlace ℚ // (ℓ : 𝓞 ℚ) ∈ v.asIdeal} := ⟨p, hmem⟩
  let split := ρ.finiteAdelicPointsSplit ℓ hℓ.ne_zero
  let Dp := ρ.dividingLocalMap ℓ v
  let L := c.level.comap Dp.toMonoidHom
  let J' := J.subgroup.map split.toMulEquiv.toMonoidHom
  let Jaway := J'.map (MonoidHom.snd _ _)
  refine ⟨v, ⟨hunram, ⟨c⟩⟩, c.level, Jaway, ⟨hunram, c, rfl⟩, ?_⟩
  change J' = L.prod Jaway
  have hcompat (g : ρ.FiniteAdelicPoints) : Dp (split g).1 = ρ.finiteLocalMap p g :=
    ρ.dividingLocalMap_finiteAdelicPointsSplit ℓ hℓ.ne_zero v g
  have hl (g : ρ.FiniteAdelicPoints) (hg : g ∈ J.subgroup) :
      ρ.finiteLocalMap p g ∈ c.level := by
    refine (mem_level_iff_coordinates b D.toSecondKindInvolution p hc _).mpr ⟨hupper g hg, ?_⟩
    rw [← map_inv]
    exact hupper g⁻¹ (J.subgroup.inv_mem hg)
  have hsingle (x : ρ.DividingPoints ℓ) (hx : x ∈ L) : (x, 1) ∈ J' := by
    let g := split.symm (x, 1)
    have he : split g = (x, 1) := split.apply_symm_apply _
    have hg : ρ.finiteLocalMap p g ∈ c.level := by
      rw [← hcompat, he]
      exact hx
    have hgi : ρ.finiteLocalMap p g⁻¹ ∈ c.level := by
      rw [map_inv]
      exact c.level.inv_mem hg
    have hcoords (z : ρ.FiniteAdelicPoints) (hz : ρ.finiteLocalMap p z ∈ c.level) :=
      (mem_level_iff_coordinates b D.toSecondKindInvolution p hc _).mp hz |>.1
    have hm (z : ρ.FiniteAdelicPoints) (hz : ρ.finiteLocalMap p z ∈ c.level) :=
      multiplier_integral_of_mem_level b D.toSecondKindInvolution p hc hi hiInv hz
    have hgJ := hlower g (fun q hq => finiteLocalMap_split_symm_one ℓ q
      (fun h => hq ((existsUnique_finitePlace_natCast_mem ℓ hℓ).unique h hmem)) x)
      (hcoords g hg) (hcoords g⁻¹ hgi) (hm g hg) (hm g⁻¹ hgi)
    exact ⟨g, hgJ, he⟩
  apply le_antisymm
  · rintro y ⟨g, hg, rfl⟩
    exact ⟨by change Dp (split g).1 ∈ c.level; rw [hcompat]; exact hl g hg,
      ⟨split g, ⟨g, hg, rfl⟩, rfl⟩⟩
  · rintro ⟨x, y⟩ ⟨hx, z, hz, rfl⟩
    have hzL : z.1 ∈ L := by
      obtain ⟨g, hg, rfl⟩ := hz
      change Dp (split g).1 ∈ c.level
      rw [hcompat]
      exact hl g hg
    have h := J'.mul_mem (hsingle (x * z.1⁻¹) (L.mul_mem hx (L.inv_mem hzL))) hz
    change (x * z.1⁻¹ * z.1, (1 : ρ.PrimeToPoints ℓ) * z.2) ∈ J' at h
    simpa [mul_assoc] using h

end GoodPrimes

end Langlands.Shimura.KottwitzUnramified
