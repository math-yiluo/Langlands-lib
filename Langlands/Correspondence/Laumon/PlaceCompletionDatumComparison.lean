import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.PlaceValuationLocalization
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport
import Langlands.LocalField.SuppliedPadicExtension

/-!
# Two completion data at one place give the same ramification filtration

Let `C` be an integral scheme, `W` a nonempty open with `Γ(C, W)` a Dedekind domain whose
fraction field is `K(C)`, and `Q` a prime of the integral closure `B` of `Γ(C, W)` in `K(C)^sep`
meeting `Γ(C, W)` in a nonzero ideal. For two completion data `D`, `D'` at `Q`
(`PlaceCompletionDatum`), this module constructs a valuation-preserving isomorphism
`e : κ((t)) ≃ κ'((t'))` and an isomorphism `τ` of separable closures over `e` with
`τ ∘ D.ι = D'.ι` (`PlaceCompletionDatum.exists_semilinear`). Conjugation by `τ` matches the
Galois isomorphisms of the two data, so the images in the decomposition group of the absolute
upper ramification groups, of the closures of their subgroup suprema `⨆ v, ⨆ (_ : p v), G^v`
over any predicate `p`, and of wild inertia are the same for `D` and `D'`. In particular `torsionCompletionSwan` does not depend on the datum at a fixed place
(`torsionCompletionSwan_eq_of_datum`), which is stated as the proposition
`TorsionCompletionSwanDatumIndependenceStatement` and proved by
`torsionCompletionSwanDatumIndependence`. This is the uniqueness of the completion of a valued field
and the intrinsic nature of the upper numbering (Serre, *Local Fields*, II §3 and IV §3).

The proof has four steps.

* Both valuations `v ∘ D.ι` and `v ∘ D'.ι` of `K(C)^sep` are at most `1` on `B` with centre `Q`;
  by `exists_mul_eq_of_valuation_le_one` their valuation rings are the localization of `B` at `Q`,
  so they are equivalent (`PlaceCompletionDatum.sepValuation_isEquiv`).
* Two dense embeddings of a field into complete valued fields that induce the same valuation
  relation induce the same uniform structure, so the completions are isomorphic
  (`exists_ringEquiv_of_denseRange`); a continuous isomorphism of local fields preserves the
  valuation (`vle_iff_of_continuous`).
* The isomorphism extends to separable closures (`exists_ringEquiv_sepClosure_extending`), and the
  extension is corrected by an element of the Galois group so that it carries `D.ι` to `D'.ι`
  (`exists_galois_intertwining`, using that `K(C)^sep` is normal over the decomposition field and
  that `D'.φ` is surjective).
* The transport of ramification groups along such isomorphisms is
  `map_localAbsoluteUpperRamificationGroup_of_semilinear` and its companions.
-/

noncomputable section

open Filter Topology ValuativeRel
open scoped Uniformity

namespace Langlands.Henniart.Laumon

section SepClosure

/-- An isomorphism of fields extends to an isomorphism of separable closures. -/
theorem exists_ringEquiv_sepClosure_extending {K K' Ω Ω' : Type*} [Field K] [Field K']
    [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω'] [IsSepClosure K Ω] [IsSepClosure K' Ω']
    (e : K ≃+* K') :
    ∃ τ : Ω ≃+* Ω', ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (e x) := by
  let : Algebra K Ω' := ((algebraMap K' Ω').comp e.toRingHom).toAlgebra
  have hsep : Algebra.IsSeparable K Ω' :=
    Algebra.IsSeparable.of_equiv_equiv e.symm (RingEquiv.refl Ω') (by
      ext y
      change algebraMap K' Ω' (e (e.symm y)) = algebraMap K' Ω' y
      rw [e.apply_symm_apply])
  have : IsSepClosure K Ω' := ⟨‹IsSepClosure K' Ω'›.sep_closed, hsep⟩
  exact ⟨(IsSepClosure.equiv K Ω Ω').toRingEquiv, fun x ↦ (IsSepClosure.equiv K Ω Ω').commutes x⟩

/-- Two embeddings of a normal extension `E / F` into `Ω'` over the same map `F → K'` differ by
an element of `Gal(Ω' / K')`, when `Gal(Ω' / K')` maps onto `Gal(E / F)` compatibly with one of
them. -/
theorem exists_galois_intertwining {F E K' Ω' : Type*} [Field F] [Field E] [Algebra F E]
    [Normal F E] [Field K'] [Field Ω'] [Algebra K' Ω'] (j : F →+* K') (g f : E →+* Ω')
    (hg : ∀ a, g (algebraMap F E a) = algebraMap K' Ω' (j a))
    (hf : ∀ a, f (algebraMap F E a) = algebraMap K' Ω' (j a))
    (φ : Gal(Ω'/K') ≃* Gal(E/F)) (hφ : ∀ σ x, g (φ σ x) = σ (g x)) :
    ∃ σ : Gal(Ω'/K'), ∀ x, σ (g x) = f x := by
  let : Algebra F Ω' := ((algebraMap K' Ω').comp j).toAlgebra
  let : Algebra E Ω' := g.toAlgebra
  have : IsScalarTower F E Ω' := IsScalarTower.of_algebraMap_eq fun a ↦ (hg a).symm
  let f' : E →ₐ[F] Ω' := { f with commutes' := fun a ↦ hf a }
  refine ⟨φ.symm (f'.restrictNormal' E), fun x ↦ ?_⟩
  rw [← hφ, MulEquiv.apply_symm_apply]
  exact f'.restrictNormal_commutes E x

end SepClosure

section Completion

variable {F K K' : Type*} [Field F] [Field K] [Field K']
  [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
  [ValuativeRel K'] [UniformSpace K'] [IsUniformAddGroup K'] [IsValuativeTopology K']

omit [ValuativeRel K] [UniformSpace K] [IsUniformAddGroup K] [IsValuativeTopology K]
  [IsUniformAddGroup K'] in
/-- A dense subfield of a nontrivially valued field has nonzero elements of arbitrarily small
valuation. -/
theorem exists_ne_zero_valuation_lt_of_denseRange [IsNontrivial K'] (i' : F →+* K')
    (hi' : DenseRange i') {γ : ValueGroupWithZero K'} (hγ : γ ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ valuation K' (i' c) < γ := by
  obtain ⟨r, rfl⟩ := valuation_surjective γ
  obtain ⟨π, hπ0, hπ1⟩ := Valuation.IsNontrivial.exists_lt_one (v := valuation K')
  set y := r * π with hy
  have hvy : valuation K' y < valuation K' r := by
    rw [hy, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.mpr hγ) hπ1
  have hvy0 : valuation K' y ≠ 0 := by
    rw [hy, map_mul]
    exact mul_ne_zero hγ ((Valuation.ne_zero_iff _).mpr hπ0)
  have hN : {z : K' | valuation K' (z - y) < valuation K' y} ∈ 𝓝 y := by
    have hball := (IsValuativeTopology.hasBasis_nhds_zero' K').mem_of_mem hvy0
    have ht : Tendsto (fun z : K' ↦ z - y) (𝓝 y) (𝓝 0) := by
      simpa using (continuous_sub_right y).tendsto y
    exact ht hball
  obtain ⟨z, hzN, ⟨c, rfl⟩⟩ := mem_closure_iff_nhds.mp (hi' y) _ hN
  have hvc : valuation K' (i' c) = valuation K' y := Valuation.map_eq_of_sub_lt _ hzN
  refine ⟨c, ?_, hvc ▸ hvy⟩
  rintro rfl
  rw [map_zero, map_zero] at hvc
  exact hvy0 hvc.symm

omit [IsUniformAddGroup K] [IsUniformAddGroup K'] in
/-- The neighbourhoods of `0` pulled back along two embeddings with equivalent valuations agree;
this is one inclusion. -/
theorem comap_nhds_zero_le [IsNontrivial K'] (i : F →+* K) (i' : F →+* K')
    (hi' : DenseRange i') (h : ∀ a b, i a ≤ᵥ i b ↔ i' a ≤ᵥ i' b) :
    comap i (𝓝 0) ≤ comap i' (𝓝 0) := by
  intro S hS
  obtain ⟨T, hT, hTS⟩ := mem_comap.mp hS
  obtain ⟨γ, hγ, hγT⟩ := (IsValuativeTopology.hasBasis_nhds_zero' K').mem_iff.mp hT
  obtain ⟨c, hc, hcγ⟩ := exists_ne_zero_valuation_lt_of_denseRange i' hi' hγ
  have hic : valuation K (i c) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]
    exact hc
  refine mem_comap.mpr ⟨_, (IsValuativeTopology.hasBasis_nhds_zero' K).mem_of_mem hic,
    fun a ha ↦ hTS (hγT ?_)⟩
  have ha' : valuation K (i a) < valuation K (i c) := ha
  have hlt : valuation K' (i' a) < valuation K' (i' c) := by
    rw [← not_le, ← Valuation.Compatible.vle_iff_le] at ha' ⊢
    exact fun h' ↦ ha' ((h c a).mpr h')
  exact hlt.trans hcγ

omit [ValuativeRel K] [IsValuativeTopology K] in
theorem uniformity_comap_ringHom (i : F →+* K) :
    𝓤[UniformSpace.comap i ‹_›] = comap (fun p : F × F ↦ p.2 - p.1) (comap i (𝓝 0)) := by
  rw [uniformity_comap, uniformity_eq_comap_nhds_zero K, comap_comap, comap_comap]
  congr 1
  funext p
  simp [map_sub]

/-- Two dense embeddings with equivalent valuations induce the same uniform structure. -/
theorem uniformSpace_comap_eq [IsNontrivial K] [IsNontrivial K'] (i : F →+* K) (i' : F →+* K')
    (hi : DenseRange i) (hi' : DenseRange i') (h : ∀ a b, i a ≤ᵥ i b ↔ i' a ≤ᵥ i' b) :
    UniformSpace.comap i ‹UniformSpace K› = UniformSpace.comap i' ‹UniformSpace K'› := by
  have hnhds : comap i (𝓝 0) = comap i' (𝓝 0) :=
    le_antisymm (comap_nhds_zero_le i i' hi' h)
      (comap_nhds_zero_le i' i hi fun a b ↦ (h a b).symm)
  apply UniformSpace.ext
  rw [uniformity_comap_ringHom, uniformity_comap_ringHom, hnhds]

variable [CompleteSpace K] [CompleteSpace K']
  [IsTopologicalRing K] [IsTopologicalRing K']

/-- **Uniqueness of completions.** Two dense embeddings of a field into complete valued fields
whose valuations induce the same relation on it differ by a ring isomorphism, continuous in both
directions. -/
theorem exists_ringEquiv_of_denseRange [IsNontrivial K] [IsNontrivial K'] (i : F →+* K)
    (i' : F →+* K') (hi : DenseRange i) (hi' : DenseRange i')
    (h : ∀ a b, i a ≤ᵥ i b ↔ i' a ≤ᵥ i' b) :
    ∃ e : K ≃+* K', Continuous e ∧ Continuous e.symm ∧ ∀ a, e (i a) = i' a := by
  let : UniformSpace F := UniformSpace.comap i ‹_›
  have hu : IsUniformInducing i := isUniformInducing_iff_uniformSpace.mpr rfl
  have hu' : IsUniformInducing i' :=
    isUniformInducing_iff_uniformSpace.mpr (uniformSpace_comap_eq i i' hi hi' h).symm
  let ψ := IsDenseInducing.extendRingHom hu hi hu'.uniformContinuous
  let ψ' := IsDenseInducing.extendRingHom hu' hi' hu.uniformContinuous
  have hψ (a : F) : ψ (i a) = i' a :=
    (hu.isDenseInducing hi).extend_eq hu'.uniformContinuous.continuous a
  have hψ' (a : F) : ψ' (i' a) = i a :=
    (hu'.isDenseInducing hi').extend_eq hu.uniformContinuous.continuous a
  have cψ : Continuous ψ :=
    (uniformContinuous_uniformly_extend hu hi hu'.uniformContinuous).continuous
  have cψ' : Continuous ψ' :=
    (uniformContinuous_uniformly_extend hu' hi' hu.uniformContinuous).continuous
  have h₁ : ψ'.comp ψ = RingHom.id K := RingHom.ext <| congrFun <|
    hi.equalizer (cψ'.comp cψ) continuous_id (funext fun a ↦ by simp [hψ, hψ'])
  have h₂ : ψ.comp ψ' = RingHom.id K' := RingHom.ext <| congrFun <|
    hi'.equalizer (cψ.comp cψ') continuous_id (funext fun a ↦ by simp [hψ, hψ'])
  exact ⟨RingEquiv.ofRingHom ψ ψ' h₂ h₁, cψ, cψ', hψ⟩

end Completion

section LocalField

variable {K K' : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']

/-- A continuous ring isomorphism of nonarchimedean local fields preserves the valuation
relation. -/
theorem vle_iff_of_continuous (e : K ≃+* K') (he : Continuous e) (a b : K) :
    e a ≤ᵥ e b ↔ a ≤ᵥ b := by
  rw [Valuation.Compatible.vle_iff_le (v := valuation K'),
    Valuation.Compatible.vle_iff_le (v := valuation K)]
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [map_zero, le_zero_iff, map_eq_zero]
  have hvb : 0 < valuation K b := zero_lt_iff.mpr ((map_ne_zero _).mpr hb)
  have hveb : 0 < valuation K' (e b) :=
    zero_lt_iff.mpr ((map_ne_zero _).mpr ((map_ne_zero e).mpr hb))
  have := Langlands.LocalField.mem_integers_map_iff_of_continuous e.toRingHom he (a / b)
  simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_div₀] at this
  rwa [div_le_one₀ hvb, div_le_one₀ hveb] at this

end LocalField

section Center

variable {R K Ω : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field Ω] [Algebra K Ω] [Algebra R Ω] [IsScalarTower R K Ω]
  [Algebra.IsSeparable K Ω] {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
  [LinearOrderedCommGroupWithZero Γ']

include K

/-- A valuation of `Ω` centred at a prime `Q` of the integral closure `B` of `R` (at most `1` on
`B`, less than `1` exactly on `Q`), where `Q` meets `R` in a nonzero ideal, has at most `1` on every
element where another such valuation has at most `1`. -/
theorem valuation_le_one_of_integral_center (v : Valuation Ω Γ) (v' : Valuation Ω Γ')
    (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hv : ∀ b : integralClosure R Ω, v b ≤ 1 ∧ (b ∈ Q ↔ v b < 1))
    (hv' : ∀ b : integralClosure R Ω, v' b ≤ 1 ∧ (b ∈ Q ↔ v' b < 1))
    {r : R} (hr : r ≠ 0) (hrQ : algebraMap R (integralClosure R Ω) r ∈ Q)
    {x : Ω} (hx : v x ≤ 1) : v' x ≤ 1 := by
  have hrv : v (algebraMap R Ω r) < 1 := by
    have h := (hv (algebraMap R (integralClosure R Ω) r)).2.mp hrQ
    rwa [Subalgebra.coe_algebraMap] at h
  obtain ⟨a, b, hb, heq⟩ := exists_mul_eq_of_valuation_le_one (K := K) v Q hv hr hrv hx
  have hb1 : v' b = 1 := le_antisymm (hv' b).1 (not_lt.mp fun h ↦ hb ((hv' b).2.mpr h))
  have h := congrArg v' heq
  rw [map_mul, hb1, mul_one] at h
  rw [h]
  exact (hv' a).1

/-- Two valuations of `Ω` with the same centre `Q` on the integral closure of `R`, where `Q`
meets `R` in a nonzero ideal, are equivalent. -/
theorem valuation_isEquiv_of_integral_center (v : Valuation Ω Γ) (v' : Valuation Ω Γ')
    (Q : Ideal (integralClosure R Ω)) [Q.IsPrime]
    (hv : ∀ b : integralClosure R Ω, v b ≤ 1 ∧ (b ∈ Q ↔ v b < 1))
    (hv' : ∀ b : integralClosure R Ω, v' b ≤ 1 ∧ (b ∈ Q ↔ v' b < 1))
    {r : R} (hr : r ≠ 0) (hrQ : algebraMap R (integralClosure R Ω) r ∈ Q) : v.IsEquiv v' :=
  Valuation.isEquiv_iff_val_le_one.mpr fun {_} ↦
    ⟨valuation_le_one_of_integral_center (K := K) v v' Q hv hv' hr hrQ,
      valuation_le_one_of_integral_center (K := K) v' v Q hv' hv hr hrQ⟩

end Center

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

section Datum

open Langlands.LocalGalois.SepClosed Langlands.Ramification.Local AlgebraicGeometry
  CategoryTheory
open scoped NNReal

universe u

variable {C : Scheme.{u}} [IsIntegral C] {W : C.Opens} [Nonempty W]
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}

namespace PlaceCompletionDatum

/-- The valuation of `K(C)^sep` induced by a completion datum. -/
abbrev sepValuation (D : PlaceCompletionDatum C W Q) :
    Valuation (SeparableClosure C.functionField) ℝ≥0 :=
  (closureValuation (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))).comap D.ι

variable [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime]

theorem sepValuation_isEquiv (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q) :
    D.sepValuation.IsEquiv D'.sepValuation :=
  valuation_isEquiv_of_integral_center (K := C.functionField) D.sepValuation D'.sepValuation Q
    D.integral D'.integral hr hrQ

omit [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime] in
theorem vle_iff_sepValuation (D : PlaceCompletionDatum C W Q) (a b : placeDecompositionField C W Q) :
    D.ι₀ a ≤ᵥ D.ι₀ b ↔ D.sepValuation a ≤ D.sepValuation b := by
  rw [Valuation.Compatible.vle_iff_le (v := valuation (LaurentSeries D.κ)),
    (closureValuation_extends (LaurentSeries D.κ)
      (SeparableClosure (LaurentSeries D.κ))).val_isEquiv_comap (D.ι₀ a) (D.ι₀ b)]
  simp only [Valuation.comap_apply, sepValuation, D.ι_eq]

section Transport

variable {D D' : PlaceCompletionDatum C W Q}
  (e : LaurentSeries D.κ ≃+* LaurentSeries D'.κ)
  (τ : SeparableClosure (LaurentSeries D.κ) ≃+* SeparableClosure (LaurentSeries D'.κ))
  (hτ : ∀ x, τ (algebraMap (LaurentSeries D.κ) _ x) = algebraMap (LaurentSeries D'.κ) _ (e x))

omit [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime] in
/-- Conjugation by an isomorphism `τ` of separable closures carrying `D.ι` to `D'.ι` is
compatible with the Galois isomorphisms of the two data. -/
theorem φ_semilinearAutCongr (hι : ∀ x, τ (D.ι x) = D'.ι x)
    (σ : Gal(SeparableClosure (LaurentSeries D.κ)/LaurentSeries D.κ)) :
    D'.φ (semilinearAutCongr e τ hτ σ) = D.φ σ := by
  refine AlgEquiv.ext fun a ↦ ?_
  apply D'.ι.injective
  rw [D'.ι_φ, semilinearAutCongr_apply, ← hι, RingEquiv.symm_apply_apply, ← D.ι_φ, hι]

omit [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime] in
theorem map_φ_eq_of_semilinear (hι : ∀ x, τ (D.ι x) = D'.ι x)
    (H : Subgroup Gal(SeparableClosure (LaurentSeries D.κ)/LaurentSeries D.κ))
    (H' : Subgroup Gal(SeparableClosure (LaurentSeries D'.κ)/LaurentSeries D'.κ))
    (hH : H.map (semilinearAutCongr e τ hτ).toMonoidHom = H') :
    H.map D.φ.toMulEquiv.toMonoidHom = H'.map D'.φ.toMulEquiv.toMonoidHom := by
  rw [← hH, Subgroup.map_map]
  congr 1
  exact MonoidHom.ext fun σ ↦ (φ_semilinearAutCongr e τ hτ hι σ).symm

end Transport

/-- The valuations of two completion data at the same place induce the same relation on the
decomposition field. -/
theorem ι₀_vle_iff (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q)
    (a b : placeDecompositionField C W Q) :
    D.ι₀ a ≤ᵥ D.ι₀ b ↔ D'.ι₀ a ≤ᵥ D'.ι₀ b := by
  rw [vle_iff_sepValuation, vle_iff_sepValuation]
  exact sepValuation_isEquiv D D' hr hrQ _ _

/-- **Comparison of two completion data at one place.** There are an isomorphism `e` of the two
Laurent-series fields preserving the valuation and an isomorphism `τ` of their separable closures
over `e` carrying `D.ι` to `D'.ι`. -/
theorem exists_semilinear (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q) :
    ∃ (e : LaurentSeries D.κ ≃+* LaurentSeries D'.κ) (_ : ∀ a b, e a ≤ᵥ e b ↔ a ≤ᵥ b)
      (τ : SeparableClosure (LaurentSeries D.κ) ≃+* SeparableClosure (LaurentSeries D'.κ))
      (_ : ∀ x, τ (algebraMap (LaurentSeries D.κ) _ x) = algebraMap (LaurentSeries D'.κ) _ (e x)),
      ∀ x, τ (D.ι x) = D'.ι x := by
  obtain ⟨e, he, -, heι⟩ := exists_ringEquiv_of_denseRange D.ι₀ D'.ι₀ D.denseRange
    D'.denseRange (ι₀_vle_iff D D' hr hrQ)
  obtain ⟨τ₁, hτ₁⟩ := exists_ringEquiv_sepClosure_extending
    (Ω := SeparableClosure (LaurentSeries D.κ)) (Ω' := SeparableClosure (LaurentSeries D'.κ)) e
  obtain ⟨σ, hσ⟩ := exists_galois_intertwining (F := placeDecompositionField C W Q)
    (E := SeparableClosure C.functionField) D'.ι₀ D'.ι (τ₁.toRingHom.comp D.ι)
    (fun a ↦ D'.ι_eq a)
    (fun a ↦ by
      change τ₁ (D.ι a) = _
      rw [D.ι_eq, hτ₁, heι])
    D'.φ.toMulEquiv D'.ι_φ
  refine ⟨e, vle_iff_of_continuous e he, τ₁.trans σ.symm.toRingEquiv, fun x ↦ ?_, fun x ↦ ?_⟩
  · change σ.symm (τ₁ (algebraMap _ _ x)) = _
    rw [hτ₁, AlgEquiv.commutes]
  · change σ.symm (τ₁ (D.ι x)) = _
    have h := hσ x
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
      Function.comp_apply] at h
    rw [← h, AlgEquiv.symm_apply_apply]

/-- Two completion data at one place give the same image of every absolute upper ramification
group in the decomposition group. -/
theorem map_localAbsoluteUpperRamificationGroup_eq (D D' : PlaceCompletionDatum C W Q)
    {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q)
    (v : ℝ) :
    (localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
        (SeparableClosure (LaurentSeries D.κ)) v).map D.φ.toMulEquiv.toMonoidHom =
      (localAbsoluteUpperRamificationGroup (LaurentSeries D'.κ)
        (SeparableClosure (LaurentSeries D'.κ)) v).map D'.φ.toMulEquiv.toMonoidHom := by
  obtain ⟨e, he, τ, hτ, hι⟩ := exists_semilinear D D' hr hrQ
  exact map_φ_eq_of_semilinear e τ hτ hι _ _
    (map_localAbsoluteUpperRamificationGroup_of_semilinear e he τ hτ _ (fun σ x ↦ by simp) v)

/-- The same for the closure of the subgroup supremum `⨆ v, ⨆ (_ : p v), G^v` of upper
ramification groups over a predicate `p`, such as wild inertia (`p := (0 < ·)`) and the groups
`G^{u+}` (`p := (u < ·)`). For a predicate with no witness both suprema are the trivial
subgroup. -/
theorem map_closure_iSup_localAbsoluteUpperRamificationGroup_eq
    (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q)
    (p : ℝ → Prop) :
    (⨆ (v : ℝ) (_ : p v), localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
        (SeparableClosure (LaurentSeries D.κ)) v).topologicalClosure.map
          D.φ.toMulEquiv.toMonoidHom =
      (⨆ (v : ℝ) (_ : p v), localAbsoluteUpperRamificationGroup (LaurentSeries D'.κ)
        (SeparableClosure (LaurentSeries D'.κ)) v).topologicalClosure.map
          D'.φ.toMulEquiv.toMonoidHom := by
  obtain ⟨e, he, τ, hτ, hι⟩ := exists_semilinear D D' hr hrQ
  exact map_φ_eq_of_semilinear e τ hτ hι _ _
    (map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear e he τ hτ _
      (fun σ x ↦ by simp) p)

/-- Two completion data at one place give the same image of wild inertia. -/
theorem map_localWildInertia_eq (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q) :
    (localWildInertia (LaurentSeries D.κ) (SeparableClosure (LaurentSeries D.κ))).map
        D.φ.toMulEquiv.toMonoidHom =
      (localWildInertia (LaurentSeries D'.κ) (SeparableClosure (LaurentSeries D'.κ))).map
        D'.φ.toMulEquiv.toMonoidHom := by
  obtain ⟨e, he, τ, hτ, hι⟩ := exists_semilinear D D' hr hrQ
  exact map_φ_eq_of_semilinear e τ hτ hι _ _
    (map_localWildInertia_of_semilinear e he τ hτ _ (fun σ x ↦ by simp))

end PlaceCompletionDatum

/-- The torsion Swan conductor at a place does not depend on the completion datum. -/
theorem torsionCompletionSwan_eq_of_datum (Λ : Type (u + 1)) [Field Λ] {U : C.Opens} [Nonempty U]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField] [Q.IsPrime]
    (D D' : PlaceCompletionDatum C W Q) {r : Γ(C, W)} (hr : r ≠ 0)
    (hrQ : algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q) :
    torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F D' := by
  have key (v : ℝ)
      (P : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q) → Prop) :
      (∀ g ∈ localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
          (SeparableClosure (LaurentSeries D.κ)) v, P (D.φ g)) ↔
        (∀ g ∈ localAbsoluteUpperRamificationGroup (LaurentSeries D'.κ)
          (SeparableClosure (LaurentSeries D'.κ)) v, P (D'.φ g)) := by
    have hm := PlaceCompletionDatum.map_localAbsoluteUpperRamificationGroup_eq D D' hr hrQ v
    constructor
    · intro h g hg
      have hmem : D'.φ g ∈ (localAbsoluteUpperRamificationGroup (LaurentSeries D.κ)
          (SeparableClosure (LaurentSeries D.κ)) v).map D.φ.toMulEquiv.toMonoidHom :=
        hm ▸ ⟨g, hg, rfl⟩
      obtain ⟨g₀, hg₀, hgg⟩ := hmem
      rw [← hgg]
      exact h g₀ hg₀
    · intro h g hg
      have hmem : D.φ g ∈ (localAbsoluteUpperRamificationGroup (LaurentSeries D'.κ)
          (SeparableClosure (LaurentSeries D'.κ)) v).map D'.φ.toMulEquiv.toMonoidHom :=
        hm.symm ▸ ⟨g, hg, rfl⟩
      obtain ⟨g₀, hg₀, hgg⟩ := hmem
      rw [← hgg]
      exact h g₀ hg₀
  unfold torsionCompletionSwan
  congr 1
  funext v
  rw [Nat.card_congr (Equiv.subtypeEquivRight fun m ↦
    key v fun h ↦ ((torsionBoundaryModule Λ F Q).ρ h).asHom.hom m = m)]

end Datum

section DatumIndependence

open AlgebraicGeometry CategoryTheory

universe u

/-- **Independence of the completion datum at a fixed place.** Let `C` be an integral scheme,
`W` a nonempty open of `C` such that `Γ(C, W)` is a Dedekind domain with fraction field `K(C)`,
and `Q` a prime of the integral closure of `Γ(C, W)` in `K(C)^sep` that contains the image of a
nonzero element of `Γ(C, W)`. Then any two completion data at `Q` give the same torsion Swan
conductor, for every field `Λ`, nonempty open `U` of `C` and étale sheaf of `Λ`-modules on `U`.
This is the uniqueness of the completion of a valued field together with the intrinsic nature of
the upper numbering filtration (Serre, *Local Fields*, II §3 and IV §3). -/
def TorsionCompletionSwanDatumIndependenceStatement : Prop :=
  ∀ (C : Scheme.{u}) [IsIntegral C] (W : C.Opens) [Nonempty W]
    [IsDedekindDomain Γ(C, W)] [IsFractionRing Γ(C, W) C.functionField]
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsPrime],
    (∃ r : Γ(C, W), r ≠ 0 ∧
      algebraMap Γ(C, W) (integralClosure Γ(C, W) (SeparableClosure C.functionField)) r ∈ Q) →
    ∀ (U : C.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
      (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
      (D D' : PlaceCompletionDatum C W Q),
      torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F D'

theorem torsionCompletionSwanDatumIndependence :
    TorsionCompletionSwanDatumIndependenceStatement.{u} := by
  intro C _ W _ _ _ Q _ ⟨r, hr, hrQ⟩ U _ Λ _ F D D'
  exact torsionCompletionSwan_eq_of_datum Λ F D D' hr hrQ

end DatumIndependence

end Langlands.Henniart.Laumon
