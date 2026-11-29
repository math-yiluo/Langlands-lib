import Langlands.LocalFactor.Ramification.Herbrand.GeneralAbsolute
import Langlands.LocalFactor.Ramification.Herbrand.QuotientProof

/-!
# Transport of ramification groups along isomorphisms of local fields

Let `τ₀ : K ≃+* K'` be an isomorphism of nonarchimedean local fields preserving the valuation
relation and `τ : Ω ≃+* Ω'` an isomorphism of separable closures lying over it. Conjugation by
`τ` carries the finite upper ramification groups of a finite Galois subextension to those of its
image, the absolute upper groups `G^v` of `Ω / K` to those of `Ω' / K'`, and therefore wild
inertia and the right limits `G^{u+}`. This is transport of structure for the ramification
groups of Serre, *Local Fields*, IV §§1 and 3, which are defined from the valuations alone.

The base integer rings correspond because `τ₀` preserves the valuation; the integer rings of
finite extensions correspond because integrality is read off the coefficients of minimal
polynomials; lower groups and the Herbrand functions are then transported by the equivariant
ring isomorphism (`HerbrandBridge.mem_lowerRamificationGroup_iff_of_equivariant`). Conjugation
is a homeomorphism of the Krull topologies, so closures correspond as well.
-/

noncomputable section

open ValuativeRel

namespace Langlands.Ramification.Local

universe uK uK' uL uL' uΩ uΩ'

section Conjugation

variable {K : Type uK} {K' : Type uK'} [Field K] [Field K'] (τ₀ : K ≃+* K')
  {L : Type uL} {L' : Type uL'} [Field L] [Field L'] [Algebra K L] [Algebra K' L']
  (ρ : L ≃+* L') (hρ : ∀ x : K, ρ (algebraMap K L x) = algebraMap K' L' (τ₀ x))

include hρ in
theorem symm_algebraMap_of_semilinear (a : K') :
    ρ.symm (algebraMap K' L' a) = algebraMap K L (τ₀.symm a) := by
  apply ρ.injective
  rw [hρ, ρ.apply_symm_apply, τ₀.apply_symm_apply]

/-- Conjugation `σ ↦ ρ ∘ σ ∘ ρ⁻¹` by a ring isomorphism lying over `τ₀`. -/
def semilinearConj (σ : L ≃ₐ[K] L) : L' ≃ₐ[K'] L' :=
  AlgEquiv.ofRingEquiv (f := (ρ.symm.trans σ.toRingEquiv).trans ρ) fun a => by
    change ρ (σ (ρ.symm (algebraMap K' L' a))) = algebraMap K' L' a
    rw [symm_algebraMap_of_semilinear τ₀ ρ hρ, AlgEquiv.commutes, hρ, τ₀.apply_symm_apply]

@[simp] theorem semilinearConj_apply (σ : L ≃ₐ[K] L) (y : L') :
    semilinearConj τ₀ ρ hρ σ y = ρ (σ (ρ.symm y)) := rfl

/-- The isomorphism of automorphism groups given by conjugation by `ρ`. -/
def semilinearAutCongr : (L ≃ₐ[K] L) ≃* (L' ≃ₐ[K'] L') where
  toFun := semilinearConj τ₀ ρ hρ
  invFun := semilinearConj τ₀.symm ρ.symm (symm_algebraMap_of_semilinear τ₀ ρ hρ)
  left_inv σ := AlgEquiv.ext fun x => by simp
  right_inv σ := AlgEquiv.ext fun y => by simp
  map_mul' σ σ' := AlgEquiv.ext fun y => by simp

@[simp] theorem semilinearAutCongr_apply (σ : L ≃ₐ[K] L) (y : L') :
    semilinearAutCongr τ₀ ρ hρ σ y = ρ (σ (ρ.symm y)) := rfl

end Conjugation

section Fields

variable {K : Type uK} {K' : Type uK'} [Field K] [Field K'] (τ₀ : K ≃+* K')
  {Ω : Type uΩ} {Ω' : Type uΩ'} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
  (τ : Ω ≃+* Ω') (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x))

/-- The ring isomorphism between intermediate fields matched by `τ`. -/
def semilinearRestrict {E : IntermediateField K Ω} {E' : IntermediateField K' Ω'}
    (h : ∀ x, τ x ∈ E' ↔ x ∈ E) : E ≃+* E' where
  toFun x := ⟨τ x, (h x).mpr x.2⟩
  invFun y := ⟨τ.symm y, by rw [← h, τ.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (τ.symm_apply_apply x)
  right_inv y := Subtype.ext (τ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul τ (x : Ω) y)
  map_add' x y := Subtype.ext (map_add τ (x : Ω) y)

@[simp] theorem coe_semilinearRestrict {E : IntermediateField K Ω} {E' : IntermediateField K' Ω'}
    (h : ∀ x, τ x ∈ E' ↔ x ∈ E) (x : E) : (semilinearRestrict τ h x : Ω') = τ (x : Ω) := rfl

@[simp] theorem coe_semilinearRestrict_symm {E : IntermediateField K Ω}
    {E' : IntermediateField K' Ω'} (h : ∀ x, τ x ∈ E' ↔ x ∈ E) (y : E') :
    ((semilinearRestrict τ h).symm y : Ω) = τ.symm (y : Ω') := rfl

include hτ in
theorem semilinearRestrict_algebraMap {E : IntermediateField K Ω} {E' : IntermediateField K' Ω'}
    (h : ∀ x, τ x ∈ E' ↔ x ∈ E) (a : K) :
    semilinearRestrict τ h (algebraMap K E a) = algebraMap K' E' (τ₀ a) :=
  Subtype.ext (hτ a)

/-- The image of an intermediate field of `Ω / K` under `τ`, an intermediate field of
`Ω' / K'`. -/
def semilinearMapIntermediateField (E : IntermediateField K Ω) : IntermediateField K' Ω' where
  carrier := {y | τ.symm y ∈ E}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_mul] at *
    exact E.mul_mem ha hb
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact E.add_mem ha hb
  algebraMap_mem' a := by
    simp only [Set.mem_ofPred_eq]
    rw [symm_algebraMap_of_semilinear τ₀ τ hτ]
    exact E.algebraMap_mem _
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq, map_inv₀] at *
    exact E.inv_mem ha

theorem mem_semilinearMapIntermediateField_iff (E : IntermediateField K Ω) (y : Ω') :
    y ∈ semilinearMapIntermediateField τ₀ τ hτ E ↔ τ.symm y ∈ E := Iff.rfl

theorem apply_mem_semilinearMapIntermediateField_iff (E : IntermediateField K Ω) (x : Ω) :
    τ x ∈ semilinearMapIntermediateField τ₀ τ hτ E ↔ x ∈ E := by
  rw [mem_semilinearMapIntermediateField_iff, τ.symm_apply_apply]

theorem finiteDimensional_semilinearMapIntermediateField (E : IntermediateField K Ω)
    [FiniteDimensional K E] : FiniteDimensional K' (semilinearMapIntermediateField τ₀ τ hτ E) :=
  Module.Finite.of_equiv_equiv τ₀
    (semilinearRestrict τ (apply_mem_semilinearMapIntermediateField_iff τ₀ τ hτ E))
    (RingHom.ext fun a => (semilinearRestrict_algebraMap τ₀ τ hτ
      (apply_mem_semilinearMapIntermediateField_iff τ₀ τ hτ E) a).symm)

theorem isGalois_semilinearMapIntermediateField (E : IntermediateField K Ω)
    [IsGalois K E] : IsGalois K' (semilinearMapIntermediateField τ₀ τ hτ E) :=
  IsGalois.of_equiv_equiv (f := τ₀)
    (g := semilinearRestrict τ (apply_mem_semilinearMapIntermediateField_iff τ₀ τ hτ E))
    (RingHom.ext fun a => (semilinearRestrict_algebraMap τ₀ τ hτ
      (apply_mem_semilinearMapIntermediateField_iff τ₀ τ hτ E) a).symm)

/-- The image of a finite Galois subextension of `Ω / K` under `τ`. -/
def semilinearMapFiniteGalois (E : FiniteGaloisIntermediateField K Ω) :
    FiniteGaloisIntermediateField K' Ω' where
  toIntermediateField := semilinearMapIntermediateField τ₀ τ hτ E.toIntermediateField
  finiteDimensional := finiteDimensional_semilinearMapIntermediateField τ₀ τ hτ _
  isGalois := isGalois_semilinearMapIntermediateField τ₀ τ hτ _

end Fields

section Integers

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {L : Type uL} [Field L] [Algebra K L] [FiniteDimensional K L]

/-- The integer ring of the spectral realization of a finite extension `L / K` consists of the
elements whose minimal polynomial over `K` has integral coefficients. -/
theorem mem_localTopologicalData_integers_iff (x : L) :
    x ∈ (localTopologicalData K L).Integers ↔ ∀ n, (minpoly K x).coeff n ≤ᵥ 1 := by
  let := LocalGalois.localNormedField K
  let := LocalGalois.localNormedField_complete K
  let := LocalGalois.localNormedField_ultrametric K
  have hm : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
  have key : x ∈ (localTopologicalData K L).Integers ↔ spectralNorm K L x ≤ 1 := by
    let : ValuativeRel L := LocalField.canonicalValuativeRel K L
    have : (LocalField.canonicalValuation K L).Compatible :=
      Valuation.Compatible.ofValuation _
    change x ∈ (ValuativeRel.valuation L).integer ↔ _
    rw [Valuation.mem_integer_iff, ← (ValuativeRel.valuation L).vle_one_iff,
      (LocalField.canonicalValuation K L).vle_one_iff, ← NNReal.coe_le_coe, NNReal.coe_one]
    rfl
  rw [key, spectralNorm, spectralValue_le_one_iff hm]
  refine forall_congr' fun n => ?_
  rw [← norm_one (α := K), LocalGalois.localNormedField_le, (valuation K).vle_iff_le]

end Integers

section FiniteTransport

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {K' : Type uK'} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
  (τ₀ : K ≃+* K') (hv : ∀ a b : K, τ₀ a ≤ᵥ τ₀ b ↔ a ≤ᵥ b)
  {L : Type uL} [Field L] [Algebra K L] [FiniteDimensional K L]
  {L' : Type uL'} [Field L'] [Algebra K' L'] [FiniteDimensional K' L']
  (ρ : L ≃+* L') (hρ : ∀ x : K, ρ (algebraMap K L x) = algebraMap K' L' (τ₀ x))

omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel K']
  [TopologicalSpace K'] [IsNonarchimedeanLocalField K'] [FiniteDimensional K' L'] in
include hρ in
theorem minpoly_semilinear (x : L) :
    minpoly K' (ρ x) = (minpoly K x).map (τ₀ : K →+* K') :=
  (minpoly.map_eq_of_equiv_equiv (f := τ₀) (g := ρ) (RingHom.ext fun a => (hρ a).symm) x).symm

include hv hρ in
/-- A ring isomorphism over a valuation-preserving isomorphism of the bases matches the integer
rings of the spectral realizations. -/
theorem semilinear_mem_integers_iff (x : L) :
    ρ x ∈ (localTopologicalData K' L').Integers ↔ x ∈ (localTopologicalData K L).Integers := by
  rw [mem_localTopologicalData_integers_iff, mem_localTopologicalData_integers_iff,
    minpoly_semilinear τ₀ ρ hρ]
  refine forall_congr' fun n => ?_
  rw [Polynomial.coeff_map, RingHom.coe_coe, ← map_one τ₀]
  exact hv _ _

/-- The isomorphism of integer rings induced by `ρ`. -/
def semilinearIntegerEquiv :
    (localTopologicalData K L).Integers ≃+* (localTopologicalData K' L').Integers where
  toFun x := ⟨ρ x, (semilinear_mem_integers_iff τ₀ hv ρ hρ x).mpr x.2⟩
  invFun y := ⟨ρ.symm y, by
    rw [← semilinear_mem_integers_iff τ₀ hv ρ hρ, ρ.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext (ρ.symm_apply_apply (x : L))
  right_inv y := Subtype.ext (ρ.apply_symm_apply (y : L'))
  map_mul' x y := Subtype.ext (map_mul ρ (x : L) y)
  map_add' x y := Subtype.ext (map_add ρ (x : L) y)

@[simp] theorem coe_semilinearIntegerEquiv (x : (localTopologicalData K L).Integers) :
    (semilinearIntegerEquiv τ₀ hv ρ hρ x : L') = ρ x := rfl

theorem semilinearIntegerEquiv_smul (σ : L ≃ₐ[K] L) (a : (localTopologicalData K L).Integers) :
    letI := integerAction (localTopologicalData K L) K
    letI := integerAction (localTopologicalData K' L') K'
    semilinearIntegerEquiv τ₀ hv ρ hρ (σ • a) =
      semilinearAutCongr τ₀ ρ hρ σ • semilinearIntegerEquiv τ₀ hv ρ hρ a := by
  apply Subtype.ext
  change ρ (σ a) = ρ (σ (ρ.symm (ρ a)))
  rw [ρ.symm_apply_apply]

include hv in
theorem semilinearAutCongr_mem_lowerRamificationGroup_iff (i : ℕ) (σ : L ≃ₐ[K] L) :
    semilinearAutCongr τ₀ ρ hρ σ ∈ lowerRamificationGroup (localTopologicalData K' L') K' i ↔
      σ ∈ lowerRamificationGroup (localTopologicalData K L) K i := by
  let := integerAction (localTopologicalData K L) K
  let := integerAction (localTopologicalData K' L') K'
  exact HerbrandBridge.mem_lowerRamificationGroup_iff_of_equivariant
    (semilinearIntegerEquiv τ₀ hv ρ hρ) (semilinearAutCongr τ₀ ρ hρ)
    (semilinearIntegerEquiv_smul τ₀ hv ρ hρ) i σ

include hv ρ hρ in
theorem lowerGroupOrder_semilinear (i : ℕ) :
    lowerGroupOrder (localTopologicalData K' L') K' i =
      lowerGroupOrder (localTopologicalData K L) K i := by
  let := integerAction (localTopologicalData K L) K
  let := integerAction (localTopologicalData K' L') K'
  exact HerbrandBridge.lowerRamificationCard_of_equivariant
    (semilinearIntegerEquiv τ₀ hv ρ hρ) (semilinearAutCongr τ₀ ρ hρ)
    (semilinearIntegerEquiv_smul τ₀ hv ρ hρ) i

include hv hρ in
theorem herbrandPhi_semilinear (u : ℝ) :
    herbrandPhi (localTopologicalData K' L') K' u =
      herbrandPhi (localTopologicalData K L) K u := by
  rcases le_total u 0 with hu | hu
  · rw [herbrandPhi_of_nonpos _ _ hu, herbrandPhi_of_nonpos _ _ hu]
  · rw [herbrandPhi_floor _ _ hu, herbrandPhi_floor _ _ hu]
    simp only [lowerGroupOrder_semilinear τ₀ hv ρ hρ]

include hv hρ in
theorem herbrandPsi_semilinear (v : ℝ) :
    herbrandPsi (localTopologicalData K' L') K' v =
      herbrandPsi (localTopologicalData K L) K v := by
  apply (herbrandPhi_strictMono (localTopologicalData K' L') K').injective
  rw [herbrandPhi_herbrandPsi, herbrandPhi_semilinear τ₀ hv ρ hρ, herbrandPhi_herbrandPsi]

include hv in
theorem semilinearAutCongr_mem_lowerRamificationGroupInt_iff (i : ℤ) (σ : L ≃ₐ[K] L) :
    semilinearAutCongr τ₀ ρ hρ σ ∈ lowerRamificationGroupInt (localTopologicalData K' L') K' i ↔
      σ ∈ lowerRamificationGroupInt (localTopologicalData K L) K i := by
  have h₁ : lowerRamificationGroupInt (localTopologicalData K L) K i =
      if i < 0 then ⊤ else lowerRamificationGroup (localTopologicalData K L) K i.toNat := rfl
  have h₂ : lowerRamificationGroupInt (localTopologicalData K' L') K' i =
      if i < 0 then ⊤ else lowerRamificationGroup (localTopologicalData K' L') K' i.toNat := rfl
  rw [h₁, h₂]
  split_ifs
  · simp
  · exact semilinearAutCongr_mem_lowerRamificationGroup_iff τ₀ hv ρ hρ _ σ

include hv in
/-- Conjugation by a ring isomorphism over a valuation-preserving isomorphism of local fields
matches the finite upper ramification groups. -/
theorem semilinearAutCongr_mem_localUpperRamificationGroup_iff (v : ℝ) (σ : L ≃ₐ[K] L) :
    semilinearAutCongr τ₀ ρ hρ σ ∈ localUpperRamificationGroup K' L' v ↔
      σ ∈ localUpperRamificationGroup K L v := by
  unfold localUpperRamificationGroup
  rw [upperRamificationGroup_eq_lower, upperRamificationGroup_eq_lower,
    herbrandPsi_semilinear τ₀ hv ρ hρ]
  exact semilinearAutCongr_mem_lowerRamificationGroupInt_iff τ₀ hv ρ hρ _ σ

end FiniteTransport

section Galois

variable {K : Type uK} {K' : Type uK'} [Field K] [Field K'] (τ₀ : K ≃+* K')
  {Ω : Type uΩ} {Ω' : Type uΩ'} [Field Ω] [Field Ω'] [Algebra K Ω] [Algebra K' Ω']
  (τ : Ω ≃+* Ω') (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x))

/-- The inverse of a conjugation `c` satisfying `c σ ∘ τ = τ ∘ σ` satisfies the analogous identity
for `τ⁻¹`. -/
theorem symm_apply_of_semilinear (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (σ' : Ω' ≃ₐ[K'] Ω') (y : Ω') :
    c.symm σ' (τ.symm y) = τ.symm (σ' y) := by
  apply τ.injective
  rw [τ.apply_symm_apply, ← hc, τ.apply_symm_apply, MulEquiv.apply_symm_apply]

include hτ in
/-- A conjugation `c` with `c σ ∘ τ = τ ∘ σ` is continuous for the Krull topologies: it maps the
fixing group of `τ⁻¹ E'` into the fixing group of a finite subextension `E'`. -/
theorem continuous_of_semilinear (c : (Ω ≃ₐ[K] Ω) →* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) : Continuous c := by
  apply continuous_of_continuousAt_one c
  rw [ContinuousAt, map_one, Filter.tendsto_def]
  intro U hU
  obtain ⟨E', hE', hsub⟩ := (krullTopology_mem_nhds_one_iff K' Ω' U).mp hU
  let E := semilinearMapIntermediateField τ₀.symm τ.symm (symm_algebraMap_of_semilinear τ₀ τ hτ) E'
  have hE : FiniteDimensional K E := finiteDimensional_semilinearMapIntermediateField _ _ _ E'
  refine (krullTopology_mem_nhds_one_iff K Ω _).mpr ⟨E, hE, fun σ hσ => hsub ?_⟩
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hσ ⊢
  intro y hy
  have hy' : τ.symm y ∈ E := by
    change τ.symm.symm (τ.symm y) ∈ E'
    rw [RingEquiv.symm_symm, τ.apply_symm_apply]
    exact hy
  rw [← τ.apply_symm_apply y, hc, hσ _ hy']

/-- A conjugation `c` with `c σ ∘ τ = τ ∘ σ` is a homeomorphism for the Krull topologies. -/
def semilinearGaloisHomeomorph (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) :
    (Ω ≃ₐ[K] Ω) ≃ₜ (Ω' ≃ₐ[K'] Ω') where
  toEquiv := c.toEquiv
  continuous_toFun := continuous_of_semilinear τ₀ τ hτ c.toMonoidHom hc
  continuous_invFun := continuous_of_semilinear τ₀.symm τ.symm
    (symm_algebraMap_of_semilinear τ₀ τ hτ) c.symm.toMonoidHom (symm_apply_of_semilinear τ c hc)

include hτ in
/-- Such a conjugation carries the closure of a subgroup to the closure of its image. -/
theorem map_topologicalClosure_of_semilinear (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (S : Subgroup (Ω ≃ₐ[K] Ω)) :
    S.topologicalClosure.map c.toMonoidHom = (S.map c.toMonoidHom).topologicalClosure := by
  apply SetLike.coe_injective
  rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe,
    Subgroup.coe_map]
  exact (semilinearGaloisHomeomorph τ₀ τ hτ c hc).image_closure _

/-- The preimage under `τ` of a finite Galois subextension of `Ω' / K'`. -/
def semilinearComapFiniteGalois (L' : FiniteGaloisIntermediateField K' Ω') :
    FiniteGaloisIntermediateField K Ω :=
  semilinearMapFiniteGalois τ₀.symm τ.symm (symm_algebraMap_of_semilinear τ₀ τ hτ) L'

theorem apply_mem_iff_mem_semilinearComapFiniteGalois (L' : FiniteGaloisIntermediateField K' Ω')
    (x : Ω) : τ x ∈ L'.toIntermediateField ↔
      x ∈ (semilinearComapFiniteGalois τ₀ τ hτ L').toIntermediateField := Iff.rfl

theorem absoluteFiniteRestriction_apply_coe (L : FiniteGaloisIntermediateField K Ω)
    (σ : Ω ≃ₐ[K] Ω) (x : L) : (absoluteFiniteRestriction K Ω L σ x : Ω) = σ x :=
  AlgEquiv.restrictNormalHom_apply L.toIntermediateField σ x

/-- Restricting `c σ` to `L'` is the conjugate, by `τ`, of the restriction of `σ` to `τ⁻¹ L'`. -/
theorem absoluteFiniteRestriction_semilinear (c : (Ω ≃ₐ[K] Ω) → (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (σ : Ω ≃ₐ[K] Ω)
    (L' : FiniteGaloisIntermediateField K' Ω') :
    absoluteFiniteRestriction K' Ω' L' (c σ) =
      semilinearAutCongr τ₀
        (semilinearRestrict τ (apply_mem_iff_mem_semilinearComapFiniteGalois τ₀ τ hτ L'))
        (semilinearRestrict_algebraMap τ₀ τ hτ _)
        (absoluteFiniteRestriction K Ω (semilinearComapFiniteGalois τ₀ τ hτ L') σ) := by
  apply AlgEquiv.ext
  intro y
  apply Subtype.ext
  rw [semilinearAutCongr_apply, coe_semilinearRestrict, absoluteFiniteRestriction_apply_coe,
    absoluteFiniteRestriction_apply_coe, coe_semilinearRestrict_symm,
    ← hc σ (τ.symm y), τ.apply_symm_apply]

end Galois

section Absolute

variable {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]

/-- Membership in the absolute upper group of a local field, through the finite restrictions. -/
theorem mem_localAbsoluteUpperRamificationGroup_iff (v : ℝ) (σ : Ω ≃ₐ[K] Ω) :
    σ ∈ localAbsoluteUpperRamificationGroup K Ω v ↔
      ∀ L : FiniteGaloisIntermediateField K Ω,
        absoluteFiniteRestriction K Ω L σ ∈ localUpperRamificationGroup K L v := by
  unfold localAbsoluteUpperRamificationGroup absoluteUpperRamificationGroup
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl

variable {K' : Type uK'} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K']
  {Ω' : Type uΩ'} [Field Ω'] [Algebra K' Ω'] [IsSepClosure K' Ω']
  (τ₀ : K ≃+* K') (hv : ∀ a b : K, τ₀ a ≤ᵥ τ₀ b ↔ a ≤ᵥ b)
  (τ : Ω ≃+* Ω') (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x))

include hv hτ in
theorem apply_mem_localAbsoluteUpperRamificationGroup (c : (Ω ≃ₐ[K] Ω) → (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (v : ℝ) {σ : Ω ≃ₐ[K] Ω}
    (hσ : σ ∈ localAbsoluteUpperRamificationGroup K Ω v) :
    c σ ∈ localAbsoluteUpperRamificationGroup K' Ω' v := by
  rw [mem_localAbsoluteUpperRamificationGroup_iff] at hσ ⊢
  intro L'
  rw [absoluteFiniteRestriction_semilinear τ₀ τ hτ c hc σ L',
    semilinearAutCongr_mem_localUpperRamificationGroup_iff τ₀ hv]
  exact hσ _

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] [TopologicalSpace K']
  [IsNonarchimedeanLocalField K'] in
include hv in
theorem symm_vle_iff_of_semilinear (a b : K') : τ₀.symm a ≤ᵥ τ₀.symm b ↔ a ≤ᵥ b := by
  rw [← hv, τ₀.apply_symm_apply, τ₀.apply_symm_apply]

include hv hτ in
/-- Conjugation by `τ` matches the absolute upper ramification groups. -/
theorem semilinear_mem_localAbsoluteUpperRamificationGroup_iff
    (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (v : ℝ) (σ : Ω ≃ₐ[K] Ω) :
    c σ ∈ localAbsoluteUpperRamificationGroup K' Ω' v ↔
      σ ∈ localAbsoluteUpperRamificationGroup K Ω v := by
  refine ⟨fun h => ?_, apply_mem_localAbsoluteUpperRamificationGroup τ₀ hv τ hτ c hc v⟩
  have := apply_mem_localAbsoluteUpperRamificationGroup τ₀.symm
    (symm_vle_iff_of_semilinear τ₀ hv) τ.symm (symm_algebraMap_of_semilinear τ₀ τ hτ) c.symm
    (symm_apply_of_semilinear τ c hc) v h
  rwa [MulEquiv.symm_apply_apply] at this

include hv hτ in
theorem map_localAbsoluteUpperRamificationGroup_of_semilinear
    (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (v : ℝ) :
    (localAbsoluteUpperRamificationGroup K Ω v).map c.toMonoidHom =
      localAbsoluteUpperRamificationGroup K' Ω' v := by
  ext σ'
  obtain ⟨σ, rfl⟩ := c.surjective σ'
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply,
    semilinear_mem_localAbsoluteUpperRamificationGroup_iff τ₀ hv τ hτ c hc]

include hv hτ in
/-- Closed limits of absolute upper groups, such as wild inertia and the right limits `G^{u+}`,
correspond under conjugation by `τ`. -/
theorem map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear
    (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) (p : ℝ → Prop) :
    (⨆ (v : ℝ) (_ : p v), localAbsoluteUpperRamificationGroup K Ω v).topologicalClosure.map
        c.toMonoidHom =
      (⨆ (v : ℝ) (_ : p v), localAbsoluteUpperRamificationGroup K' Ω' v).topologicalClosure := by
  rw [map_topologicalClosure_of_semilinear τ₀ τ hτ c hc]
  simp only [Subgroup.map_iSup,
    map_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ c hc]

include hv hτ in
theorem map_localWildInertia_of_semilinear (c : (Ω ≃ₐ[K] Ω) ≃* (Ω' ≃ₐ[K'] Ω'))
    (hc : ∀ (σ : Ω ≃ₐ[K] Ω) (x : Ω), c σ (τ x) = τ (σ x)) :
    (localWildInertia K Ω).map c.toMonoidHom = localWildInertia K' Ω' :=
  map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ c hc (0 < ·)

end Absolute

end Langlands.Ramification.Local
