import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationBoxTopology
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusNeighborhoods

/-! # Products of local box subgroups in the adelic cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology NumberField Langlands.Global KTheory IsDedekindDomain
open scoped _root_.Topology RestrictedProduct
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

section Gluing

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]

local notation "V" => NumberFieldPlace K

variable (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

open Classical in
/-- If local subgroups have open traces on the local covered tori and contain the lifted integral
diagonal torus at almost all places, then the trace of their restricted product on the adelic
covered torus is open there. -/
theorem isOpen_kpAdelicLocalProduct_of_isOpen
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (W : ∀ v, Subgroup (D.localCocycle v).Extension)
    (hW : ∀ v, IsOpen ((W v).subgroupOf (kpLocalTorusPreimage D v) :
      Set (kpLocalTorusPreimage D v)))
    (hL : ∀ᶠ v in cofinite, D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ W v) :
    let _ : TopologicalSpace D.cocycle.Extension := D.adelicTopology
    IsOpen ((kpAdelicLocalProduct D W).subgroupOf (kpAdelicTorusPreimage D) :
      Set (kpAdelicTorusPreimage D)) := by
  let _ : TopologicalSpace D.cocycle.Extension := D.adelicTopology
  let : IsTopologicalGroup D.cocycle.Extension := D.adelic_isTopologicalGroup hOpen
  choose Wo hWo hWoeq using fun v => isOpen_induced_iff.mp (hW v)
  let good : Set V := {v | IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension) ∧
    D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ W v}
  have hgood : ∀ᶠ v in cofinite, v ∈ good := hOpen.and hL
  let U (v : V) : Set (D.localCocycle v).Extension := if v ∈ good then D.liftedLevel v else Wo v
  have hU (v : V) : IsOpen (U v) := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv]
      exact hv.1
    · simp only [U, ite_eq_right hv]
      exact hWo v
  have hUn (v : V) : (1 : (D.localCocycle v).Extension) ∈ U v := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv]
      exact Subgroup.one_mem _
    · simp only [U, ite_eq_right hv]
      have h := (Subgroup.one_mem ((W v).subgroupOf (kpLocalTorusPreimage D v)))
      exact (Set.ext_iff.mp (hWoeq v) (1 : kpLocalTorusPreimage D v)).mpr h
  have hUL (v : V) {z : (D.localCocycle v).Extension}
      (hz : z ∈ U v) (hzT : z ∈ kpLocalTorusPreimage D v) : z ∈ W v := by
    by_cases hv : v ∈ good
    · simp only [U, ite_eq_left hv] at hz
      exact hv.2 ⟨hz, hzT⟩
    · simp only [U, ite_eq_right hv] at hz
      exact (Set.ext_iff.mp (hWoeq v) ⟨z, hzT⟩).mp hz
  let B : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox U
  have hB : IsOpen B := RestrictedProduct.isOpen_coordinateBox U hU (hgood.mono fun v hv => by
    simp only [U, ite_eq_left hv]
    exact Set.Subset.rfl)
  have hQ : IsOpen (D.coverMap '' B) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hB
  have hOne : (1 : D.cocycle.Extension) ∈ D.coverMap '' B := ⟨1, hUn, D.coverMap.map_one⟩
  apply Subgroup.isOpen_of_mem_nhds _ (g := 1)
  refine Filter.mem_of_superset ((hQ.preimage continuous_subtype_val).mem_nhds hOne) ?_
  rintro t ⟨x, hx, hxt⟩
  refine ⟨x, fun v => hUL v (hx v) ?_, hxt⟩
  have he := (mem_kpAdelicTorusPreimage_iff D _).mp t.property v
  rw [← hxt, D.coverMap_right_apply] at he
  exact he

end Gluing

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

section Boxes

/-- In a normed field, a subring containing the closed unit ball has its units forming a
neighbourhood of `1`. -/
theorem units_mem_nhds_one_of_normed {L : Type*} [NormedField L] (R : Subring L)
    (hR : ∀ x : L, ‖x‖ ≤ 1 → x ∈ R) : (R.toSubmonoid.units : Set Lˣ) ∈ 𝓝 (1 : Lˣ) := by
  have hmem (x : L) (hx : ‖x - 1‖ < 1) : x ∈ R := by
    have hx' : x = 1 + (x - 1) := by ring
    rw [hx']
    exact add_mem (one_mem _) (hR _ hx.le)
  have h1 : IsOpen {u : Lˣ | ‖(u : L) - 1‖ < 1 ∧ ‖((u⁻¹ : Lˣ) : L) - 1‖ < 1} :=
    (isOpen_lt (continuous_norm.comp (Units.continuous_val.sub continuous_const))
      continuous_const).inter
      (isOpen_lt (continuous_norm.comp (Units.continuous_coe_inv.sub continuous_const))
        continuous_const)
  refine Filter.mem_of_superset (h1.mem_nhds ⟨by simp, by simp⟩) ?_
  rintro u ⟨hu, hu'⟩
  exact (Submonoid.mem_units_iff _ _).mpr ⟨hmem _ hu, hmem _ hu'⟩

/-- At every place the integral units form a neighbourhood of `1`. -/
theorem units_kpNumberFieldIntegralRings_mem_nhds (v : V) :
    ((O v).toSubmonoid.units : Set (F v)ˣ) ∈ 𝓝 (1 : (F v)ˣ) := by
  rcases v with v | w
  · exact units_mem_nhds_one_of_normed (L := (HeightOneSpectrum.adicAbv K v).Completion)
      (O (.inl v)) fun x hx => (mem_kpNumberFieldIntegralRings_iff_norm v x).mpr hx
  · have h (x : F (.inr w)) : x ∈ O (.inr w) := Subring.mem_top x
    exact Filter.univ_mem' fun u => (Submonoid.mem_units_iff _ _).mpr ⟨h _, h _⟩

/-- The tuples of integral units. -/
def kpUnitTupleSubgroup (v : V) : Subgroup (Fin r → (F v)ˣ) :=
  Subgroup.pi Set.univ fun _ => (O v).toSubmonoid.units

/-- The `n`-th powers of tuples of integral units. -/
def kpUnitPowerBox (n : ℕ) (v : V) : Subgroup (Fin r → (F v)ˣ) :=
  (kpUnitTupleSubgroup v).map (powMonoidHom n)

/-- The product of the entries of a tuple. -/
def kpTupleProd (v : V) : (Fin r → (F v)ˣ) →* (F v)ˣ :=
  MonoidHom.mk' (fun τ => ∏ k, τ k) fun a b => by
    simp only [Pi.mul_apply, Finset.prod_mul_distrib]

theorem kpTupleProd_apply (v : V) (τ : Fin r → (F v)ˣ) : kpTupleProd v τ = ∏ k, τ k := rfl

/-- The tuples of integral units whose product is an `e`-th power of an integral unit. -/
def kpAuxiliaryBox (e : ℕ) (v : V) : Subgroup (Fin r → (F v)ˣ) :=
  kpUnitTupleSubgroup v ⊓ ((O v).toSubmonoid.units.map (powMonoidHom e)).comap (kpTupleProd v)

theorem unitTuple_mem_nhds (v : V) :
    (kpUnitTupleSubgroup (r := r) v : Set (Fin r → (F v)ˣ)) ∈ 𝓝 (1 : Fin r → (F v)ˣ) := by
  have h := set_pi_mem_nhds (Set.finite_univ (α := Fin r))
    fun k _ => units_kpNumberFieldIntegralRings_mem_nhds (K := K) v
  exact Filter.mem_of_superset h fun θ hθ k _ => hθ k (Set.mem_univ k)

omit [NeZero n] in
theorem eventually_pow_mem_kpUnitPowerBox (v : V) :
    ∀ᶠ θ in 𝓝 (1 : Fin r → (F v)ˣ), θ ^ (2 * n) ∈ kpUnitPowerBox n v := by
  filter_upwards [unitTuple_mem_nhds v] with θ hθ
  refine ⟨θ ^ 2, (kpUnitTupleSubgroup v).pow_mem hθ 2, ?_⟩
  rw [powMonoidHom_apply, ← pow_mul]

theorem eventually_pow_mem_kpAuxiliaryBox (v : V) :
    ∀ᶠ θ in 𝓝 (1 : Fin r → (F v)ˣ), θ ^ (2 * n) ∈ kpAuxiliaryBox (2 * n ^ 2) v := by
  have hn : n ≠ 0 := NeZero.ne n
  have hP : (fun τ : Fin r → (F v)ˣ => ∏ k, τ k) ⁻¹' ((fun x : (F v)ˣ => x ^ n) ''
      ((O v).toSubmonoid.units : Set (F v)ˣ)) ∈ 𝓝 (1 : Fin r → (F v)ˣ) := by
    have hc : Continuous fun τ : Fin r → (F v)ˣ => ∏ k, τ k :=
      continuous_finsetProd _ fun k _ => continuous_apply k
    refine hc.continuousAt.preimage_mem_nhds ?_
    simpa using
      image_pow_mem_nhds_one_placeCompletion v hn (units_kpNumberFieldIntegralRings_mem_nhds v)
  filter_upwards [unitTuple_mem_nhds v, hP] with θ hθ hθP
  obtain ⟨u, hu, hθu⟩ := hθP
  refine ⟨(kpUnitTupleSubgroup v).pow_mem hθ _, u, hu, ?_⟩
  change u ^ (2 * n ^ 2) = ∏ k, (θ ^ (2 * n)) k
  have hθu' : u ^ n = ∏ k, θ k := hθu
  simp only [Pi.pow_apply, Finset.prod_pow, ← hθu', ← pow_mul]
  congr 1
  ring

/-- A diagonal matrix in the integral linear group has integral unit entries. -/
theorem units_of_diagonalUnits_mem_integralSubgroup {v : V} {τ : Fin r → (F v)ˣ}
    (h : GeneralLinear.Iwasawa.diagonalUnits τ ∈ GeneralLinearGroup.integralSubgroup (Fin r) (O v))
    (k : Fin r) : τ k ∈ (O v).toSubmonoid.units := by
  rw [GeneralLinearGroup.mem_integralSubgroup] at h
  refine ⟨?_, ?_⟩
  · have hk := h.1 k k
    change Matrix.diagonal (fun k => (τ k : F v)) k k ∈ O v at hk
    rwa [Matrix.diagonal_apply_eq] at hk
  · have hk := h.2 k k
    rw [← map_inv] at hk
    change Matrix.diagonal (fun k => ((τ⁻¹ k : (F v)ˣ) : F v)) k k ∈ O v at hk
    rwa [Matrix.diagonal_apply_eq] at hk

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)

theorem isKPPlacePairingTrivial_kpUnitPowerBox (v : V) :
    IsKPPlacePairingTrivial hζ c v (kpUnitPowerBox (r := r) n v) := by
  rintro _ ⟨β, -, rfl⟩ _ ⟨β', -, rfl⟩
  exact isKPPlacePairingTrivial_range_pow hζ c v _ ⟨β, rfl⟩ _ ⟨β', rfl⟩

theorem isKPPlacePairingTrivial_kpAuxiliaryBox {v : V}
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) (e : ℕ) :
    IsKPPlacePairingTrivial hζ c v (kpAuxiliaryBox (r := r) e v) := fun _ hτ _ hτ' =>
  torusPairing_kpNumberFieldPlacePairing_units hζ c hv (fun k => hτ.1 k (Set.mem_univ k))
    (fun k => hτ'.1 k (Set.mem_univ k))

end Boxes

variable {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (KTheory.placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection r (KTheory.placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (KTheory.placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (KTheory.placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

set_option hygiene false in
local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

open Classical in
/-- The local factors of the box product: the box subgroup of `n`-th powers of integral unit
tuples at the places of `S`, the box subgroup of integral unit tuples with product a `2n²`-th power
of an integral unit at the tame places of `T` outside `S`, and the lifted level elsewhere. -/
def kpExceptionalBoxFamily (S T : Finset V) (v : V) : Subgroup ((D₀).localCocycle v).Extension :=
  if v ∈ S then
    kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v (kpUnitPowerBox n v)
      (isKPPlacePairingTrivial_kpUnitPowerBox hζ c v)
  else if hv : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n then
    kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v (kpAuxiliaryBox (2 * n ^ 2) v)
      (isKPPlacePairingTrivial_kpAuxiliaryBox hζ c hv.2 _)
  else (D₀).liftedLevel v

/-- The box product: the restricted product of the local factors `kpExceptionalBoxFamily`. -/
def kpExceptionalBoxProduct (S T : Finset V) : Subgroup (D₀).cocycle.Extension :=
  kpAdelicLocalProduct D₀ (kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T)

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]

open Classical in
/-- The trace of the box product on the adelic covered torus is open there when `S` contains the
places where the lifted level is not open. -/
theorem isOpen_kpExceptionalBoxProduct
    (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v))) (S T : Finset V)
    (hS : ∀ v ∉ S, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension)) :
    let _ : TopologicalSpace (D₀).cocycle.Extension := (D₀).adelicTopology
    IsOpen ((kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T).subgroupOf
      (kpAdelicTorusPreimage D₀) : Set (kpAdelicTorusPreimage D₀)) := by
  refine isOpen_kpAdelicLocalProduct_of_isOpen D₀ hOpen _ (fun v => ?_) ?_
  · by_cases hvS : v ∈ S
    · simp only [kpExceptionalBoxFamily, ite_eq_left hvS]
      exact isOpen_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v _ _
        (eventually_pow_mem_kpUnitPowerBox v) (hπ v)
    · by_cases hvT : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n
      · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_left hvT]
        exact isOpen_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v _ _
          (eventually_pow_mem_kpAuxiliaryBox v) (hπ v)
      · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT]
        exact (hS v hvS).preimage continuous_subtype_val
  · filter_upwards [(S ∪ T).eventually_cofinite_notMem] with v hv
    have hvS : v ∉ S := fun h => hv (Finset.mem_union_left _ h)
    have hvT : ¬(v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n) :=
      fun h => hv (Finset.mem_union_right _ h.1)
    simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT]
    exact fun x hx => hx.1

/-- The restricted product of the box subgroups of `n`-th powers of diagonal tuples. -/
def kpPowerBoxProduct : Subgroup (D₀).cocycle.Extension :=
  kpAdelicLocalProduct D₀ fun v => kpLocalBoxSubgroup hc ρ hJ s hs hcoeff v
    (powMonoidHom n).range (isKPPlacePairingTrivial_range_pow hζ c v)

omit [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension] in
open Classical in
/-- The box product meets the box product of `n`-th powers only in elements whose product is not
a nontrivial coefficient: if `inl a = w * x` with `w` in the box product and `x` in the box product
of `n`-th powers, then `a = 1`. -/
theorem eq_one_of_inl_eq_mul (S T : Finset V)
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n) {a : rootsOfUnity n K}
    {w x : (D₀).cocycle.Extension} (hw : w ∈ kpExceptionalBoxProduct hc ρ hJ s hs hcoeff S T)
    (hx : x ∈ kpPowerBoxProduct hc ρ hJ s hs hcoeff)
    (h : NormalizedTwoCocycle.Extension.inl (D₀).cocycle a = w * x) : a = 1 := by
  obtain ⟨f, hf, rfl⟩ := hw
  obtain ⟨g, hg, rfl⟩ := hx
  rw [← map_mul] at h
  have hr (v : V) : ((f * g) v).right = 1 := by
    rw [← (D₀).coverMap_right_apply, ← h]
    rfl
  have hgW (v : V) : g v ∈ kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T v := by
    have hgr : (g v).right = ((f v).right)⁻¹ :=
      eq_inv_of_mul_eq_one_right (hr v)
    obtain ⟨hgl, _, ⟨β, rfl⟩, hgβ⟩ :=
      (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ (g v)).mp (hg v)
    by_cases hvS : v ∈ S
    · have hfv := hf v
      simp only [kpExceptionalBoxFamily, ite_eq_left hvS] at hfv ⊢
      obtain ⟨-, τ, hτ, hfτ⟩ := (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ (f v)).mp hfv
      exact mem_kpLocalBoxSubgroup_of_mem hc ρ hJ s hs hcoeff _ (hg v) (inv_mem hτ)
        (by rw [hgr, hfτ, map_inv])
    · by_cases hvT : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n
      · have hfv := hf v
        simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_left hvT] at hfv ⊢
        obtain ⟨-, τ, hτ, hfτ⟩ :=
          (mem_kpLocalBoxSubgroup_iff hc ρ hJ s hs hcoeff v _ _ (f v)).mp hfv
        exact mem_kpLocalBoxSubgroup_of_mem hc ρ hJ s hs hcoeff _ (hg v) (inv_mem hτ)
          (by rw [hgr, hfτ, map_inv])
      · have hv := hS v hvS
        have hfv := hf v
        simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT] at hfv ⊢
        have hlev : (g v).right ∈ adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
            (kpNumberFieldTamePlaces (K := K) n) r v := by
          rw [hgr]
          exact inv_mem (((D₀).mem_liftedLevel_iff v _).mp hfv).2
        have hint : GeneralLinear.Iwasawa.diagonalUnits (β ^ n) ∈
            GeneralLinearGroup.integralSubgroup (Fin r) (O v) := by
          rw [← show (g v).right = GeneralLinear.Iwasawa.diagonalUnits (β ^ n) from hgβ]
          simpa [adelicTameLinearLevel, hv] using hlev
        have hβ (k : Fin r) : β k ∈ (O v).toSubmonoid.units :=
          mem_units_kpNumberFieldIntegralRings_of_pow_mem hv (NeZero.ne n) (β k)
            (units_of_diagonalUnits_mem_integralSubgroup hint k)
        exact mem_liftedLevel_of_left_eq_one hc ρ hJ s hs hcoeff hv hgl hβ hgβ
  have h1 (v : V) : (f * g) v = 1 := by
    have hm : (f * g) v ∈ kpExceptionalBoxFamily hc ρ hJ s hs hcoeff S T v :=
      mul_mem (hf v) (hgW v)
    by_cases hvS : v ∈ S
    · simp only [kpExceptionalBoxFamily, ite_eq_left hvS] at hm
      exact eq_one_of_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff hm (hr v)
    · by_cases hvT : v ∈ T ∧ v ∈ kpNumberFieldTamePlaces (K := K) n
      · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_left hvT] at hm
        exact eq_one_of_mem_kpLocalBoxSubgroup hc ρ hJ s hs hcoeff hm (hr v)
      · simp only [kpExceptionalBoxFamily, ite_eq_right hvS, dite_eq_right hvT] at hm
        exact NormalizedTwoCocycle.Extension.ext (((D₀).mem_liftedLevel_iff v _).mp hm).1 (hr v)
  have hfg : f * g = 1 := RestrictedProduct.ext _ _ h1
  rw [hfg, map_one] at h
  exact NormalizedTwoCocycle.Extension.inl_injective _ (h.trans (map_one _).symm)

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
