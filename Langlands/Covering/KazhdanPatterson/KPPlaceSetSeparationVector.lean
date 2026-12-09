import Langlands.Covering.KazhdanPatterson.KPArchimedeanTensorSmooth
import Langlands.Covering.KazhdanPatterson.KPLocalFiniteCellLevel
import Langlands.Covering.KazhdanPatterson.KPFactorizableTorusMaximalAbelianProof
import Langlands.Covering.GenuineEnvelopingDerivatives
import Langlands.Covering.KazhdanPatterson.KPPlaceSetWhittakerSeparationStatement

/-!
# The separating vectors of the place-set Jacquet integrals

Let `H v` be local maximal commutative subgroups of the torus preimages as in
`IsKPLocalMaximalAbelianFamily`, `ω'` a character of their restricted product `H̃_*`, and
`λ_v = kpLocalSphericalCharacter D H hB ω' v` its local restrictions (with the Borel half modulus).
For a finite set `S` of places, elements `e v` of the torus preimages, elements `w v` of the local
covers with `q_v(w_v)⁻¹ u q_v(w_v)` lower unitriangular for every upper unitriangular `u`, and
functions `φ v`, this module defines the local factors `kpSeparationFactor`:

* at `v ∈ S`, the cell factor `g ↦ Φ_v(e_v⁻¹ g w_v)` of `kpLocalCellFactor`, for the character
  `μ_v(h) = λ_v(e_v h e_v⁻¹)` of `H v` and the function `φ v`;
* at `v ∉ S`, the spherical vector `kpLocalSphericalVector` for `λ_v`.

At the finite places of `S`, with `φ v` the indicator function of a small open subgroup, these
are the small-subgroup vectors of the construction in the proof of Lemma I.3.1 of Kazhdan and
Patterson (*Metaplectic forms*, printed p. 75); at the infinite places, with `φ v` a smooth bump,
they are its archimedean adaptation; outside `S` they are the normalized spherical vectors
(Lemma I.1.3, p. 60, and §II.2, pp. 118–119). When the places outside `S` are tame with `λ_v` trivial on
`L_v ∩ H v`, the factors are genuine for the character of the coefficients, transform on the left
under `H v` by `λ_v` and are left invariant under the canonical lift of the upper unitriangular
group. Their restricted tensor product then lies in the induced space `borelInducedFunctions`
as soon as it is smooth in the archimedean directions and the factors at the finite places of `S`
are right invariant under open neighbourhoods of the identity
(`restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions`); it is a pure tensor spherical
outside `S` (`isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField
open NormalizedTwoCocycle.Extension (projection inl)
open RestrictedProductCocycleData
open Filter _root_.Topology
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

section Conj

variable {G : Type*} [Group G] {H : Subgroup G}

/-- The character `h ↦ λ(e h e⁻¹)` of a subgroup `H` normalized by `e`. -/
def kpConjCharacter (e : G) (he : ∀ h ∈ H, e * h * e⁻¹ ∈ H) (lam : H →* ℂˣ) : H →* ℂˣ where
  toFun h := lam ⟨e * h * e⁻¹, he h h.2⟩
  map_one' := by
    rw [← map_one lam]
    congr 1
    ext
    simp
  map_mul' x y := by
    rw [← map_mul]
    congr 1
    ext
    simp only [Subgroup.coe_mul]
    group

theorem kpConjCharacter_apply (e : G) (he : ∀ h ∈ H, e * h * e⁻¹ ∈ H) (lam : H →* ℂˣ) (h : H) :
    kpConjCharacter e he lam h = lam ⟨e * h * e⁻¹, he h h.2⟩ :=
  rfl

end Conj

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (hA : ∀ a : A, a ^ n = 1)
  {H : ∀ v, Subgroup (D.localCocycle v).Extension} (hH : IsKPLocalMaximalAbelianFamily D H)
  (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

local notation "V" => NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation:max "q" v:max => projection (D.localCocycle v)
local notation "L" => D.liftedLevel
local notation "p" => kpNumberFieldAdelicProjection D

/-- The character `μ_v(h) = λ_v(e h e⁻¹)` of `H v`, for `e` in the torus preimage, which normalizes
`H v`. -/
def kpSeparationCharacter (v : V) (e : kpLocalTorusPreimage D v) : H v →* ℂˣ :=
  kpConjCharacter (e : E v)
    (fun _ hh => (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH).conj_mem e.2 hh)
    (kpLocalSphericalCharacter D H hB ω' v)

/-- The local factors of the separating vector: the cell factor `g ↦ Φ_v(e_v⁻¹ g w_v)` for the
character `kpSeparationCharacter` and the function `φ v` at the places of `S`, and the spherical
vector for `λ_v` outside `S`. -/
def kpSeparationFactor (S : Finset V) (e : ∀ v, kpLocalTorusPreimage D v) (wt : ∀ v, E v)
    (φ : ∀ v, E v → ℂ) (v : V) : E v → ℂ :=
  if v ∈ S then
    kpLocalCellFactor D v hA (H v) (wt v) (e v) (kpSeparationCharacter D hH hB ω' v (e v)) (φ v)
  else kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)

variable {D hA hH hB ω'}

variable {S : Finset (NumberFieldPlace K)} {e : ∀ v, kpLocalTorusPreimage D v}
  {wt : ∀ v, (D.localCocycle v).Extension} {φ : ∀ v, (D.localCocycle v).Extension → ℂ}

theorem kpSeparationFactor_of_mem {v : V} (hv : v ∈ S) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v =
      kpLocalCellFactor D v hA (H v) (wt v) (e v) (kpSeparationCharacter D hH hB ω' v (e v))
        (φ v) := by
  simp [kpSeparationFactor, hv]

theorem kpSeparationFactor_of_not_mem {v : V} (hv : v ∉ S) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v =
      kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v) := by
  simp [kpSeparationFactor, hv]


section Local


variable (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
  (hlam : ∀ v ∉ S, ∀ m : H v, (m : (D.localCocycle v).Extension) ∈ D.liftedLevel v →
    kpLocalSphericalCharacter D H hB ω' v m = 1)
  (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (KTheory.placeCompletion K v),
    (projection (D.localCocycle v) (wt v))⁻¹ * u * projection (D.localCocycle v) (wt v) ∈
      lowerUnipotent r (KTheory.placeCompletion K v))

omit [NeZero n] in
include hS in
/-- The infinite places lie in `S`, since they are not tame. -/
theorem inr_mem_of_tame (w' : NumberField.InfinitePlace K) : (.inr w' : V) ∈ S := by
  by_contra h
  exact hS _ h

include hS hlam hw in
/-- The left law under `H v` with the local character `λ_v`. -/
theorem kpSeparationFactor_mul_left (v : V) (m : H v) (g : E v) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v (m * g) =
      (kpLocalSphericalCharacter D H hB ω' v m : ℂ) * kpSeparationFactor D hA hH hB ω' S e wt φ v g := by
  by_cases hv : v ∈ S
  · rw [kpSeparationFactor_of_mem hv]
    refine kpLocalCellFactor_mul_left (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH)
      (hw v hv) (e v).2 _ (fun h h' hh' => ?_) m g
    rw [kpSeparationCharacter, kpConjCharacter_apply]
    congr 1
    apply Subtype.ext
    change (e v : (D.localCocycle v).Extension) * h' * (e v : (D.localCocycle v).Extension)⁻¹ = h
    rw [hh']
    group
  · rw [kpSeparationFactor_of_not_mem hv]
    simpa only [Subgroup.coe_one, mul_one] using
      kpLocalSphericalVector_mul D hA v _ (hS v hv) (hH.1 v) (hlam v hv) m 1 1 g

include hS hlam hw in
/-- Left invariance under the canonical lift of the upper unitriangular group. -/
theorem kpSeparationFactor_unipotent_mul (v : V) (u : upperUnipotent r (F v)) (g : E v) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v (kpLocalUpperUnipotentLift D hA v u * g) =
      kpSeparationFactor D hA hH hB ω' S e wt φ v g := by
  by_cases hv : v ∈ S
  · rw [kpSeparationFactor_of_mem hv]
    exact kpLocalCellFactor_unipotent_mul
      (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH) (hw v hv) (e v).2 ⟨u, rfl⟩ g
  · rw [kpSeparationFactor_of_not_mem hv]
    simpa only [Subgroup.coe_one, one_mul, mul_one, map_one, Units.val_one] using
      kpLocalSphericalVector_mul D hA v _ (hS v hv) (hH.1 v) (hlam v hv) 1 ⟨_, ⟨u, rfl⟩⟩ 1 g

include hS hlam in
/-- Right invariance under the lifted level outside `S`. -/
theorem kpSeparationFactor_mul_liftedLevel {v : V} (hv : v ∉ S) (g : E v) {k : E v}
    (hk : k ∈ L v) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v (g * k) =
      kpSeparationFactor D hA hH hB ω' S e wt φ v g := by
  rw [kpSeparationFactor_of_not_mem hv]
  simpa only [Subgroup.coe_one, one_mul, map_one, Units.val_one] using
    kpLocalSphericalVector_mul D hA v _ (hS v hv) (hH.1 v) (hlam v hv) 1 1 ⟨k, hk⟩ g

include hS hlam in
/-- The value one on the lifted level outside `S`. -/
theorem kpSeparationFactor_liftedLevel {v : V} (hv : v ∉ S) {k : E v} (hk : k ∈ L v) :
    kpSeparationFactor D hA hH hB ω' S e wt φ v k = 1 := by
  rw [← one_mul k, kpSeparationFactor_mul_liftedLevel hS hlam hv 1 hk,
    kpSeparationFactor_of_not_mem hv]
  exact kpLocalSphericalVector_one D hA v _ (hS v hv) (hH.1 v) (hlam v hv)

/-- The local character `λ_v` at the image of a coefficient `a` is `ε a` when `ω'` is. -/
theorem kpLocalSphericalCharacter_inl {ε : A →* ℂˣ}
    (hω : ∀ (a : A) (h : kpAdelicLocalProduct D H), (h : D.cocycle.Extension) = inl D.cocycle a →
      ω' h = ε a)
    (v : V) (a : A) (h : inl (D.localCocycle v) a ∈ H v) :
    kpLocalSphericalCharacter D H hB ω' v ⟨_, h⟩ = ε a := by
  apply Units.ext
  have hemb : (kpLocalSubgroupEmbedding D H v ⟨_, h⟩ : D.cocycle.Extension) = inl D.cocycle a :=
    D.localEmbedding_inl v a
  rw [coe_kpLocalSphericalCharacter, hω a _ hemb,
    borelHalfModulus_of_map_eq_diagonal (t := 1) _ (by
      rw [hemb, kpNumberFieldAdelicProjection_inl, map_one])]
  simp

include hS hlam hw in
/-- The local factors are genuine for the character `ε` of the coefficients when `ω'` restricts to
`ε` on the coefficients, and equal to one on the lifted levels outside `S`. -/
theorem isGenuineLocalFactors_kpSeparationFactor {ε : A →* ℂˣ}
    (hω : ∀ (a : A) (h : kpAdelicLocalProduct D H), (h : D.cocycle.Extension) = inl D.cocycle a →
      ω' h = ε a) :
    D.IsGenuineLocalFactors ε (kpSeparationFactor D hA hH hB ω' S e wt φ) where
  genuine v a g := by
    have ha : inl (D.localCocycle v) a ∈ H v :=
      (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH).ker_le (by simp)
    rw [show inl (D.localCocycle v) a = ((⟨_, ha⟩ : H v) : E v) from rfl,
      kpSeparationFactor_mul_left hS hlam hw, kpLocalSphericalCharacter_inl hω]
  eventually_eq_one := by
    refine eventually_cofinite.mpr (S.finite_toSet.subset fun v hv => ?_)
    by_contra hvS
    exact hv fun k hk => kpSeparationFactor_liftedLevel hS hlam hvS hk

end Local

section Level

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

omit [NeZero n] in
/-- A function right invariant under a subgroup `K'` after conjugation by `w`, `K'` open, is right
invariant under an open neighbourhood of the identity. -/
theorem exists_isOpen_mul_eq_of_conj {v : V} (f : E v → ℂ) (w₀ : E v) {K' : Subgroup (E v)}
    (hK' : IsOpen (K' : Set (E v))) (hf : ∀ g, ∀ k ∈ K', f (g * (w₀ * k * w₀⁻¹)) = f g) :
    ∃ N : Set (E v), IsOpen N ∧ (1 : E v) ∈ N ∧ ∀ g, ∀ k ∈ N, f (g * k) = f g := by
  let c : E v ≃ₜ E v := (Homeomorph.mulLeft w₀).trans (Homeomorph.mulRight w₀⁻¹)
  refine ⟨c '' K', c.isOpenMap _ hK', ⟨1, K'.one_mem, by simp [c]⟩, ?_⟩
  rintro g _ ⟨k, hk, rfl⟩
  exact hf g k hk

/-- A cell factor at a place of `S` with `φ` the indicator function of an open subgroup `K'` as in
`exists_isKPCellFactorization_inl` is right invariant under an open neighbourhood of the
identity. -/
theorem exists_isOpen_kpSeparationFactor_mul_eq
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {v : V} (hv : v ∈ S) {K' : Subgroup (E v)} (hK' : IsOpen (K' : Set (E v)))
    (hK : IsKPCellFactorization (H v) (kpLocalLiftedUnipotent D hA v)
      (kpLocalConjugateUnipotent D v hA (wt v)) K')
    (hμ : ∀ h : H v, (h : E v) ∈ K' → kpSeparationCharacter D hH hB ω' v (e v) h = 1)
    (hφ : φ v = (K' : Set (E v)).indicator 1) :
    ∃ N : Set (E v), IsOpen N ∧ (1 : E v) ∈ N ∧
      ∀ g, ∀ k ∈ N, kpSeparationFactor D hA hH hB ω' S e wt φ v (g * k) =
        kpSeparationFactor D hA hH hB ω' S e wt φ v g := by
  refine exists_isOpen_mul_eq_of_conj _ (wt v) hK' fun g k hk => ?_
  rw [kpSeparationFactor_of_mem hv, hφ]
  exact kpLocalCellFactor_indicator_mul_right
    (IsKPLocalMaximalAbelianFamily.isKPLocalMaximalAbelian D v hH) (hw v hv) hK hμ g hk

end Level

section Global

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

include hOpen in
/-- **The separating vector lies in `𝓕_*(ω')`.** Let the places outside `S` be tame, with open
lifted levels and `λ_v` trivial on `L_v ∩ H v`, let `ω'` be continuous and equal to `ε` on the
coefficients, let the cell factors at the finite places of `S` be right invariant under open
neighbourhoods of the identity, and let the cell factors at the infinite places have smooth
slices. Then the restricted tensor product of the factors `kpSeparationFactor` lies in the
induced space `borelInducedFunctions` of `ω'`. -/
theorem restrictedTensor_kpSeparationFactor_mem_borelInducedFunctions
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hLo : ∀ v ∉ S, IsOpen (L v : Set (E v)))
    (hlam : ∀ v ∉ S, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {ε : A →* ℂˣ}
    (hω : ∀ (a : A) (h : kpAdelicLocalProduct D H), (h : D.cocycle.Extension) = inl D.cocycle a →
      ω' h = ε a)
    (hωc : letI := D.adelicTopology; Continuous ω')
    (hlev : ∀ v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (.inl v' : V) ∈ S →
      ∃ N : Set (E (.inl v')), IsOpen N ∧ (1 : E (.inl v')) ∈ N ∧
        ∀ g, ∀ k ∈ N, kpSeparationFactor D hA hH hB ω' S e wt φ (.inl v') (g * k) =
          kpSeparationFactor D hA hH hB ω' S e wt φ (.inl v') g)
    (hslice : ∀ (w' : NumberField.InfinitePlace K) (g : E (.inr w')),
      ∃ h ∈ ArchimedeanGL.smoothFunctions K r, ∀ᶠ y in 𝓝 (1 : E (.inr w')),
        ∀ x : InfiniteAdelicGL K r,
          projection (D.localCocycle (.inr w')) y =
            Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w') x →
          kpSeparationFactor D hA hH hB ω' S e wt φ (.inr w') (g * y) = h x) :
    D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ) ∈
      (letI := D.adelicTopology;
        borelInducedFunctions (kpNumberFieldAdelicProjection D)
          (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB
          ω') := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hF := isGenuineLocalFactors_kpSeparationFactor (hA := hA) (hH := hH) (e := e) (φ := φ) hS hlam hw hω
  have hsmooth := IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor D hOpen hF hπ hslice
  -- the open neighbourhoods of the identity for the finite level
  have hlev' : ∀ v, ∃ N : Set (E v), IsOpen N ∧ (1 : E v) ∈ N ∧
      (v ∉ S → N = (L v : Set (E v))) ∧
      ∀ g, ∀ k ∈ N, (∀ w' : NumberField.InfinitePlace K, v = .inr w' → k.right = 1) →
        kpSeparationFactor D hA hH hB ω' S e wt φ v (g * k) =
          kpSeparationFactor D hA hH hB ω' S e wt φ v g := by
    intro v
    by_cases hv : v ∈ S
    · rcases v with v' | w'
      · obtain ⟨N, hNo, hN1, hN⟩ := hlev v' hv
        exact ⟨N, hNo, hN1, fun h => (h hv).elim, fun g k hk _ => hN g k hk⟩
      · obtain ⟨U, hUo, hU1, hU⟩ := exists_isOpen_eq_one_of_right_eq_one D hπ (.inr w')
        refine ⟨U, hUo, hU1, fun h => (h hv).elim, fun g k hk hk1 => ?_⟩
        rw [hU k hk (hk1 w' rfl), mul_one]
    · exact ⟨L v, hLo v hv, (L v).one_mem, fun _ => rfl,
        fun g k hk _ => kpSeparationFactor_mul_liftedLevel hS hlam hv g hk⟩
  choose N hNo hN1 hNL hinv using hlev'
  have hNL' : ∀ᶠ v in cofinite, (L v : Set (E v)) ⊆ N v := by
    refine eventually_cofinite.mpr (S.finite_toSet.subset fun v hv => ?_)
    by_contra hvS
    exact hv (hNL v hvS).ge
  have hlevel := IsGenuineLocalFactors.hasFiniteLevel_restrictedTensor D hOpen hF N hNo hN1 hNL' hinv
  have hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D :=
    kpAdelicLocalProduct_le_kpAdelicTorusPreimage D H hH.1
  refine ⟨continuous_of_archimedeanSmooth_of_hasFiniteLevel
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ) hsmooth hlevel,
    hsmooth, hlevel, fun m g => ?_, fun h X g => ?_⟩
  · exact IsGenuineLocalFactors.restrictedTensor_kpAdelicLocalProduct_mul D H hB ω' hF hT hωc
      (kpSeparationFactor_mul_left hS hlam hw) m g
  · exact IsGenuineLocalFactors.restrictedTensor_unipotentLift_mul D hA hF
      (kpSeparationFactor_unipotent_mul hS hlam hw) _ h X g

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- **The separating vector is a pure tensor spherical outside `S`.** -/
theorem isKPSphericalPureTensorOutside_restrictedTensor_kpSeparationFactor
    (hS : ∀ v ∉ S, v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hlam : ∀ v ∉ S, ∀ m : H v, (m : E v) ∈ L v → kpLocalSphericalCharacter D H hB ω' v m = 1)
    (hw : ∀ v ∈ S, ∀ u ∈ upperUnipotent r (F v),
      (q v (wt v))⁻¹ * u * q v (wt v) ∈ lowerUnipotent r (F v))
    {ε : A →* ℂˣ}
    (hω : ∀ (a : A) (h : kpAdelicLocalProduct D H), (h : D.cocycle.Extension) = inl D.cocycle a →
      ω' h = ε a) :
    IsKPSphericalPureTensorOutside D S
      (D.restrictedTensor (kpSeparationFactor D hA hH hB ω' S e wt φ)) := by
  have hF := isGenuineLocalFactors_kpSeparationFactor (hA := hA) (hH := hH) (e := e) (φ := φ) hS hlam hw hω
  refine ⟨⟨kpSeparationFactor D hA hH hB ω' S e wt φ,
    fun v hv k hk => kpSeparationFactor_liftedLevel hS hlam hv hk,
    hF.restrictedTensor_coverMap⟩, fun y hy g => ?_⟩
  exact IsGenuineLocalFactors.restrictedTensor_mul_mem_liftedLevelAway
    D hF _
    (fun v hv g k hk => kpSeparationFactor_mul_liftedLevel hS hlam hv g hk) y hy g

end Global

end Langlands.KazhdanPatterson
