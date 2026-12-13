import Langlands.Covering.KazhdanPatterson.KPTraceAdelicCentralScalars
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing

/-! # Localizing goodness and descending regular elliptic classes -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Langlands.Global NumberField KTheory Filter IsDedekindDomain JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection)
open GlobalClassFieldTheory.Reciprocity
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace RestrictedProductCocycleData

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {U : ∀ i, Subgroup (G i)}
  {A : Type*} [CommGroup A] (D : RestrictedProductCocycleData U A)

/-- Good elements of a restricted product extension have good representatives at every place. -/
theorem exists_good_local_factor (γ : D.cocycle.Extension)
    (hγ : IsGoodCoverElement (projection D.cocycle) γ) (i : ι) :
    ∃ x : (D.localCocycle i).Extension, x.right = γ.right i ∧
      IsGoodCoverElement (projection (D.localCocycle i)) x := by
  obtain ⟨y, hy, x, he, hx⟩ := D.exists_eq_localCommutant_mul_localEmbedding i γ
  refine ⟨x, hx, ?_⟩
  intro t ht
  have hcomm : Commute (D.localEmbedding i t) γ := by
    apply hγ
    change (D.localEmbedding i t).right * γ.right = γ.right * (D.localEmbedding i t).right
    rw [D.localEmbedding_right]
    apply RestrictedProduct.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp only [RestrictedProduct.mul_apply, RestrictedProduct.mulSingle_eq_same, ← hx]
      exact ht
    · simp [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
  rw [he] at hcomm
  apply Commute.of_map (D.localEmbedding_injective i)
  have heq := hcomm.eq
  rw [← mul_assoc, (D.mem_localCommutant.mp hy) t, mul_assoc, mul_assoc] at heq
  exact mul_left_cancel heq

end RestrictedProductCocycleData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
namespace WeilHilbertSymbol

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker ≤
    Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K, (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1)) (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "P" => kpNumberFieldAdelicProjection D₀
local notation "E" => NormalizedTwoCocycle.Extension (RestrictedProductCocycleData.cocycle D₀)

variable (v : HeightOneSpectrum (𝓞 K))

set_option quotPrecheck false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ

/-- Identify the local factor of the restricted product with the finite twisted cover. -/
def kpTraceTwistedEquiv : ((D₀).localCocycle (.inl v)).Extension ≃* (T).Extension :=
  (kpFinitePlaceCoverEquiv hζ v c hc ρ hJ s hs).trans (kpFinitePlaceTwistedCoverEquiv hζ v c hc ρ).symm

private theorem traceCochain_symm_right {G A : Type} [Group G] [CommGroup A]
    {σ τ : CentralTwoCocycle G A}
    (d : NormalizedTwoCocycle.MapData σ τ (MulEquiv.refl A).toMonoidHom
      (MulEquiv.refl G).toMonoidHom) (x : τ.Extension) :
    ((NormalizedTwoCocycle.MapData.equivOfEquivs (MulEquiv.refl A) (MulEquiv.refl G) d).symm x).right =
      x.right := rfl

theorem kpTraceTwistedEquiv_right (x : ((D₀).localCocycle (.inl v)).Extension) :
    (kpTraceTwistedEquiv hζ c hc ρ hJ s hs v x).right = x.right := by
  unfold kpTraceTwistedEquiv kpFinitePlaceTwistedCoverEquiv
  rw [MulEquiv.trans_apply, traceCochain_symm_right]
  exact kpFinitePlaceCoverEquiv_right hζ v c hc ρ hJ s hs x

set_option maxHeartbeats 1200000 in
theorem exists_good_twisted_of_good (γ : E) (hγ : IsGoodCoverElement P γ)
    {g : GeneralLinear r K} (hp : P γ = AdelicGL.rational K r g) :
    ∃ t : (T).Extension, t.right = baseChange K L r g ∧ IsGoodCoverElement (projection T) t := by
  have hgood : IsGoodCoverElement (projection (D₀).cocycle) γ := by
    intro u hu
    exact hγ u (hu.map (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).toMulEquiv.toMonoidHom)
  obtain ⟨x, hx, hxg⟩ := (D₀).exists_good_local_factor γ hgood (.inl v)
  let e := kpTraceTwistedEquiv hζ c hc ρ hJ s hs v
  have he (z) : (e z).right = z.right := kpTraceTwistedEquiv_right hζ c hc ρ hJ s hs v z
  refine ⟨e x, ?_, ?_⟩
  · have hK := (eventually_adelicTameLinearLevel_eq (K := K) n r).mono
      (fun _ hv => le_of_eq hv.symm)
    rw [kpNumberFieldAdelicProjection_apply,
      ← kpNumberFieldAdelicLinearHomeomorph_diagonal n r hK g] at hp
    have heq := (kpNumberFieldAdelicLinearHomeomorph (K := K) n r).injective hp
    rw [he, hx, heq]
    rfl
  · intro y
    obtain ⟨z, rfl⟩ := e.surjective y
    intro hz
    change Commute (e z).right (e x).right at hz
    rw [he, he] at hz
    exact (hxg z hz).map e

open private kpFinitePlaceHilbertPairing_radical from
  Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots

set_option maxHeartbeats 1200000 in
include hcoeff in
theorem exists_local_power_of_good (hgood : KPGoodRegularSupportStatement) (hr : 0 < r)
    (γ : E) (hγ : IsGoodCoverElement P γ) {g : GeneralLinear r K} (hg : IsRegularSemisimple g)
    (hp : P γ = AdelicGL.rational K r g) :
    ∃ (a : Lˣ) (x : GeneralLinear r L), a ∈ kpTraceCentralScalars Lˣ n r c ∧
      baseChange K L r g = scalar a * x ^ n := by
  obtain ⟨t, ht, ht'⟩ := exists_good_twisted_of_good hζ c hc ρ hJ s hs v γ hγ hp
  have hr' : IsRegularSemisimple t.right := by
    rw [ht]
    change (g.val.map (algebraMap K L)).charpoly.Separable
    rw [Matrix.charpoly_map]
    exact (show g.val.charpoly.Separable from hg).map
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  obtain ⟨z, x, hz, _⟩ := hgood L n (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    (kpFinitePlaceHilbertPairing hζ v) (Or.inr rfl) r hr c (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ) (kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) t hr' ht'
  have hd : ∀ u w : Fin r → Lˣ, T (GeneralLinear.Iwasawa.diagonalUnits u,
      GeneralLinear.Iwasawa.diagonalUnits w) = torusPairing (kpFinitePlaceHilbertPairing hζ v) c u w := by
    intro u w
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact kpFinitePlaceLocalCocycle_diagonal hζ c hc ρ hcoeff v u w
  obtain ⟨a, ha, hb⟩ := (cover_mem_center_iff_scalar_power T (kpFinitePlaceHilbertPairing hζ v)
    c hd hr (kpFinitePlaceHilbertPairing_swap hζ v) n (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (kpFinitePlaceHilbertPairing_radical hζ v) z.val).mp z.property
  refine ⟨a, x, mem_kpTraceCentralScalars.mpr hb, ?_⟩
  change t.right = z.val.right * x ^ n at hz
  rw [← ht, hz, ha]

include hcoeff in
/-- Under the local good regular support theorem, a good lift of a regular
elliptic rational element is a central rational scalar times a rational power. -/
theorem exists_rational_central_mul_pow_of_good (hgood : KPGoodRegularSupportStatement)
    (hr : 0 < r) (σ : RationalGL K r →* E)
    (hσ : ∀ g, P (σ g) = AdelicGL.rational K r g) (g : GeneralLinear r K)
    (hg : IsRegularElliptic g) (hγ : IsGoodCoverElement P (σ g)) :
    ∃ (a : Kˣ) (x : GeneralLinear r K), σ (scalar a) ∈ Subgroup.center E ∧
      σ g = σ (scalar a) * σ x ^ n ∧ g = scalar a * x ^ n ∧ IsRegularElliptic (x ^ n) := by
  apply exists_rational_central_mul_pow_of_eventually hζ c hc ρ hJ s hs hcoeff hr σ hσ g hg
  apply Eventually.of_forall
  intro v
  obtain ⟨a, x, ha, hx⟩ :=
    exists_local_power_of_good hζ c hc ρ hJ s hs hcoeff v hgood hr (σ g) hγ hg.1 (hσ g)
  let f := (finitePlaceCompletionRingEquiv v).toRingHom
  refine ⟨Units.map f.toMonoidHom a, Matrix.GeneralLinearGroup.map f x,
    map_mem_kpTraceCentralScalars _ ha, ?_⟩
  have he : Matrix.GeneralLinearGroup.map f
      (baseChange K (HeightOneSpectrum.adicAbv K v).Completion r g) =
      baseChange K (v.adicCompletion K) r g := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    rw [Matrix.GeneralLinearGroup.map_apply, baseChange_apply_apply, baseChange_apply_apply]
    change finitePlaceCompletionRingEquiv v
      (algebraMap K (HeightOneSpectrum.adicAbv K v).Completion (g.val i j)) = _
    rw [finitePlaceCompletionRingEquiv_toCompletion, NumberField.FinitePlace.embedding_apply]
    rfl
  rw [← he, hx, map_mul, map_pow, Matrix.GeneralLinearGroup.map_scalar]
  rfl

end WeilHilbertSymbol
end Langlands.KazhdanPatterson
