import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceSmooth
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTensorLaws

/-!
# Archimedean smoothness of restricted tensor products on the number field cover

Let `f = D.restrictedTensor F` be the restricted tensor product of local functions `F v` on the
local covers of the number field cover of `GL_r(𝔸_K)`, genuine for one common character. If at
every infinite place `w` and every point `g` the function `y ↦ F_w(g y)` agrees near the identity
with a smooth function `h` on `GL_r(K_∞)` of the `w`-component of `x` whenever `y` lies over that
component, then `f` is smooth in the archimedean directions
(`IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor`).

Near the identity every element `y` of the adelic cover over an archimedean element `x` is the
image of a family `ζ` of local elements lying in a product of small open neighbourhoods of the
identity. At the finite places `ζ_v` lies over the identity, and the neighbourhoods meet the
projection kernel only in the identity, so `ζ_v = 1`; at the infinite places `ζ_w` lies over the
`w`-component of `x`. Hence `f(e y)` is a constant times the product over the infinite places of
the smooth slices of the local factors.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open KTheory NumberField
open NormalizedTwoCocycle.Extension (projection)
open RestrictedProductCocycleData
open Filter _root_.Topology
open scoped RestrictedProduct
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  {χ : A →* ℂˣ} {F : ∀ v, (D.localCocycle v).Extension → ℂ}

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "p" => kpNumberFieldAdelicProjection D

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))

omit [NeZero n] [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- A local homeomorphism is injective on a neighbourhood of the identity: some open
neighbourhood meets the fibre of the identity only in the identity. -/
theorem exists_isOpen_eq_one_of_right_eq_one
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (v : V) :
    ∃ U : Set (E v), IsOpen U ∧ (1 : E v) ∈ U ∧ ∀ k ∈ U, k.right = 1 → k = 1 := by
  obtain ⟨c, h1, hcq⟩ := hπ v 1
  refine ⟨c.source, c.open_source, h1, fun k hk hk1 => c.injOn hk h1 ?_⟩
  rw [← hcq, map_one]
  exact hk1

include hOpen in
/-- **Archimedean smoothness of a restricted tensor product.** If every local factor at an
infinite place has, at every point, a slice which is a smooth function on `GL_r(K_∞)` of the
component at that place, then the restricted tensor product is smooth in the archimedean
directions. -/
theorem IsGenuineLocalFactors.isArchimedeanSmooth_restrictedTensor
    (hF : D.IsGenuineLocalFactors χ F)
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hslice : ∀ (w : NumberField.InfinitePlace K) (g : E (.inr w)),
      ∃ h ∈ ArchimedeanGL.smoothFunctions K r, ∀ᶠ y in 𝓝 (1 : E (.inr w)),
        ∀ x : InfiniteAdelicGL K r,
          projection (D.localCocycle (.inr w)) y =
            Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x →
          F (.inr w) (g * y) = h x) :
    letI := D.adelicTopology; IsArchimedeanSmooth p (D.restrictedTensor F) := by
  let := D.adelicTopology
  intro e
  obtain ⟨ξ, rfl⟩ := D.coverMap_surjective e
  choose h hh hev using fun w => hslice w (ξ (.inr w))
  choose U hUs hUo hU1 using fun w => mem_nhds_iff.mp (hev w)
  choose U' hU'o hU'1 hU'inj using exists_isOpen_eq_one_of_right_eq_one D hπ
  -- the open neighbourhoods of the identity at the places
  let N : ∀ v, Set (E v) := fun v => match v with
    | .inl v' => if IsOpen (D.liftedLevel (.inl v') : Set (E (.inl v'))) then
        (D.liftedLevel (.inl v') : Set (E (.inl v'))) else U' (.inl v')
    | .inr w => U w
  have hNo : ∀ v, IsOpen (N v) := by
    rintro (v' | w)
    · show IsOpen (if _ then _ else _)
      split_ifs with hv
      exacts [hv, hU'o _]
    · exact hUo w
  have hN1 : ∀ v, (1 : E v) ∈ N v := by
    rintro (v' | w)
    · show (1 : E (.inl v')) ∈ (if _ then _ else _)
      split_ifs
      exacts [(D.liftedLevel _).one_mem, hU'1 _]
    · exact hU1 w
  have hNfin : ∀ (v' : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (k : E (.inl v')),
      k ∈ N (.inl v') → k.right = 1 → k = 1 := by
    intro v' k hk hk1
    change k ∈ (if _ then _ else _) at hk
    split_ifs at hk with hv
    · have hl := ((D.mem_liftedLevel_iff _ k).mp hk).1
      exact NormalizedTwoCocycle.Extension.ext hl hk1
    · exact hU'inj _ k hk hk1
  have hinl : ∀ᶠ v : V in cofinite, ∃ v', v = .inl v' := by
    filter_upwards [(Set.finite_range (Sum.inr : NumberField.InfinitePlace K → V)).compl_mem_cofinite]
      with v hv
    rcases v with v' | w
    · exact ⟨v', rfl⟩
    · exact (hv ⟨w, rfl⟩).elim
  have hNinl : ∀ v', IsOpen (D.liftedLevel (.inl v') : Set (E (.inl v'))) →
      N (.inl v') = (D.liftedLevel (.inl v') : Set (E (.inl v'))) := fun v' hv => ite_eq_left hv
  have hNL : ∀ᶠ v in cofinite, (D.liftedLevel v : Set (E v)) ⊆ N v := by
    filter_upwards [hOpen, hinl] with v hv hv'
    obtain ⟨v', rfl⟩ := hv'
    rw [hNinl v' hv]
  let W : Set D.RestrictedLocalCovers := RestrictedProduct.coordinateBox N
  have hW : IsOpen W := RestrictedProduct.isOpen_coordinateBox N hNo hNL
  have hW' : IsOpen (D.coverMap '' W) := (D.coverMap_isOpenQuotientMap hOpen).isOpenMap _ hW
  have h1 : (1 : D.cocycle.Extension) ∈ D.coverMap '' W := ⟨1, fun v => hN1 v, map_one _⟩
  -- the constant factor from the finite places
  let cfin : V → ℂ := fun v => Sum.elim (fun v' => F (.inl v') (ξ (.inl v'))) (fun _ => 1) v
  refine ⟨⟨fun x => (∏ᶠ v, cfin v) * ∏ w, h w x, ?_⟩, ?_⟩
  · exact (ArchimedeanGL.smoothFunctions K r).smul_mem (∏ᶠ v, cfin v)
      (prod_mem_archimedeanSmoothFunctions Finset.univ h fun w _ => hh w)
  filter_upwards [hW'.mem_nhds h1]
  rintro _ ⟨ζ, hζ, rfl⟩ x hx
  rw [← map_mul, hF.restrictedTensor_coverMap]
  let carch : V → ℂ := fun v => Sum.elim (fun _ => 1) (fun w => h w x) v
  have hsplit : ∀ v, F v ((ξ * ζ) v) = cfin v * carch v := by
    rintro (v' | w)
    · have hr : (ζ (.inl v')).right = 1 := by
        rw [← kpAdelicGLEval_projection_coverMap D ζ (.inl v'), hx,
          kpAdelicGLEval_ofInfinite_inl]
      have h1' := hNfin v' _ (hζ (.inl v')) hr
      show F _ ((ξ * ζ) (.inl v')) = F _ (ξ (.inl v')) * 1
      rw [RestrictedProduct.mul_apply, h1', mul_one, mul_one]
    · have hr : projection (D.localCocycle (.inr w)) (ζ (.inr w)) =
          Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) x := by
        rw [← kpAdelicGLEval_ofInfinite_inr, ← hx, kpAdelicGLEval_projection_coverMap]
        rfl
      show F _ ((ξ * ζ) (.inr w)) = 1 * h w x
      rw [RestrictedProduct.mul_apply, one_mul]
      exact hUs w (hζ (.inr w)) x hr
  have hfin1 : Function.HasFiniteMulSupport cfin := by
    refine Set.Finite.subset (hF.hasFiniteMulSupport (ξ * ζ)) ?_
    rintro (v' | w) hv
    · rw [Function.mem_mulSupport] at hv ⊢
      rw [hsplit]
      simpa [carch] using hv
    · exact (hv rfl).elim
  have hfin2 : Function.HasFiniteMulSupport carch := by
    refine Set.Finite.subset (Set.finite_range (Sum.inr : NumberField.InfinitePlace K → V)) ?_
    rintro (v' | w) hv
    · exact (hv rfl).elim
    · exact ⟨w, rfl⟩
  rw [finprod_congr hsplit, finprod_mul_distrib hfin1 hfin2]
  congr 1
  rw [finprod_eq_prod_of_mulSupport_subset carch
    (s := Finset.univ.map Function.Embedding.inr), Finset.prod_map]
  · rfl
  · rintro (v' | w) hv
    · exact (hv rfl).elim
    · simp

end Langlands.KazhdanPatterson
