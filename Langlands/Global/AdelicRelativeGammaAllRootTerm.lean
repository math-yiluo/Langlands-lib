import Langlands.Analysis.ConeIntegralAllRootTerm
import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit

/-! # The undisplaced cone in a relative truncation integral

In relative split coordinates the continued integral of the all-root cone
is the contribution that is independent of the truncation displacement.
The remaining exponent maps come from proper intermediate parabolics.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Finset
open scoped Classical

set_option autoImplicit false

namespace Langlands.GroupScheme.ArthurRelative

open RealTorusSpace
open Langlands.Analysis.ConeIntegral
open Langlands.Analysis (IsPolyExpWithin)
open Langlands.Global (polynomialFunctions)

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T}
  (D : RelativeRootReflectionData i) (hν : IsGenericCocharacter i ν)

local notation "Roots" => characterLattice T
local notation "Δ" => simpleRelativeRoots i ν

section Coordinates

variable {J K : Finset (characterLattice T)} (hJK : J ⊆ K)
  (hK : (K : Set (characterLattice T)) ⊆ simpleRelativeRoots i ν)

local notation "Edges" => (K \ J : Finset Roots)
local notation "X" => (Edges → ℝ)
local notation "v" => splitCoordinateVector hG hi ν D J K hK
local notation "a" => coneRootForm hG hi ν D J K hK
local notation "w" => coneWeightForm J K
local notation "W" => weightCoordinates hG hi ν D J K
local notation "hb" => mixed_bijective hG hi D hν hJK hK
local notation "e" => coneEquiv hb Finset.univ
local notation "pr[" I "]" => levelProjection hG hi ν D (I : Set Roots)

include hν in
/-- A negative coordinate direction of the all-root orthant gives a normalized
edge of the positive chamber in `𝔞_J^K`. -/
theorem allRootCone_normalizedEdge (α : Edges) :
    let H := -(v (e (bvec α)))
    (∀ β ∈ J, eval T β H = 0) ∧ pr[K] H = 0 ∧
      ∀ β ∈ K, β ∉ J → eval T β H = if β = α.val then 1 else 0 := by
  intro H
  have hroot := splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK (e (bvec α))
  have hspan := splitCoordinateVector_mem_span hG hi D hJK hK (e (bvec α))
  have hHroot : H ∈ rootAnnihilator T (J : Set Roots) := Submodule.neg_mem _ hroot
  have hHspan : H ∈ corootSubspace D (K : Set Roots) := Submodule.neg_mem _ hspan
  have hzero : pr[K] H = 0 := by
    rw [← levelProjection_eq_projectionOnto hG hi hν D hK,
      Submodule.projectionOnto_apply_of_mem_right _ hHspan]
    rfl
  refine ⟨(mem_rootAnnihilator _ _).mp hHroot, hzero, ?_⟩
  intro β hβK hβJ
  let j : Edges := ⟨β, Finset.mem_sdiff.mpr ⟨hβK, hβJ⟩⟩
  have hm := congrFun (mixed_coneEquiv hb Finset.univ (bvec α)) j
  have hEval : eval T β H = bvec α j := by
    dsimp only [H]
    rw [map_neg]
    change -(a j (e (bvec α))) = _
    simp only [mixed_apply, Finset.mem_univ, ite_true, Pi.neg_apply] at hm
    rw [hm, neg_neg]
  rw [hEval]
  unfold bvec
  have hiff : α = j ↔ β = α.val := ⟨fun h => (congrArg Subtype.val h).symm,
    fun h => Subtype.ext h.symm⟩
  exact if_congr hiff rfl rfl

include hν hJK in
private theorem allRoot_region_iff (Z : V T) (s : X)
    (hs : ∀ α, a α s = eval T α.val (pr[J] Z)) (h : X) :
    h + s ∈ region a w Finset.univ (0 : X) ↔
      ∀ β ∈ (K : Set Roots) \ J, 0 < eval T β (pr[J] (v h + Z)) := by
  have hJ : (J : Set Roots) ⊆ Δ := (Finset.coe_subset.mpr hJK).trans hK
  have hroot (α : Edges) : a α (h + s) = eval T α.val (pr[J] (v h + Z)) := by
    rw [map_add, hs, map_add, levelProjection_eq_self hG hi D hν hJ
      (splitCoordinateVector_mem_rootAnnihilator hG hi D hν hJK hK h), map_add]
    rfl
  simp only [region, Set.mem_ofPred, vertexCoord_apply, Finset.mem_univ, ite_true, mixed_apply, hroot]
  exact ⟨fun h β hβ => h ⟨β, Finset.mem_sdiff.mpr hβ⟩,
    fun h α => h α.val (Finset.mem_sdiff.mp α.property)⟩

/-- In relative split coordinates the all-root term of the bounded `Γ'` integral
is the continued positive-cone integral. Subtracting it leaves exponents
attached to proper intermediate parabolics. -/
def RelativeGammaAllRootTermStatement : Prop :=
  ∀ (lam : V T →ₗ[ℝ] ℂ), (∀ α, lam (v (e (bvec α))) ≠ 0) →
  ∀ (Z : V T) {d : ℕ} {p : X → ℂ}, p ∈ polynomialFunctions X d →
  ∃ (s : X) (P : MvPolynomial Edges ℂ),
    (∀ α, a α s = eval T α.val (pr[J] Z)) ∧
    (∀ c, p (e c - s) = MvPolynomial.eval (fun α => (c α : ℂ)) P) ∧
    (∀ l : V T →ₗ[ℝ] ℂ, (∀ α, 0 < (l (v (e (bvec α)))).re) →
      Integrable (fun h => Complex.exp (l (v h)) * p h *
        (tau hG hi ν D (J : Set Roots) (K : Set Roots) (v h + Z) : ℂ)) ∧
      (∫ h, Complex.exp (l (v h)) * p h * (tau hG hi ν D (J : Set Roots) (K : Set Roots)
        (v h + Z) : ℂ)) =
        Complex.exp (-l (v s)) * allRootConeValue hb volume (l.comp v) P) ∧
    IsPolyExpWithin
      {L | ∃ S : Finset Edges, S ≠ Finset.univ ∧
        L = lam.comp ((pr[(J ∪ S.image Subtype.val : Finset Roots)]).comp (LinearMap.id - pr[K]))}
      ((2 ^ Fintype.card Edges - 1) * (d + 1))
      (fun Y => (∫ h, Complex.exp (lam (v h)) * p h *
        (gammaPrime hG hi ν D J K (v h + Z) Y : ℂ)) -
        Complex.exp (-lam (v s)) * allRootConeValue hb volume (lam.comp v) P)

set_option maxHeartbeats 1300000 in
include hν in
theorem relativeGammaAllRootTerm :
    RelativeGammaAllRootTermStatement hG hi D hν hJK hK := by
  intro lam hlam Z d p hp
  let r : X ≃ₗ[ℝ] X := mixedEquiv hb Finset.univ
  let c : X := fun α => eval T α.val (pr[J] Z)
  let s := r.symm c
  have hs (α : Edges) : a α s = eval T α.val (pr[J] Z) := by
    have h : mixed a w Finset.univ s = c := r.apply_symm_apply c
    simpa only [mixed_apply, Finset.mem_univ, ite_true, c] using congrFun h α
  let p' : X → ℂ := fun h => p (h - s)
  have hp' : p' ∈ polynomialFunctions X d := by
    simpa only [p', sub_eq_add_neg] using Langlands.Analysis.polynomialFunctions_comp_add (-s) hp
  let n := coneNegativeForm J K
  have hn (S : Finset Edges) (α : Edges) : 0 < n (coneEquiv hb S (bvec α)) := by
    have h := coneNegativeForm_neg hG hi D hν hJK hK S α (-(coneEquiv hb S (bvec α)))
      (by rw [map_neg, mixed_coneEquiv, neg_neg])
    rw [map_neg] at h
    exact neg_lt_zero.mp h
  have hcone := coneIntegralAllRootTerm a w hb volume
    (cone_support_bounded hG hi D hν hJK hK) n hn (lam.comp v) hlam hp'
  obtain ⟨P, hP, hpoly⟩ := hcone
  refine ⟨s, P, hs, hP, fun l hl => ?_, ?_⟩
  · let f : X → ℂ := fun h => Complex.exp (-l (v s)) *
      (region a w Finset.univ (0 : X)).indicator (fun u =>
        Complex.exp (l (v u)) * p' u) h
    have hf : Integrable f := by
      have h := (integral_region hb (volume : Measure X) Finset.univ (0 : X) (l.comp v) p' P
        (fun c => by rw [conePoint_univ, zero_add]; exact hP c) hl).1
      exact h.const_mul _
    have hpoint (h : X) : Complex.exp (l (v h)) * p h *
        (tau hG hi ν D (J : Set Roots) (K : Set Roots) (v h + Z) : ℂ) = f (h + s) := by
      have hroot := allRoot_region_iff hG hi D hν hJK hK Z s hs h
      rw [tau_eq hG hi D _ hK]
      by_cases hmem : h + s ∈ region a w Finset.univ (0 : X)
      · rw [ite_eq_left (hroot.mp hmem)]
        simp only [f, Set.indicator_of_mem hmem, p', add_sub_cancel_right,
          Int.cast_one, mul_one, map_add, Complex.exp_add, Complex.exp_neg]
        field_simp
      · rw [ite_eq_right (hmem ∘ hroot.mpr), Int.cast_zero, mul_zero]
        dsimp only [f]
        rw [Set.indicator_of_notMem hmem, mul_zero]
    refine ⟨(hf.comp_add_right s).congr (ae_of_all _ fun h => (hpoint h).symm), ?_⟩
    rw [integral_congr_ae (ae_of_all _ hpoint), integral_add_right_eq_self f (μ := (volume : Measure X)) s,
      ← allRootConeValue_eq_integral hb volume (l.comp v) hP hl (0 : X), ← integral_const_mul]
    rfl
  · have h := (((hpoly.comp_add_const (s - W Z)).comp_linear W).const_mul
      (Complex.exp (-lam (v s))))
    refine (h.mono_exponents ?_).congr fun Y => ?_
    · rintro _ ⟨_, ⟨S, rfl⟩, rfl⟩
      refine ⟨S.val, S.property, LinearMap.ext fun Y => ?_⟩
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
      exact congrArg lam (splitCoordinateVector_conePoint hG hi D hν hJK hK S.val Y)
    · simp only [Function.comp_apply, mul_sub]
      congr 1
      unfold coneIntegral
      rw [← integral_const_mul]
      let f : X → ℂ := fun u => Complex.exp (-lam (v s)) * (Complex.exp (lam (v u)) * p' u *
        gammaProd a w u (W Y + (s - W Z)))
      change (∫ u, f u) = _
      rw [← integral_add_right_eq_self f (μ := (volume : Measure X)) s]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [f, p', add_sub_cancel_right, gammaPrime_add_eq_gammaProd hG hi D hν hJK hK Z s hs u Y,
        map_add, Complex.exp_add, Complex.exp_neg]
      field_simp

include hν in
/-- The difference between two displacement choices has only proper-vertex
exponents, since the continued all-root integral cancels. -/
theorem relativeGammaIntegral_sub_translate (lam : V T →ₗ[ℝ] ℂ)
    (hlam : ∀ α, lam (v (e (bvec α))) ≠ 0) (Z Z' : V T)
    {d : ℕ} {p : X → ℂ} (hp : p ∈ polynomialFunctions X d) :
    let g (Y : V T) := ∫ h, Complex.exp (lam (v h)) * p h *
      (gammaPrime hG hi ν D J K (v h + Z) Y : ℂ)
    let l := (2 ^ Fintype.card Edges - 1) * (d + 1)
    IsPolyExpWithin
      {L | ∃ S : Finset Edges, S ≠ Finset.univ ∧
        L = lam.comp ((pr[(J ∪ S.image Subtype.val : Finset Roots)]).comp (LinearMap.id - pr[K]))}
      (l + l) (fun Y => g (Y + Z') - g Y) := by
  intro g l
  obtain ⟨s, P, _, _, _, h⟩ := relativeGammaAllRootTerm hG hi D hν hJK hK lam hlam Z hp
  have hsum := (h.comp_add_const Z').add (h.const_mul (-1))
  refine hsum.congr fun Y => ?_
  change g (Y + Z') - _ + (-1 : ℂ) * (g Y - _) = _
  ring

end Coordinates

end Langlands.GroupScheme.ArthurRelative
