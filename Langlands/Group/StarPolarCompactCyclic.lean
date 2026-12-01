import Langlands.Group.StarPolarIwasawa
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Compact cyclic vectors in Kronecker tests of star-closed polar groups -/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix Module
open scoped ComplexOrder

namespace Langlands.Group.StarPolarCyclic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every nonzero subspace of a Kronecker test space stable under `S` contains a nonzero vector `v`
such that `testOp d g v`, for `g ∈ S`, lies in the span of the vectors `testOp d k v` with `k`
a unitary element of `S`. -/
def CyclicClaim (S : Set (Matrix ι ι ℂ)) : Prop :=
  ∀ (d : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ (Fin d → ι ⊕ ι))), W ≠ ⊥ →
    (∀ g ∈ S, ∀ w ∈ W, testOp d g w ∈ W) →
    ∃ v ∈ W, v ≠ 0 ∧ ∀ g ∈ S,
      testOp d g v ∈ Submodule.span ℂ
        ((fun k => testOp d k v) '' (S ∩ (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))))

theorem testOp_mul_apply (d : ℕ) (X Y : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (Fin d → ι ⊕ ι)) :
    testOp d (X * Y) v = testOp d X (testOp d Y v) := by
  rw [testOp_mul]
  rfl

/-- The cyclic claim transfers along conjugation by a unitary matrix. -/
theorem cyclicClaim_of_conj {S : Set (Matrix ι ι ℂ)} {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (h : CyclicClaim (IsStarPolar.conjSet U S)) : CyclicClaim S := by
  intro d W hW0 hW
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hT1 : ∀ v, testOp d U (testOp d (star U) v) = v := by
    intro v
    rw [← testOp_mul_apply, h1, testOp_one]
    rfl
  let W' := W.map (testOp d (star U)).toLinearMap
  have hW'0 : W' ≠ ⊥ := by
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW0
    intro hbot
    have hm : testOp d (star U) w ∈ W' := Submodule.mem_map_of_mem hw
    rw [hbot, Submodule.mem_bot] at hm
    apply hw0
    rw [← hT1 w, hm, map_zero]
  have hW' : ∀ x ∈ IsStarPolar.conjSet U S, ∀ w ∈ W', testOp d x w ∈ W' := by
    rintro x hx _ ⟨w, hw, rfl⟩
    refine ⟨testOp d (U * x * star U) w, hW _ hx w hw, ?_⟩
    change testOp d (star U) (testOp d (U * x * star U) w) = testOp d x (testOp d (star U) w)
    rw [← testOp_mul_apply, ← testOp_mul_apply]
    congr 2
    calc star U * (U * x * star U) = (star U * U) * x * star U := by noncomm_ring
      _ = x * star U := by rw [h2, one_mul]
  obtain ⟨v', hv'W, hv'0, hv'⟩ := h d W' hW'0 hW'
  obtain ⟨v, hvW, rfl⟩ := hv'W
  refine ⟨v, hvW, fun hv => hv'0 (by simp [hv]), fun g hg => ?_⟩
  have hx : star U * g * U ∈ IsStarPolar.conjSet U S := by
    change U * (star U * g * U) * star U ∈ S
    have he : U * (star U * g * U) * star U = (U * star U) * g * (U * star U) := by noncomm_ring
    rw [he, h1, one_mul, mul_one]
    exact hg
  have hmem := hv' _ hx
  have hgv : testOp d g v =
      testOp d U (testOp d (star U * g * U) (testOp d (star U) v)) := by
    rw [← testOp_mul_apply, ← testOp_mul_apply]
    congr 2
    calc g = (U * star U) * g * (U * star U) := by rw [h1, one_mul, mul_one]
      _ = U * (star U * g * U) * star U := by noncomm_ring
  rw [hgv]
  have hmap := Submodule.mem_map_of_mem (f := (testOp d U).toLinearMap) hmem
  rw [Submodule.map_span, ← Set.image_comp] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨k, ⟨hkS, hkU⟩, rfl⟩
  refine ⟨U * k * star U, ⟨hkS, ?_⟩, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hU hkU) (Unitary.star_mem hU)
  · change testOp d (U * k * star U) v = testOp d U (testOp d k (testOp d (star U) v))
    rw [← testOp_mul_apply, ← testOp_mul_apply, mul_assoc]

/-- The vectors of a coordinate space supported on the coordinates of weight `μ`. -/
def weightSpace {κ : Type*} (f : κ → ℝ) (μ : ℝ) : Submodule ℂ (EuclideanSpace ℂ κ) where
  carrier := {v | ∀ I, f I ≠ μ → v I = 0}
  add_mem' {a b} ha hb I hI := by rw [PiLp.add_apply, ha I hI, hb I hI, add_zero]
  zero_mem' I _ := rfl
  smul_mem' c {a} ha I hI := by rw [PiLp.smul_apply, ha I hI, smul_zero]

theorem testMatrix_commute_diagonal {w : ι → ℝ} {x : Matrix ι ι ℂ}
    (hx : Commute x (diagonal fun i => (w i : ℂ))) (d : ℕ) :
    testMatrix d x * diagonal (fun I : Fin d → ι ⊕ ι => (wordWeight w I : ℂ)) =
      diagonal (fun I : Fin d → ι ⊕ ι => (wordWeight w I : ℂ)) * testMatrix d x := by
  rw [← testMatrix_diagonal, ← testMatrix_mul, ← testMatrix_mul, hx.eq]

/-- **The diagonal step.** If a star-closed polar group `S` contains a positive real diagonal
matrix `D`, the cyclic claim for the elements of `S` commuting with `D` implies the cyclic claim
for `S`. -/
theorem cyclicClaim_of_diagonal {S : Set (Matrix ι ι ℂ)} (hS : IsStarPolar S) {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hD : (diagonal fun i => (w i : ℂ)) ∈ S)
    (hL : CyclicClaim (S ∩ {x | Commute x (diagonal fun i => (w i : ℂ))})) :
    CyclicClaim S := by
  intro d W hW0 hW
  set D : Matrix ι ι ℂ := diagonal fun i => (w i : ℂ) with hDdef
  let f : (Fin d → ι ⊕ ι) → ℝ := fun I => wordWeight w I
  have hWD : ∀ v ∈ W, Matrix.toEuclideanCLM (n := Fin d → ι ⊕ ι) (𝕜 := ℂ)
      (diagonal fun I => (f I : ℂ)) v ∈ W := by
    intro v hv
    have h := hW D hD v hv
    rwa [testOp, hDdef, testMatrix_diagonal] at h
  obtain ⟨μ, hμ, u, huW, hu0, huμ⟩ := exists_top_weight f W hW0 hWD
  let Wt := W ⊓ weightSpace f μ
  have hWt0 : Wt ≠ ⊥ := by
    intro hbot
    have hm : u ∈ Wt := ⟨huW, huμ⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact hu0 hm
  have hWt : ∀ x ∈ S ∩ {x | Commute x D}, ∀ v ∈ Wt, testOp d x v ∈ Wt := by
    rintro x ⟨hxS, hxD⟩ v ⟨hvW, hvμ⟩
    exact ⟨hW x hxS v hvW, fun I hI =>
      commute_preserves_weight f (testMatrix_commute_diagonal hxD d) μ hvμ I hI⟩
  obtain ⟨v, ⟨hvW, hvμ⟩, hv0, hv⟩ := hL d Wt hWt0 hWt
  refine ⟨v, hvW, hv0, fun g hg => ?_⟩
  obtain ⟨k, ⟨hkS, hkU⟩, b, hbS, hup, rfl⟩ := exists_unitary_mul_upper hS hw hD hg
  have hLS : leviPart w b ∈ S := leviPart_mem hS hw hD hbS hup
  have hu : IsUnit (leviPart w b) := hS.isUnit hLS
  set n := (leviPart w b)⁻¹ * b with hn
  have hnS : n ∈ S := hS.mul_mem (hS.inv_mem hLS) hbS
  have hb : b = leviPart w b * n := by
    rw [hn, ← mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hu), one_mul]
  have hnv : testOp d n v = v :=
    unitriangular_fixes_top f (testMatrix_isWeightUnitriangular hw
      (isWeightUnitriangular_inv_leviPart_mul hu hup) d) W (hW n hnS) μ hμ hvW hvμ
  have hLv := hv _ ⟨hLS, leviPart_commute w b⟩
  have hkb' : k * b = k * leviPart w b * n := by rw [mul_assoc, ← hb]
  have hkb : testOp d (k * b) v = testOp d k (testOp d (leviPart w b) v) := by
    rw [hkb', testOp_mul_apply, hnv, testOp_mul_apply]
  rw [hkb]
  have hmap := Submodule.mem_map_of_mem (f := (testOp d k).toLinearMap) hLv
  rw [Submodule.map_span, ← Set.image_comp] at hmap
  refine Submodule.span_mono ?_ hmap
  rintro _ ⟨k', ⟨⟨hk'S, _⟩, hk'U⟩, rfl⟩
  refine ⟨k * k', ⟨hS.mul_mem hkS hk'S, Submonoid.mul_mem _ hkU hk'U⟩, ?_⟩
  exact testOp_mul_apply d k k' v

/-- **The terminal step.** If every positive definite element of a star-closed polar group `S`
commutes with all of `S`, the cyclic claim holds for `S`: positive definite elements act by scalars
on a minimal nonzero stable subspace. -/
theorem cyclicClaim_of_central {S : Set (Matrix ι ι ℂ)} (hS : IsStarPolar S)
    (hc : ∀ p ∈ S, p.PosDef → ∀ s ∈ S, Commute p s) : CyclicClaim S := by
  classical
  intro d W hW0 hW
  let P : ℕ → Prop := fun m => ∃ W' : Submodule ℂ (EuclideanSpace ℂ (Fin d → ι ⊕ ι)),
    W' ≤ W ∧ W' ≠ ⊥ ∧ (∀ g ∈ S, ∀ w ∈ W', testOp d g w ∈ W') ∧ finrank ℂ W' = m
  have hP : ∃ m, P m := ⟨_, W, le_rfl, hW0, hW, rfl⟩
  obtain ⟨W', hW'W, hW'0, hW', hfin⟩ := Nat.find_spec hP
  have hmin : ∀ W'' ≤ W', W'' ≠ ⊥ → (∀ g ∈ S, ∀ w ∈ W'', testOp d g w ∈ W'') → W'' = W' := by
    intro W'' hle h0 hinv
    have hm := Nat.find_min' hP ⟨W'', hle.trans hW'W, h0, hinv, rfl⟩
    exact Submodule.eq_of_le_of_finrank_le hle (hfin ▸ hm)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'0
  refine ⟨v, hW'W hv, hv0, fun g hg => ?_⟩
  obtain ⟨k, hkS, hkU, hp⟩ := hS.polar hg
  have hpS : g * star k ∈ S := hS.mul_mem hg (hS.star_mem hkS)
  have hscalar : ∃ c : ℂ, ∀ x ∈ W', testOp d (g * star k) x = c • x := by
    have : Nontrivial W' := Submodule.nontrivial_iff_ne_bot.mpr hW'0
    let F : Module.End ℂ W' := (testOp d (g * star k)).toLinearMap.restrict (hW' _ hpS)
    obtain ⟨c, hcF⟩ := Module.End.exists_eigenvalue F
    obtain ⟨x, hx⟩ := hcF.exists_hasEigenvector
    refine ⟨c, ?_⟩
    let E : Submodule ℂ (EuclideanSpace ℂ (Fin d → ι ⊕ ι)) := W' ⊓
      LinearMap.ker ((testOp d (g * star k)).toLinearMap - c • LinearMap.id)
    have hxE : x.val ∈ E := by
      refine ⟨x.2, ?_⟩
      have hFx := Module.End.mem_eigenspace_iff.mp hx.1
      have hFx' := congrArg Subtype.val hFx
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, sub_eq_zero]
      exact hFx'
    have hE : E = W' := by
      refine hmin E inf_le_left (fun hbot => hx.2 ?_) ?_
      · have hm := hxE
        rw [hbot, Submodule.mem_bot] at hm
        exact Subtype.ext hm
      · rintro g' hg' y ⟨hyW, hyK⟩
        refine ⟨hW' g' hg' y hyW, ?_⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_eq_zero] at hyK ⊢
        change testOp d (g * star k) (testOp d g' y) = c • testOp d g' y
        rw [← testOp_mul_apply, (hc _ hpS hp g' hg').eq, testOp_mul_apply]
        rw [show testOp d (g * star k) y = c • y from hyK, map_smul]
    intro y hy
    rw [← hE] at hy
    have hyK := hy.2
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, sub_eq_zero] at hyK
    exact hyK
  obtain ⟨c, hcW⟩ := hscalar
  have hg' : g = (g * star k) * k := by
    rw [mul_assoc, mem_unitaryGroup_iff'.mp hkU, mul_one]
  rw [hg', testOp_mul_apply, hcW _ (hW' k hkS v hv)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ⟨hkS, hkU⟩, rfl⟩)

/-- The centralizer of a set of matrices, as a complex subspace. -/
def centralizerSpace (S : Set (Matrix ι ι ℂ)) : Submodule ℂ (Matrix ι ι ℂ) :=
  Subalgebra.toSubmodule (Subalgebra.centralizer ℂ S)

theorem mem_centralizerSpace {S : Set (Matrix ι ι ℂ)} {X : Matrix ι ι ℂ} :
    X ∈ centralizerSpace S ↔ ∀ g ∈ S, g * X = X * g :=
  Subalgebra.mem_centralizer_iff ℂ

/-- Conjugation `X ↦ star U * X * U` as a linear map. -/
def conjLinear (U : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := star U * X * U
  map_add' X Y := by noncomm_ring
  map_smul' c X := by simp

theorem conjLinear_injective {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    Function.Injective (conjLinear U) := by
  intro X Y h
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h' : U * (star U * X * U) * star U = U * (star U * Y * U) * star U := by
    change U * conjLinear U X * star U = U * conjLinear U Y * star U
    rw [h]
  calc X = (U * star U) * X * (U * star U) := by rw [h1, one_mul, mul_one]
    _ = U * (star U * X * U) * star U := by noncomm_ring
    _ = U * (star U * Y * U) * star U := h'
    _ = (U * star U) * Y * (U * star U) := by noncomm_ring
    _ = Y := by rw [h1, one_mul, mul_one]

theorem finrank_centralizerSpace_le_conj {S : Set (Matrix ι ι ℂ)} {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    finrank ℂ (centralizerSpace S) ≤ finrank ℂ (centralizerSpace (IsStarPolar.conjSet U S)) := by
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  rw [(Submodule.equivMapOfInjective _ (conjLinear_injective hU) _).finrank_eq]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨X, hX, rfl⟩
  rw [mem_centralizerSpace]
  intro x hx
  have hc := mem_centralizerSpace.mp hX _ hx
  change x * (star U * X * U) = star U * X * U * x
  calc x * (star U * X * U) = (star U * U) * x * (star U * X * U) := by rw [h2, one_mul]
    _ = star U * ((U * x * star U) * X) * U := by noncomm_ring
    _ = star U * (X * (U * x * star U)) * U := by rw [hc]
    _ = star U * X * U * x * (star U * U) := by noncomm_ring
    _ = star U * X * U * x := by rw [h2, mul_one]

/-- **Compact cyclic vectors.** Every star-closed polar group of complex matrices satisfies the
cyclic claim: in every nonzero stable subspace of a Kronecker test space there is a nonzero vector
whose translates under the group lie in the span of its translates under the unitary elements. -/
theorem cyclicClaim (S : Set (Matrix ι ι ℂ)) (hS : IsStarPolar S) : CyclicClaim S := by
  suffices h : ∀ N (S : Set (Matrix ι ι ℂ)), IsStarPolar S →
      finrank ℂ (Matrix ι ι ℂ) - finrank ℂ (centralizerSpace S) = N → CyclicClaim S from
    h _ S hS rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hN
  by_cases hcent : ∀ p ∈ S, p.PosDef → ∀ s ∈ S, Commute p s
  · exact cyclicClaim_of_central hS hcent
  push Not at hcent
  obtain ⟨p, hpS, hp, s, hsS, hps⟩ := hcent
  let U : Matrix ι ι ℂ := hp.isHermitian.eigenvectorUnitary
  have hU : U ∈ unitaryGroup ι ℂ := hp.isHermitian.eigenvectorUnitary.2
  let w : ι → ℝ := hp.isHermitian.eigenvalues
  have hw : ∀ i, 0 < w i := hp.eigenvalues_pos
  set D : Matrix ι ι ℂ := diagonal fun i => (w i : ℂ) with hDdef
  have hspec : p = U * D * star U := by
    have h := hp.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have h1 : U * star U = 1 := mem_unitaryGroup_iff.mp hU
  have h2 : star U * U = 1 := mem_unitaryGroup_iff'.mp hU
  have hS' := hS.conj hU
  have hDS' : D ∈ IsStarPolar.conjSet U S := by
    change U * D * star U ∈ S
    rw [← hspec]
    exact hpS
  have hDH : D.IsHermitian := by
    change Dᴴ = D
    rw [← star_eq_conjTranspose, hDdef, star_diagonal_ofReal]
  let L := IsStarPolar.conjSet U S ∩ {x | Commute x D}
  have hL := hS'.inter_commute hDH
  refine cyclicClaim_of_conj hU (cyclicClaim_of_diagonal hS' hw hDS' (ih _ ?_ L hL rfl))
  -- the centralizer grows strictly
  have hle1 := finrank_centralizerSpace_le_conj (S := S) hU
  have hlt : centralizerSpace (IsStarPolar.conjSet U S) < centralizerSpace L := by
    refine lt_of_le_of_ne (Subalgebra.centralizer_le ℂ _ _ Set.inter_subset_left) fun he => ?_
    have hDL : D ∈ centralizerSpace L := by
      rw [mem_centralizerSpace]
      intro x hx
      exact hx.2.eq
    rw [← he, mem_centralizerSpace] at hDL
    have hs' : star U * s * U ∈ IsStarPolar.conjSet U S := by
      change U * (star U * s * U) * star U ∈ S
      have he' : U * (star U * s * U) * star U = (U * star U) * s * (U * star U) := by
        noncomm_ring
      rw [he', h1, one_mul, mul_one]
      exact hsS
    have hc := hDL _ hs'
    apply hps
    change p * s = s * p
    rw [hspec]
    calc U * D * star U * s = U * (D * (star U * s * U)) * star U := by
          have he1 : U * D * star U * s = U * D * star U * s * (U * star U) := by rw [h1, mul_one]
          rw [he1]
          noncomm_ring
      _ = U * ((star U * s * U) * D) * star U := by rw [hc]
      _ = (U * star U) * s * (U * D * star U) := by noncomm_ring
      _ = s * (U * D * star U) := by rw [h1, one_mul]
  have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
  have hleM := Submodule.finrank_le (centralizerSpace L)
  omega

end Langlands.Group.StarPolarCyclic
