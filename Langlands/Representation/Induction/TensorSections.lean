import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Tactic.Group
import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RepresentationTheory.Basic

/-! # Finite sums of tensor products of covariant functions

For finitely many groups `G v` with subgroups `P v` and `J v` such that each double coset space
`P v \ G v / J v` is finite, a function `Ψ` on `∏ v, G v` with values in `(⨂ v, X v) ⊗ Y` that is
covariant in each variable for representations `σ v` of `P v` acting on the factor `X v`, and
right invariant under `J v` in each variable `v`, is a finite sum `∑ k, (⨂ v, f k v (y v)) ⊗ q k` of tensor
products of functions `f k v` that are covariant for `σ v` and right invariant under `J v`. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Induction.TensorSections

universe uι uG uX uY

section Slots

variable {𝕜 : Type*} [Field 𝕜] {ι : Type uι} [DecidableEq ι]
  {X : ι → Type uX} [∀ v, AddCommGroup (X v)] [∀ v, Module 𝕜 (X v)]
  {Y : Type uY} [AddCommGroup Y] [Module 𝕜 Y]

/-- The endomorphism of `⨂ w, X w` acting by `a` on the factor `v` and trivially on the
other factors. -/
def slot (v : ι) (a : X v →ₗ[𝕜] X v) : (⨂[𝕜] w, X w) →ₗ[𝕜] ⨂[𝕜] w, X w :=
  PiTensorProduct.map (Function.update (fun w => (LinearMap.id : X w →ₗ[𝕜] X w)) v a)

theorem slot_tprod (v : ι) (a : X v →ₗ[𝕜] X v) (x : ∀ w, X w) :
    slot v a (PiTensorProduct.tprod 𝕜 x) =
      PiTensorProduct.tprod 𝕜 (Function.update x v (a (x v))) := by
  rw [slot, PiTensorProduct.map_tprod]
  congr 1
  funext w
  by_cases hw : w = v
  · subst hw
    simp
  · simp [Function.update_of_ne hw]

theorem slot_smul (v : ι) (c : 𝕜) (a : X v →ₗ[𝕜] X v) : slot v (c • a) = c • slot v a := by
  unfold slot
  exact PiTensorProduct.map_update_smul _ v c a

/-- The factor `v` of `(⨂ w, X w) ⊗ Y` moved to the front. -/
def splitAt (v : ι) :
    (⨂[𝕜] w, X w) ⊗[𝕜] Y ≃ₗ[𝕜]
      X v ⊗[𝕜] ((⨂[𝕜] w : ({v}ᶜ : Set ι), X w) ⊗[𝕜] Y) :=
  (TensorProduct.congr (PiTensorProduct.equivPiTensorComplSingletonTensor 𝕜 X v)
      (LinearEquiv.refl 𝕜 Y)).trans
    ((TensorProduct.congr (TensorProduct.comm 𝕜 _ (X v)) (LinearEquiv.refl 𝕜 Y)).trans
      (TensorProduct.assoc 𝕜 (X v) _ Y))

theorem splitAt_tprod_tmul (v : ι) (x : ∀ w, X w) (y : Y) :
    splitAt (𝕜 := 𝕜) v (PiTensorProduct.tprod 𝕜 x ⊗ₜ[𝕜] y) =
      x v ⊗ₜ[𝕜] ((PiTensorProduct.tprod 𝕜 fun w : ({v}ᶜ : Set ι) => x w) ⊗ₜ[𝕜] y) := by
  simp only [splitAt, LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    PiTensorProduct.equivPiTensorComplSingletonTensor_tprod, TensorProduct.comm_tmul,
    TensorProduct.assoc_tmul]
  rfl

theorem splitAt_slot (v : ι) (a : X v →ₗ[𝕜] X v) (t : (⨂[𝕜] w, X w) ⊗[𝕜] Y) :
    splitAt v ((slot v a).rTensor Y t) = a.rTensor _ (splitAt v t) := by
  induction t using TensorProduct.inductionOn with
  | tmul z y =>
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      simp only [← TensorProduct.smul_tmul', map_smul, LinearMap.rTensor_tmul, slot_tprod,
        splitAt_tprod_tmul, Function.update_self]
      congr 3
      refine congrArg (PiTensorProduct.tprod 𝕜) (funext fun w => ?_)
      exact Function.update_of_ne w.2 _ _
    | add z z' hz hz' =>
      rw [TensorProduct.add_tmul, map_add, map_add, hz, hz', map_add, map_add]
  | add t t' ht ht' => rw [map_add, map_add, ht, ht', map_add, map_add]

theorem basisCoordinate_rTensor {L M I : Type*} [AddCommGroup L] [Module 𝕜 L]
    [AddCommGroup M] [Module 𝕜 M] [DecidableEq I] (b : Module.Basis I 𝕜 M)
    (A : L →ₗ[𝕜] L) (i : I) (z : L ⊗[𝕜] M) :
    TensorProduct.equivFinsuppOfBasisRight b (A.rTensor M z) i =
      A (TensorProduct.equivFinsuppOfBasisRight b z i) := by
  let c : L ⊗[𝕜] M →ₗ[𝕜] L :=
    (Finsupp.lapply i).comp (TensorProduct.equivFinsuppOfBasisRight b).toLinearMap
  have h : c.comp (A.rTensor M) = A.comp c := by
    apply TensorProduct.ext'
    intro x m
    change TensorProduct.equivFinsuppOfBasisRight b (A.rTensor M (x ⊗ₜ[𝕜] m)) i =
      A (TensorProduct.equivFinsuppOfBasisRight b (x ⊗ₜ[𝕜] m) i)
    rw [LinearMap.rTensor_tmul, TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply,
      TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply, map_smul]
  exact LinearMap.congr_fun h z

/-- If `u` is fixed by the factor-`v` action of every element of `𝓕` and `π` fixes every
vector fixed by `𝓕`, then `u` is fixed by the factor-`v` action of `π`. -/
theorem rTensor_slot_eq_self (v : ι) (𝓕 : Set (X v →ₗ[𝕜] X v)) (π : X v →ₗ[𝕜] X v)
    (hπ : ∀ x, (∀ a ∈ 𝓕, a x = x) → π x = x)
    (u : (⨂[𝕜] w, X w) ⊗[𝕜] Y) (hu : ∀ a ∈ 𝓕, (slot v a).rTensor Y u = u) :
    (slot v π).rTensor Y u = u := by
  classical
  let T := (⨂[𝕜] w : ({v}ᶜ : Set ι), X w) ⊗[𝕜] Y
  let b := Module.Free.chooseBasis 𝕜 T
  let C := TensorProduct.equivFinsuppOfBasisRight (M := X v) b
  let e := splitAt (𝕜 := 𝕜) (X := X) (Y := Y) v
  have hz (a : X v →ₗ[𝕜] X v) (ha : a ∈ 𝓕) : a.rTensor T (e u) = e u := by
    rw [← splitAt_slot, hu a ha]
  have hc (i : Module.Free.ChooseBasisIndex 𝕜 T) : π (C (e u) i) = C (e u) i :=
    hπ _ fun a ha => by rw [← basisCoordinate_rTensor, hz a ha]
  apply e.injective
  change e ((slot v π).rTensor Y u) = e u
  rw [splitAt_slot]
  apply C.injective
  ext i
  rw [basisCoordinate_rTensor, hc]

/-- Apply `π v` on each factor `v ∈ B` and the identity on the other factors. -/
def mapOn (π : ∀ v, X v →ₗ[𝕜] X v) (B : Finset ι) : (⨂[𝕜] w, X w) →ₗ[𝕜] ⨂[𝕜] w, X w :=
  PiTensorProduct.map fun v => if v ∈ B then π v else LinearMap.id

theorem mapOn_insert (π : ∀ v, X v →ₗ[𝕜] X v) {a : ι} {B : Finset ι} (ha : a ∉ B) :
    mapOn π (insert a B) = mapOn π B ∘ₗ slot a (π a) := by
  rw [mapOn, mapOn, slot, ← PiTensorProduct.map_comp]
  congr 1
  funext v
  by_cases hv : v = a
  · subst hv
    simp [ha]
  · simp [hv]

theorem rTensor_mapOn_eq_self (π : ∀ v, X v →ₗ[𝕜] X v) (u : (⨂[𝕜] w, X w) ⊗[𝕜] Y)
    (hu : ∀ v, (slot v (π v)).rTensor Y u = u) (B : Finset ι) :
    (mapOn π B).rTensor Y u = u := by
  induction B using Finset.induction_on with
  | empty =>
    have h : mapOn π (∅ : Finset ι) = LinearMap.id := by
      rw [mapOn]
      simp only [Finset.notMem_empty, ite_false]
      exact PiTensorProduct.map_id
    rw [h, LinearMap.rTensor_id, LinearMap.id_apply]
  | insert a B ha ih =>
    rw [mapOn_insert π ha, LinearMap.rTensor_comp, LinearMap.comp_apply, hu a, ih]

omit [DecidableEq ι] in
/-- Every element of `(⨂ w, X w) ⊗ Y` is a finite sum of products of pure tensors. -/
theorem exists_sum_tprod_tmul [Fintype ι] (u : (⨂[𝕜] w, X w) ⊗[𝕜] Y) :
    ∃ (d : ℕ) (x : Fin d → ∀ v, X v) (q : Fin d → Y),
      u = ∑ m, PiTensorProduct.tprod 𝕜 (x m) ⊗ₜ[𝕜] q m := by
  induction u using TensorProduct.inductionOn with
  | tmul z y =>
    induction z using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      refine ⟨1, fun _ => x, fun _ => c • y, ?_⟩
      rw [Fin.sum_univ_one, TensorProduct.smul_tmul]
    | add z z' hz hz' =>
      obtain ⟨d, x, q, h⟩ := hz
      obtain ⟨d', x', q', h'⟩ := hz'
      refine ⟨d + d', Fin.append x x', Fin.append q q', ?_⟩
      rw [TensorProduct.add_tmul, h, h', Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | add u u' hu hu' =>
    obtain ⟨d, x, q, h⟩ := hu
    obtain ⟨d', x', q', h'⟩ := hu'
    refine ⟨d + d', Fin.append x x', Fin.append q q', ?_⟩
    rw [h, h', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

/-- A vector fixed, on each factor `v`, by the actions of a set `𝓕 v` of endomorphisms of
`X v` is a finite sum of products of pure tensors whose factors are fixed by `𝓕 v`. -/
theorem exists_sum_tprod_tmul_of_slot_fixed [Fintype ι] (𝓕 : ∀ v, Set (X v →ₗ[𝕜] X v))
    (u : (⨂[𝕜] w, X w) ⊗[𝕜] Y) (hu : ∀ v, ∀ a ∈ 𝓕 v, (slot v a).rTensor Y u = u) :
    ∃ (d : ℕ) (w : Fin d → ∀ v, X v) (q : Fin d → Y),
      (∀ m v, ∀ a ∈ 𝓕 v, a (w m v) = w m v) ∧
      u = ∑ m, PiTensorProduct.tprod 𝕜 (w m) ⊗ₜ[𝕜] q m := by
  classical
  let A (v : ι) : Submodule 𝕜 (X v) :=
    { carrier := {x | ∀ a ∈ 𝓕 v, a x = x}
      add_mem' := fun {x y} hx hy a ha => by rw [map_add, hx a ha, hy a ha]
      zero_mem' := fun a _ => map_zero a
      smul_mem' := fun c x hx a ha => by rw [map_smul, hx a ha] }
  have hinv (v : ι) : ∃ g : X v →ₗ[𝕜] A v, g ∘ₗ (A v).subtype = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective _ (A v).ker_subtype
  choose g hg using hinv
  let π (v : ι) : X v →ₗ[𝕜] X v := (A v).subtype ∘ₗ g v
  have hπ (v : ι) (x : X v) (hx : ∀ a ∈ 𝓕 v, a x = x) : π v x = x :=
    congrArg Subtype.val (LinearMap.congr_fun (hg v) ⟨x, hx⟩)
  have hslot (v : ι) : (slot v (π v)).rTensor Y u = u :=
    rTensor_slot_eq_self v (𝓕 v) (π v) (hπ v) u (hu v)
  have hall := rTensor_mapOn_eq_self π u hslot Finset.univ
  have hmap : mapOn π Finset.univ = PiTensorProduct.map π := by
    simp [mapOn]
  obtain ⟨d, x, q, hx⟩ := exists_sum_tprod_tmul u
  refine ⟨d, fun m v => π v (x m v), q, fun m v a ha => (g v (x m v)).property a ha, ?_⟩
  calc u = (mapOn π Finset.univ).rTensor Y u := hall.symm
    _ = _ := by
      rw [hmap, hx, map_sum]
      simp only [LinearMap.rTensor_tmul, PiTensorProduct.map_tprod]

end Slots

section DoubleCoset

variable {𝕜 : Type*} [Field 𝕜] {G : Type uG} [Group G] (P J : Subgroup G)
  {X : Type uX} [AddCommGroup X] [Module 𝕜 X] (σ : Representation 𝕜 P X)

open Classical in
/-- The function equal to `σ p w` at `p r j` (`p ∈ P`, `j ∈ J`) and to `0` off the double
coset `P r J`. -/
def doubleCosetSection (r : G) (w : X) (y : G) : X :=
  if h : ∃ p : P, ∃ j ∈ J, y = p * r * j then σ h.choose w else 0

variable {P J σ}

theorem doubleCosetSection_apply {r : G} {w : X}
    (hw : ∀ q : P, r⁻¹ * q * r ∈ J → σ q w = w) (p : P) {j : G} (hj : j ∈ J) :
    doubleCosetSection P J σ r w (p * r * j) = σ p w := by
  have h : ∃ p' : P, ∃ j' ∈ J, (p : G) * r * j = p' * r * j' := ⟨p, j, hj, rfl⟩
  rw [doubleCosetSection, dite_eq_left h]
  obtain ⟨j', hj', he⟩ := h.choose_spec
  set p' := h.choose
  have hrel : r⁻¹ * ((p'⁻¹ * p : P) : G) * r = j' * j⁻¹ := by
    rw [Subgroup.coe_mul, Subgroup.coe_inv]
    calc r⁻¹ * ((p' : G)⁻¹ * p) * r = r⁻¹ * (p' : G)⁻¹ * (p * r * j) * j⁻¹ := by group
      _ = r⁻¹ * (p' : G)⁻¹ * (p' * r * j') * j⁻¹ := by rw [he]
      _ = j' * j⁻¹ := by group
  have hfix := hw (p'⁻¹ * p) (hrel ▸ J.mul_mem hj' (J.inv_mem hj))
  calc σ p' w = σ p' (σ (p'⁻¹ * p) w) := by rw [hfix]
    _ = σ (p' * (p'⁻¹ * p)) w := by rw [map_mul σ p' (p'⁻¹ * p)]; rfl
    _ = σ p w := by rw [mul_inv_cancel_left]

theorem doubleCosetSection_eq_zero {r : G} {w : X} {y : G}
    (h : ¬ ∃ p : P, ∃ j ∈ J, y = p * r * j) :
    doubleCosetSection P J σ r w y = 0 := by
  rw [doubleCosetSection, dite_eq_right h]

theorem doubleCosetSection_mul_left {r : G} {w : X}
    (hw : ∀ q : P, r⁻¹ * q * r ∈ J → σ q w = w) (q : P) (y : G) :
    doubleCosetSection P J σ r w (q * y) = σ q (doubleCosetSection P J σ r w y) := by
  by_cases h : ∃ p : P, ∃ j ∈ J, y = p * r * j
  · obtain ⟨p, j, hj, rfl⟩ := h
    have he : (q : G) * (p * r * j) = ((q * p : P) : G) * r * j := by
      rw [Subgroup.coe_mul]
      group
    rw [he, doubleCosetSection_apply hw _ hj, doubleCosetSection_apply hw _ hj, map_mul]
    rfl
  · have h' : ¬ ∃ p : P, ∃ j ∈ J, (q : G) * y = p * r * j := by
      rintro ⟨p, j, hj, he⟩
      refine h ⟨q⁻¹ * p, j, hj, ?_⟩
      rw [Subgroup.coe_mul, Subgroup.coe_inv]
      calc y = (q : G)⁻¹ * (q * y) := by group
        _ = (q : G)⁻¹ * (p * r * j) := by rw [he]
        _ = _ := by group
    rw [doubleCosetSection_eq_zero h', doubleCosetSection_eq_zero h, map_zero]

theorem doubleCosetSection_mul_right {r : G} {w : X}
    (hw : ∀ q : P, r⁻¹ * q * r ∈ J → σ q w = w) (y : G) {j₀ : G} (hj₀ : j₀ ∈ J) :
    doubleCosetSection P J σ r w (y * j₀) = doubleCosetSection P J σ r w y := by
  by_cases h : ∃ p : P, ∃ j ∈ J, y = p * r * j
  · obtain ⟨p, j, hj, rfl⟩ := h
    rw [mul_assoc _ j j₀, doubleCosetSection_apply hw _ (J.mul_mem hj hj₀),
      doubleCosetSection_apply hw _ hj]
  · have h' : ¬ ∃ p : P, ∃ j ∈ J, y * j₀ = p * r * j := by
      rintro ⟨p, j, hj, he⟩
      refine h ⟨p, j * j₀⁻¹, J.mul_mem hj (J.inv_mem hj₀), ?_⟩
      calc y = y * j₀ * j₀⁻¹ := by group
        _ = p * r * j * j₀⁻¹ := by rw [he]
        _ = _ := by group
    rw [doubleCosetSection_eq_zero h', doubleCosetSection_eq_zero h]

end DoubleCoset

section Main

variable {𝕜 : Type*} [Field 𝕜] {ι : Type uι} [Fintype ι] [DecidableEq ι]
  {G : ι → Type uG} [∀ v, Group (G v)] (P J : ∀ v, Subgroup (G v))
  {X : ι → Type uX} [∀ v, AddCommGroup (X v)] [∀ v, Module 𝕜 (X v)]
  (σ : ∀ v, Representation 𝕜 (P v) (X v))
  {Y : Type uY} [AddCommGroup Y] [Module 𝕜 Y]

/-- Covariance in each variable separately gives covariance in all variables at once. -/
theorem map_covariant (Ψ : (∀ v, G v) → (⨂[𝕜] v, X v) ⊗[𝕜] Y)
    (hcov : ∀ v (p : P v) (y : ∀ v, G v),
      Ψ (Function.update y v ((p : G v) * y v)) = (slot v (σ v p)).rTensor Y (Ψ y))
    (p : ∀ v, P v) (y : ∀ v, G v) :
    Ψ (fun v => (p v : G v) * y v) =
      (PiTensorProduct.map fun v => σ v (p v)).rTensor Y (Ψ y) := by
  let pB (B : Finset ι) (v : ι) : P v := if v ∈ B then p v else 1
  suffices h : ∀ B : Finset ι, Ψ (fun v => (pB B v : G v) * y v) =
      (PiTensorProduct.map fun v => σ v (pB B v)).rTensor Y (Ψ y) by
    simpa [pB] using h Finset.univ
  intro B
  induction B using Finset.induction_on with
  | empty =>
    have h1 : (fun v => (pB ∅ v : G v) * y v) = y := by
      funext v
      simp [pB]
    have h2 : (PiTensorProduct.map fun v => σ v (pB ∅ v)) = LinearMap.id := by
      simp only [pB, Finset.notMem_empty, ite_false, map_one]
      exact PiTensorProduct.map_id
    rw [h1, h2, LinearMap.rTensor_id, LinearMap.id_apply]
  | insert a B ha ih =>
    let y' : ∀ v, G v := fun v => (pB B v : G v) * y v
    have harg : (fun v => (pB (insert a B) v : G v) * y v) =
        Function.update y' a ((p a : G a) * y' a) := by
      funext v
      by_cases hv : v = a
      · subst hv
        simp [y', pB, ha]
      · simp [y', pB, hv]
    have hmap : slot a (σ a (p a)) ∘ₗ (PiTensorProduct.map fun v => σ v (pB B v)) =
        PiTensorProduct.map fun v => σ v (pB (insert a B) v) := by
      rw [slot, ← PiTensorProduct.map_comp]
      congr 1
      funext v
      by_cases hv : v = a
      · subst hv
        simp only [pB, ha, Finset.mem_insert_self, ite_true, ite_false,
          Function.update_self, map_one]
        exact LinearMap.comp_id _
      · simp [pB, hv]
    rw [harg, hcov, ih, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp, hmap]

/-- Right invariance in each variable separately gives right invariance under the product
of the subgroups. -/
theorem map_right_invariant {Z : Type*} (Ψ : (∀ v, G v) → Z)
    (hinv : ∀ v (j : G v), j ∈ J v → ∀ y, Ψ (Function.update y v (y v * j)) = Ψ y)
    (y j : ∀ v, G v) (hj : ∀ v, j v ∈ J v) :
    Ψ (fun v => y v * j v) = Ψ y := by
  let jB (B : Finset ι) (v : ι) : G v := if v ∈ B then j v else 1
  suffices h : ∀ B : Finset ι, Ψ (fun v => y v * jB B v) = Ψ y by
    simpa [jB] using h Finset.univ
  intro B
  induction B using Finset.induction_on with
  | empty => simp [jB]
  | insert a B ha ih =>
    have harg : (fun v => y v * jB (insert a B) v) =
        Function.update (fun v => y v * jB B v) a ((y a * jB B a) * j a) := by
      funext v
      by_cases hv : v = a
      · subst hv
        simp [jB, ha]
      · simp [jB, hv]
    rw [harg, hinv a (j a) (hj a), ih]

/-- **Expansion in tensor products of covariant functions.** If each double coset space
`P v \ G v / J v` is finite, a function on `∏ v, G v` with values in `(⨂ v, X v) ⊗ Y`, covariant
in each variable for `σ v` acting on the factor `X v` and right invariant under `J v` in each
variable `v`, is a
finite sum of the tensor products `(⨂ v, f k v (y v)) ⊗ q k`, where each `f k v` is covariant for
`σ v` and right invariant under `J v`. -/
theorem exists_sum_tprod_sections
    [∀ v, Finite (DoubleCoset.Quotient (P v : Set (G v)) (J v))]
    (Ψ : (∀ v, G v) → (⨂[𝕜] v, X v) ⊗[𝕜] Y)
    (hcov : ∀ v (p : P v) (y : ∀ v, G v),
      Ψ (Function.update y v ((p : G v) * y v)) = (slot v (σ v p)).rTensor Y (Ψ y))
    (hinv : ∀ v (j : G v), j ∈ J v → ∀ y, Ψ (Function.update y v (y v * j)) = Ψ y) :
    ∃ (d : ℕ) (f : Fin d → ∀ v, G v → X v) (q : Fin d → Y),
      (∀ k v (p : P v) (x : G v), f k v ((p : G v) * x) = σ v p (f k v x)) ∧
      (∀ k v (x j : G v), j ∈ J v → f k v (x * j) = f k v x) ∧
      ∀ y, Ψ y = ∑ k, PiTensorProduct.tprod 𝕜 (fun v => f k v (y v)) ⊗ₜ[𝕜] q k := by
  classical
  let Q (v : ι) := DoubleCoset.Quotient (P v : Set (G v)) (J v)
  let : ∀ v, Fintype (Q v) := fun v => Fintype.ofFinite _
  let rep (x : ∀ v, Q v) (v : ι) : G v := Quotient.out (x v)
  have hfix (x : ∀ v, Q v) : ∀ v, ∀ a ∈ {a | ∃ q : P v, (rep x v)⁻¹ * q * rep x v ∈ J v ∧
      a = σ v q}, (slot v a).rTensor Y (Ψ (rep x)) = Ψ (rep x) := by
    rintro v a ⟨q, hq, rfl⟩
    rw [← hcov]
    have he : Function.update (rep x) v ((q : G v) * rep x v) =
        Function.update (rep x) v (rep x v * ((rep x v)⁻¹ * q * rep x v)) := by
      congr 1
      group
    rw [he, hinv v _ hq]
  choose d w q hw hΨ using fun x => exists_sum_tprod_tmul_of_slot_fixed _ (Ψ (rep x)) (hfix x)
  let κ := Σ x : (∀ v, Q v), Fin (d x)
  let e := Fintype.equivFin κ
  let sec (k : κ) (v : ι) : G v → X v :=
    doubleCosetSection (P v) (J v) (σ v) (rep k.1 v) (w k.1 k.2 v)
  have hsec (k : κ) (v : ι) : ∀ q' : P v, (rep k.1 v)⁻¹ * q' * rep k.1 v ∈ J v →
      σ v q' (w k.1 k.2 v) = w k.1 k.2 v :=
    fun q' hq' => hw k.1 k.2 v _ ⟨q', hq', rfl⟩
  refine ⟨Fintype.card κ, fun k => sec (e.symm k), fun k => q (e.symm k).1 (e.symm k).2,
    fun k v p x => doubleCosetSection_mul_left (hsec _ v) p x,
    fun k v x j hj => doubleCosetSection_mul_right (hsec _ v) x hj, fun y => ?_⟩
  rw [e.symm.sum_comp (fun k : κ => PiTensorProduct.tprod 𝕜 (fun v => sec k v (y v)) ⊗ₜ[𝕜]
    q k.1 k.2), Fintype.sum_sigma]
  let x₀ : ∀ v, Q v := fun v => DoubleCoset.mk (P v) (J v) (y v)
  rw [Finset.sum_eq_single x₀]
  · choose a ha b hb hout using fun v => DoubleCoset.mk_out_eq_mul (P v) (J v) (y v)
    let p (v : ι) : P v := ⟨(a v)⁻¹, (P v).inv_mem (ha v)⟩
    have hy (v : ι) : y v = (p v : G v) * rep x₀ v * (b v)⁻¹ := by
      change y v = (a v)⁻¹ * (DoubleCoset.mk (P v) (J v) (y v)).out * (b v)⁻¹
      rw [hout v]
      group
    have hval (m : Fin (d x₀)) (v : ι) : sec ⟨x₀, m⟩ v (y v) = σ v (p v) (w x₀ m v) :=
      (congrArg (sec ⟨x₀, m⟩ v) (hy v)).trans
        (doubleCosetSection_apply (hsec ⟨x₀, m⟩ v) (p v) ((J v).inv_mem (hb v)))
    symm
    calc ∑ m : Fin (d x₀), PiTensorProduct.tprod 𝕜 (fun v => sec ⟨x₀, m⟩ v (y v)) ⊗ₜ[𝕜] q x₀ m
        = (PiTensorProduct.map fun v => σ v (p v)).rTensor Y
            (∑ m, PiTensorProduct.tprod 𝕜 (w x₀ m) ⊗ₜ[𝕜] q x₀ m) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [LinearMap.rTensor_tmul, PiTensorProduct.map_tprod]
          simp only [hval]
      _ = Ψ (fun v => (p v : G v) * rep x₀ v) := by
          rw [← hΨ x₀, map_covariant P σ Ψ hcov]
      _ = Ψ (fun v => (p v : G v) * rep x₀ v * (b v)⁻¹) :=
          (map_right_invariant J Ψ hinv _ (fun v => (b v)⁻¹) fun v => (J v).inv_mem (hb v)).symm
      _ = Ψ y := congrArg Ψ (funext fun v => (hy v).symm)
  · intro x _ hx
    obtain ⟨v, hv⟩ : ∃ v, x v ≠ x₀ v := by
      by_contra h
      push Not at h
      exact hx (funext h)
    refine Finset.sum_eq_zero fun m _ => ?_
    have hzero : sec ⟨x, m⟩ v (y v) = 0 := by
      apply doubleCosetSection_eq_zero
      rintro ⟨p, j, hj, he⟩
      apply hv
      calc x v = DoubleCoset.mk (P v) (J v) (rep x v) := (DoubleCoset.out_eq' (x v)).symm
        _ = x₀ v := DoubleCoset.eq.mpr ⟨p, p.property, j, hj, he⟩
    rw [MultilinearMap.map_coord_zero _ v hzero, TensorProduct.zero_tmul]
  · intro h
    exact absurd (Finset.mem_univ x₀) h

end Main

end Langlands.Induction.TensorSections
