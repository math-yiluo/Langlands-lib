import Langlands.Representation.FiniteTensorIsotypy
import Langlands.Representation.TensorProduct.MultiplicityCancellation

/-!
# Inserting a factor into a finite tensor product of irreducible representations

This module complements `Langlands.Representation.FiniteTensorIsotypy`. For a finite set `S`, a
point `w ∉ S` and spaces `V j` indexed by `insert w S`, it defines the insertion
`insertTensor u : ⨂_{i ∈ S} V i → ⨂_{j ∈ insert w S} V j`, `y ↦ y ⊗ u`, of a vector `u` of
`V w`, and proves:

* `eq_zero_of_apply_eq_zero`: a joint intertwiner killing one nonzero vector is zero;
* `inf_fixedVectors_le_range_jointEval`: if `W` is the image of joint evaluation, so is its
  subspace of vectors fixed by a set of maps preserving `W` and commuting with the actions;
* `mem_span_comp_insertTensor`: if `W` is the image of joint evaluation for the factors indexed
  by `insert w S`, every joint intertwiner `⨂_{i ∈ S} V i → W` for the factors indexed by `S` is
  a linear combination of maps `y ↦ m (y ⊗ u)` with `m` a joint intertwiner for `insert w S`.

The last result is the linear algebra behind adding one place to the finite set `S` in the
argument of Kazhdan and Patterson (*Metaplectic forms*, §II.2, p. 126).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.TensorIsotypy

open Langlands.RestrictedTensor.CyclicEvaluation Function

universe uk uα uG uV uF

section Fixed

variable {k : Type uk} [Field k] {F : Type uF} [AddCommGroup F] [Module k F]

/-- The vectors of `F` fixed by every map in `Φ`. -/
def fixedVectors (Φ : Set (F →ₗ[k] F)) : Submodule k F where
  carrier := {f | ∀ φ ∈ Φ, φ f = f}
  add_mem' {f g} hf hg φ hφ := by rw [map_add, hf φ hφ, hg φ hφ]
  zero_mem' φ _ := map_zero φ
  smul_mem' c f hf φ hφ := by rw [map_smul, hf φ hφ]

theorem mem_fixedVectors {Φ : Set (F →ₗ[k] F)} {f : F} :
    f ∈ fixedVectors Φ ↔ ∀ φ ∈ Φ, φ f = f :=
  Iff.rfl

/-- **Bilinear forms with values in a line of functionals.** Let `Wh` be a subspace of rank one of
the dual of `V`, and let `B : V × Y → k` be bilinear with `u ↦ B u y` in `Wh` for every `y`. Then
`B u y = ℓ u * L y` for linear forms `ℓ` on `V` and `L` on `Y`. -/
theorem exists_eq_mul_of_flip_mem {V : Type uV} [AddCommGroup V] [Module k V]
    {Y : Type uG} [AddCommGroup Y] [Module k Y] {Wh : Submodule k (Module.Dual k V)}
    (hWh : Module.rank k Wh = 1) (B : V →ₗ[k] Y →ₗ[k] k) (hB : ∀ y, B.flip y ∈ Wh) :
    ∃ (ℓ : Module.Dual k V) (L : Module.Dual k Y), ∀ u y, B u y = ℓ u * L y := by
  have hfin : Module.finrank k Wh = 1 := Module.finrank_eq_of_rank_eq hWh
  have : Module.Free k Wh := Module.Free.of_divisionRing k Wh
  obtain ⟨l₀, hl₀, hspan⟩ := (finrank_eq_one_iff' (K := k) (V := Wh)).mp hfin
  have hl₀' : (l₀ : Module.Dual k V) ≠ 0 := fun h => hl₀ (Subtype.ext h)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, (l₀ : Module.Dual k V) u₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hl₀' (LinearMap.ext h)
  refine ⟨((l₀ : Module.Dual k V) u₀)⁻¹ • (l₀ : Module.Dual k V), B u₀, fun u y => ?_⟩
  obtain ⟨a, ha⟩ := hspan ⟨B.flip y, hB y⟩
  have hy : ∀ u', B u' y = a * (l₀ : Module.Dual k V) u' := fun u' => by
    have h := congrArg (fun l : Wh => (l : Module.Dual k V) u') ha
    simpa only [Submodule.coe_smul, LinearMap.smul_apply, smul_eq_mul, LinearMap.flip_apply]
      using h.symm
  rw [hy u, hy u₀, LinearMap.smul_apply, smul_eq_mul]
  field_simp

end Fixed

section Descent

variable {k : Type uk} [Field k] {ι : Type uα}
  {G : ι → Type uG} [∀ i, Monoid (G i)]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  {ρ : ∀ i, Representation k (G i) (V i)}
  {F : Type uF} [AddCommGroup F] [Module k F]
  {π : ∀ i, Representation k (G i) F}

theorem jointIntertwiners_mono {W W' : Submodule k F} (h : W ≤ W') :
    jointIntertwiners ρ π W ≤ jointIntertwiners ρ π W' :=
  fun _ hT => ⟨fun x => h (hT.1 x), hT.2⟩

/-- Composition with a map `φ` of `F` that preserves `W` and commutes with every `π i`, as an
endomorphism of the joint intertwiners into `W`. -/
def compIntertwiners {W : Submodule k F} (φ : F →ₗ[k] F) (hW : ∀ f ∈ W, φ f ∈ W)
    (hπ : ∀ i (g : G i) f, φ (π i g f) = π i g (φ f)) :
    jointIntertwiners ρ π W →ₗ[k] jointIntertwiners ρ π W where
  toFun T := ⟨φ ∘ₗ (T : (⨂[k] j, V j) →ₗ[k] F), fun x => hW _ (T.2.1 x), fun i g x => by
    simp only [LinearMap.comp_apply, T.2.2 i g x, hπ]⟩
  map_add' T T' := Subtype.ext (LinearMap.comp_add _ _ _)
  map_smul' c T := Subtype.ext (LinearMap.comp_smul _ _ _)

@[simp] theorem compIntertwiners_apply {W : Submodule k F} (φ : F →ₗ[k] F)
    (hW : ∀ f ∈ W, φ f ∈ W) (hπ : ∀ i (g : G i) f, φ (π i g f) = π i g (φ f))
    (T : jointIntertwiners ρ π W) (x : ⨂[k] j, V j) :
    ((compIntertwiners φ hW hπ T : jointIntertwiners ρ π W) : (⨂[k] j, V j) →ₗ[k] F) x =
      φ ((T : (⨂[k] j, V j) →ₗ[k] F) x) :=
  rfl

theorem jointEval_lTensor_compIntertwiners {W : Submodule k F} (φ : F →ₗ[k] F)
    (hW : ∀ f ∈ W, φ f ∈ W) (hπ : ∀ i (g : G i) f, φ (π i g f) = π i g (φ f))
    (z : (⨂[k] j, V j) ⊗[k] jointIntertwiners ρ π W) :
    jointEval ρ π W ((compIntertwiners φ hW hπ).lTensor _ z) = φ (jointEval ρ π W z) := by
  induction z using TensorProduct.inductionOn with
  | tmul y T => simp [jointEval_tmul]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- **A joint intertwiner vanishing at a nonzero vector is zero.** -/
theorem eq_zero_of_apply_eq_zero [Fintype ι] (hπ : Commuting π) [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i))
    {W : Submodule k F} {T : (⨂[k] j, V j) →ₗ[k] F} (hT : T ∈ jointIntertwiners ρ π W)
    {y : ⨂[k] j, V j} (hy : y ≠ 0) (hTy : T y = 0) : T = 0 := by
  have h : y ⊗ₜ[k] (⟨T, hT⟩ : jointIntertwiners ρ π W) = 0 :=
    jointEval_injective hπ hS (by rw [jointEval_tmul, map_zero]; exact hTy)
  by_contra hne
  exact TensorMultiplicity.tmul_ne_zero hy (fun h0 => hne (congrArg Subtype.val h0)) h

/-- **Fixed vectors of an isotypic space.** If `W` is the image of joint evaluation and `Φ` is a
set of maps of `F` preserving `W` and commuting with every `π i`, then the vectors of `W` fixed by
`Φ` are the image of joint evaluation for the intertwiners into this subspace. -/
theorem inf_fixedVectors_le_range_jointEval [Fintype ι] (hπ : Commuting π)
    [∀ i, (ρ i).IsIrreducible]
    (hS : ∀ i, ∀ φ : (ρ i).IntertwiningMap (ρ i),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ i))
    {W : Submodule k F} {Φ : Set (F →ₗ[k] F)} (hΦW : ∀ φ ∈ Φ, ∀ f ∈ W, φ f ∈ W)
    (hΦπ : ∀ φ ∈ Φ, ∀ i (g : G i) f, φ (π i g f) = π i g (φ f))
    (hW : W ≤ LinearMap.range (jointEval ρ π W)) :
    W ⊓ fixedVectors Φ ≤ LinearMap.range (jointEval ρ π (W ⊓ fixedVectors Φ)) := by
  classical
  rintro f ⟨hfW, hfΦ⟩
  obtain ⟨z, rfl⟩ := hW hfW
  let B := Module.Basis.ofVectorSpace k (⨂[k] j, V j)
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := jointIntertwiners ρ π W) B
  have hE : ∀ φ (hφ : φ ∈ Φ) (x : (⨂[k] j, V j) ⊗[k] jointIntertwiners ρ π W) j,
      E ((compIntertwiners φ (hΦW φ hφ) (hΦπ φ hφ)).lTensor _ x) j =
        compIntertwiners φ (hΦW φ hφ) (hΦπ φ hφ) (E x j) := by
    intro φ hφ x j
    induction x using TensorProduct.inductionOn with
    | tmul y T =>
      simp only [LinearMap.lTensor_tmul, E,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul]
    | add a b ha hb =>
      simp only [map_add, Finsupp.add_apply, ha, hb]
  have hfix : ∀ φ (hφ : φ ∈ Φ) j,
      compIntertwiners φ (hΦW φ hφ) (hΦπ φ hφ) (E z j) = E z j := by
    intro φ hφ j
    have hz : (compIntertwiners φ (hΦW φ hφ) (hΦπ φ hφ)).lTensor _ z = z :=
      jointEval_injective hπ hS (by rw [jointEval_lTensor_compIntertwiners]; exact hfΦ φ hφ)
    rw [← hE φ hφ, hz]
  have hmem : ∀ j, ((E z j : jointIntertwiners ρ π W) : (⨂[k] j, V j) →ₗ[k] F) ∈
      jointIntertwiners ρ π (W ⊓ fixedVectors Φ) := by
    intro j
    refine ⟨fun x => ⟨(E z j).2.1 x, fun φ hφ => ?_⟩, (E z j).2.2⟩
    have h := congrArg (fun T : jointIntertwiners ρ π W =>
      (T : (⨂[k] j, V j) →ₗ[k] F) x) (hfix φ hφ j)
    simpa only [compIntertwiners_apply] using h
  refine ⟨∑ j ∈ (E z).support, B j ⊗ₜ ⟨_, hmem j⟩, ?_⟩
  have hz : z = (E z).sum fun j T => B j ⊗ₜ T := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, LinearEquiv.symm_apply_apply]
  conv_rhs => rw [hz]
  simp only [Finsupp.sum, map_sum, jointEval_tmul]

end Descent

section Insertion

variable {k : Type uk} [Field k] {α : Type uα} [DecidableEq α] {S : Finset α} {w : α}
  {V : ↥(insert w S) → Type uV} [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]

/-- A point of `S` as a point of `insert w S`. -/
abbrev insertIncl (w : α) (i : S) : ↥(insert w S) :=
  ⟨i.1, Finset.mem_insert_of_mem i.2⟩

/-- The point `w` of `insert w S`. -/
abbrev insertNew (S : Finset α) (w : α) : ↥(insert w S) :=
  ⟨w, Finset.mem_insert_self w S⟩

/-- The value at a point `j` of `S` of a family indexed by `S`, as a vector of `V j`. -/
def familyAt (x : ∀ i : S, V (insertIncl w i)) (j : ↥(insert w S)) (h : j.1 ∈ S) : V j :=
  x ⟨j.1, h⟩

theorem eq_of_not_mem (j : ↥(insert w S)) (h : j.1 ∉ S) : j.1 = w :=
  (Finset.mem_insert.mp j.2).resolve_right h

/-- A vector `u` of `V w`, as a vector of `V j` for the point `j = w`. -/
def familyNew (u : V (insertNew S w)) (j : ↥(insert w S)) (h : j.1 = w) : V j :=
  (Subtype.ext h.symm : insertNew S w = j) ▸ u

/-- The family on `insert w S` equal to `x` on `S` and to `u` at `w`. -/
def extendFamily (x : ∀ i : S, V (insertIncl w i)) (u : V (insertNew S w)) : ∀ j, V j :=
  fun j => if h : j.1 ∈ S then familyAt x j h else familyNew u j (eq_of_not_mem j h)

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_of_mem (x : ∀ i : S, V (insertIncl w i)) (u : V (insertNew S w))
    (j : ↥(insert w S)) (h : j.1 ∈ S) : extendFamily x u j = familyAt x j h :=
  dite_eq_left h

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_of_not_mem (x : ∀ i : S, V (insertIncl w i)) (u : V (insertNew S w))
    (j : ↥(insert w S)) (h : j.1 ∉ S) :
    extendFamily x u j = familyNew u j (eq_of_not_mem j h) :=
  dite_eq_right h

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_new (hw : w ∉ S) (x : ∀ i : S, V (insertIncl w i))
    (u : V (insertNew S w)) : extendFamily x u (insertNew S w) = u := by
  rw [extendFamily_of_not_mem x u _ hw]
  rfl

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_incl (x : ∀ i : S, V (insertIncl w i)) (u : V (insertNew S w)) (i : S) :
    extendFamily x u (insertIncl w i) = x i := by
  rw [extendFamily_of_mem x u _ i.2]
  rfl

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_update {dS : DecidableEq S}
    {dT : DecidableEq ↥(insert w S)} (x : ∀ i : S, V (insertIncl w i))
    (u : V (insertNew S w)) (i : S) (z : V (insertIncl w i)) :
    extendFamily (update x i z) u = update (extendFamily x u) (insertIncl w i) z := by
  funext j
  by_cases hj : j = insertIncl w i
  · subst hj
    rw [update_self, extendFamily_incl, update_self]
  · rw [update_of_ne hj]
    by_cases h : j.1 ∈ S
    · have hne : (⟨j.1, h⟩ : S) ≠ i := fun h' =>
        hj (Subtype.ext (congrArg (Subtype.val : S → α) h'))
      rw [extendFamily_of_mem _ _ j h, extendFamily_of_mem _ _ j h]
      exact update_of_ne hne _ _
    · rw [extendFamily_of_not_mem _ _ j h, extendFamily_of_not_mem _ _ j h]

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem update_extendFamily_new (hw : w ∉ S) {dT : DecidableEq ↥(insert w S)}
    (x : ∀ i : S, V (insertIncl w i)) (u v : V (insertNew S w)) :
    update (extendFamily x u) (insertNew S w) v = extendFamily x v := by
  funext j
  by_cases hj : j = insertNew S w
  · subst hj
    rw [update_self, extendFamily_new hw]
  · rw [update_of_ne hj]
    have h : j.1 ∈ S := by
      rcases Finset.mem_insert.mp j.2 with h | h
      · exact absurd (Subtype.ext h) hj
      · exact h
    rw [extendFamily_of_mem _ _ j h, extendFamily_of_mem _ _ j h]

omit [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)] in
theorem extendFamily_eq (z : ∀ j, V j) :
    extendFamily (fun i => z (insertIncl w i)) (z (insertNew S w)) = z := by
  funext j
  by_cases h : j.1 ∈ S
  · rw [extendFamily_of_mem _ _ j h]
    rfl
  · rw [extendFamily_of_not_mem _ _ j h]
    have hj : j = insertNew S w := Subtype.ext (eq_of_not_mem j h)
    subst hj
    rfl

/-- The multilinear map `x ↦ ⨂ (x, u)` inserting `u` at `w`. -/
def insertMultilinear (u : V (insertNew S w)) :
    MultilinearMap k (fun i : S => V (insertIncl w i)) (⨂[k] j, V j) where
  toFun x := PiTensorProduct.tprod k (extendFamily x u)
  map_update_add' x i a b := by
    rw [extendFamily_update (dT := inferInstance), extendFamily_update (dT := inferInstance),
      extendFamily_update (dT := inferInstance)]
    exact (PiTensorProduct.tprod k).map_update_add _ _ _ _
  map_update_smul' x i c a := by
    rw [extendFamily_update (dT := inferInstance), extendFamily_update (dT := inferInstance)]
    exact (PiTensorProduct.tprod k).map_update_smul _ _ _ _

/-- The insertion `y ↦ y ⊗ u` of a vector `u` at `w`, from `⨂_{i ∈ S} V i` to
`⨂_{j ∈ insert w S} V j`. -/
def insertTensor (u : V (insertNew S w)) :
    (⨂[k] i : S, V (insertIncl w i)) →ₗ[k] ⨂[k] j, V j :=
  PiTensorProduct.lift (insertMultilinear u)

theorem insertTensor_tprod (u : V (insertNew S w))
    (x : ∀ i : S, V (insertIncl w i)) :
    insertTensor u (PiTensorProduct.tprod k x) = PiTensorProduct.tprod k (extendFamily x u) :=
  PiTensorProduct.lift.tprod x

theorem tprod_eq_insertTensor (z : ∀ j, V j) :
    PiTensorProduct.tprod k z =
      insertTensor (z (insertNew S w)) (PiTensorProduct.tprod k fun i => z (insertIncl w i)) := by
  rw [insertTensor_tprod, extendFamily_eq]

theorem insertTensor_add (hw : w ∉ S) (u u' : V (insertNew S w))
    (y : ⨂[k] i : S, V (insertIncl w i)) :
    insertTensor (u + u') y = insertTensor u y + insertTensor u' y := by
  classical
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have h := (PiTensorProduct.tprod k).map_update_add (extendFamily x u) (insertNew S w) u u'
    rw [update_extendFamily_new hw, update_extendFamily_new hw, update_extendFamily_new hw] at h
    rw [map_smul, map_smul, map_smul, insertTensor_tprod, insertTensor_tprod, insertTensor_tprod,
      h, smul_add]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_add_add_comm]

theorem insertTensor_smul (hw : w ∉ S) (a : k) (u : V (insertNew S w))
    (y : ⨂[k] i : S, V (insertIncl w i)) :
    insertTensor (a • u) y = a • insertTensor u y := by
  classical
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    have h := (PiTensorProduct.tprod k).map_update_smul (extendFamily x u) (insertNew S w) a u
    rw [update_extendFamily_new hw, update_extendFamily_new hw] at h
    rw [map_smul, map_smul, insertTensor_tprod, insertTensor_tprod, h, smul_comm]
  | add a' b ha hb => rw [map_add, map_add, ha, hb, smul_add]

/-- The bilinear map `(u, y) ↦ y ⊗ u`, for `w ∉ S`. -/
def insertBilinear (hw : w ∉ S) :
    V (insertNew S w) →ₗ[k] (⨂[k] i : S, V (insertIncl w i)) →ₗ[k] ⨂[k] j, V j where
  toFun := insertTensor
  map_add' u u' := LinearMap.ext (insertTensor_add hw u u')
  map_smul' a u := LinearMap.ext (insertTensor_smul hw a u)

@[simp] theorem insertBilinear_apply (hw : w ∉ S) (u : V (insertNew S w))
    (y : ⨂[k] i : S, V (insertIncl w i)) : insertBilinear hw u y = insertTensor u y :=
  rfl

variable {G : ↥(insert w S) → Type uG} [∀ j, Monoid (G j)]

theorem insertTensor_slotRep (ρ : ∀ j, Representation k (G j) (V j))
    (u : V (insertNew S w)) (i : S) (g : G (insertIncl w i))
    (y : ⨂[k] i : S, V (insertIncl w i)) :
    insertTensor u (slotRep (fun i : S => ρ (insertIncl w i)) i g y) =
      slotRep ρ (insertIncl w i) g (insertTensor u y) := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, map_smul, map_smul, map_smul, slotRep_tprod, insertTensor_tprod,
      insertTensor_tprod, slotRep_tprod, extendFamily_incl]
    congr 2
    exact extendFamily_update x u i _
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

theorem slotRep_new_insertTensor (hw : w ∉ S) (ρ : ∀ j, Representation k (G j) (V j))
    (u : V (insertNew S w)) (g : G (insertNew S w)) (y : ⨂[k] i : S, V (insertIncl w i)) :
    slotRep ρ (insertNew S w) g (insertTensor u y) =
      insertTensor (ρ (insertNew S w) g u) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, map_smul, map_smul, insertTensor_tprod, insertTensor_tprod, slotRep_tprod,
      extendFamily_new hw, update_extendFamily_new hw]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add]

variable {F : Type uF} [AddCommGroup F] [Module k F]

/-- **Joint intertwiners after adding a point.** Let `W` be the image of joint evaluation for the
factors indexed by `insert w S`. Then every joint intertwiner `⨂_{i ∈ S} V i → W` for the factors
indexed by `S` lies in the span of the maps `y ↦ m (y ⊗ u)`, where `m` is a joint intertwiner into
`W` for `insert w S` and `u ∈ V w`. -/
theorem mem_span_comp_insertTensor (ρ : ∀ j, Representation k (G j) (V j))
    (π : ∀ j, Representation k (G j) F) (W : Submodule k F)
    (hπ : Commuting fun i : S => π (insertIncl w i))
    [∀ i : S, (ρ (insertIncl w i)).IsIrreducible]
    (hS : ∀ i : S, ∀ φ : (ρ (insertIncl w i)).IntertwiningMap (ρ (insertIncl w i)),
      ∃ c : k, φ = c • Representation.IntertwiningMap.id (ρ (insertIncl w i)))
    (hW : W ≤ LinearMap.range (jointEval ρ π W))
    {T : (⨂[k] i : S, V (insertIncl w i)) →ₗ[k] F}
    (hT : T ∈ jointIntertwiners (fun i : S => ρ (insertIncl w i))
      (fun i : S => π (insertIncl w i)) W) :
    T ∈ Submodule.span k {T' | ∃ m ∈ jointIntertwiners ρ π W, ∃ u : V (insertNew S w),
      T' = m ∘ₗ insertTensor u} := by
  classical
  let MS := jointIntertwiners (fun i : S => ρ (insertIncl w i)) (fun i : S => π (insertIncl w i)) W
  let gens := {T' : (⨂[k] i : S, V (insertIncl w i)) →ₗ[k] F |
    ∃ m ∈ jointIntertwiners ρ π W, ∃ u : V (insertNew S w), T' = m ∘ₗ insertTensor u}
  have hgens : Submodule.span k gens ≤ MS := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, u, rfl⟩
    refine ⟨fun x => hm.1 _, fun i g x => ?_⟩
    simp only [LinearMap.comp_apply]
    rw [insertTensor_slotRep ρ, hm.2]
  let N : Submodule k MS := (Submodule.span k gens).comap MS.subtype
  suffices h : (⟨T, hT⟩ : MS) ∈ N from h
  by_cases hY : ∃ y : (⨂[k] i : S, V (insertIncl w i)), y ≠ 0
  swap
  · push Not at hY
    have h0 : T = 0 := LinearMap.ext fun y => by rw [hY y, map_zero, LinearMap.zero_apply]
    show T ∈ Submodule.span k gens
    rw [h0]
    exact zero_mem _
  obtain ⟨y₀, hy₀⟩ := hY
  have key : ∀ z, jointEval ρ π W z ∈
      LinearMap.range (jointEval (fun i : S => ρ (insertIncl w i))
        (fun i : S => π (insertIncl w i)) W ∘ₗ N.subtype.lTensor _) := by
    intro z
    induction z using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | tmul a m =>
      induction a using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        have hgen : (m : (⨂[k] j, V j) →ₗ[k] F) ∘ₗ insertTensor (x (insertNew S w)) ∈
            Submodule.span k gens := Submodule.subset_span ⟨m, m.2, _, rfl⟩
        have hgenN : (⟨_, hgens hgen⟩ : MS) ∈ N := by
          rw [Submodule.mem_comap]
          exact hgen
        refine ⟨c • (PiTensorProduct.tprod k (fun i => x (insertIncl w i)) ⊗ₜ
          (⟨⟨_, hgens hgen⟩, hgenN⟩ : N)), ?_⟩
        rw [LinearMap.comp_apply, map_smul, map_smul, LinearMap.lTensor_tmul, jointEval_tmul,
          ← TensorProduct.smul_tmul', map_smul, jointEval_tmul, tprod_eq_insertTensor x]
        rfl
      | add a b ha hb => rw [TensorProduct.add_tmul, map_add]; exact add_mem ha hb
  obtain ⟨z, hz⟩ := hW (hT.1 y₀)
  obtain ⟨z', hz'⟩ := key z
  have h1 : N.subtype.lTensor _ z' = y₀ ⊗ₜ (⟨T, hT⟩ : MS) :=
    jointEval_injective (ρ := fun i : S => ρ (insertIncl w i)) hπ hS (by
      rw [jointEval_tmul]
      exact hz'.trans hz)
  have h2 := congrArg (N.mkQ.lTensor _) h1
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.lTensor_tmul] at h2
  have hq : N.mkQ ∘ₗ N.subtype = 0 := by
    ext x
    simp
  rw [hq, LinearMap.lTensor_zero, LinearMap.zero_apply] at h2
  by_contra hTN
  exact TensorMultiplicity.tmul_ne_zero hy₀
    (fun h0 => hTN ((Submodule.Quotient.mk_eq_zero N).mp h0)) h2.symm

end Insertion

end Langlands.TensorIsotypy
