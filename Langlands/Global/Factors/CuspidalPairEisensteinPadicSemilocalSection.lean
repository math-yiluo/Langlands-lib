import Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalSlice
import Langlands.Representation.Induction.TensorSections
import Langlands.Representation.Derivative.MirabolicProductRestrictionFactors

/-! # Shahidi source sections at finitely many finite places

For a cuspidal-pair section `φ` and a finite set `S` of finite places, the height-twisted
function `y ↦ twisted φ s (ι_S(y) h)`, with `h` trivial at the places of `S`, is the product of
the determinant characters at the places of `S` and a finite sum of multilinear functionals
evaluated at Shahidi source sections at the places of `S`
(`exists_padic_semilocal_sections`). -/

noncomputable section

open scoped TensorProduct Classical NNReal

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein.Semilocal

open Automorphic AdelicBlockParabolic FiniteAdelicGL FiniteTensor NumberField PrimitiveAdelicHeight
  Shahidi Oneplace Induction.TensorSections

universe u w

section Interchange

variable {A : Type*} [Fintype A] (U : A → Fin 2 → Type*) [∀ a i, AddCommGroup (U a i)]
  [∀ a i, Module ℂ (U a i)]

theorem binaryLinearEquiv_map {V W : Fin 2 → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module ℂ (V i)] [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (f : ∀ i, V i →ₗ[ℂ] W i) (x : ⨂[ℂ] i, V i) :
    binaryLinearEquiv ℂ W (PiTensorProduct.map f x) =
      TensorProduct.map (f 0) (f 1) (binaryLinearEquiv ℂ V x) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    simp only [map_smul, PiTensorProduct.map_tprod, binaryLinearEquiv_tprod,
      TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- A tensor product over `A` of tensor products over `Fin 2`, regrouped as a tensor product
over `Fin 2` of tensor products over `A`. -/
def pairInterchange : (⨂[ℂ] a, ⨂[ℂ] i, U a i) ≃ₗ[ℂ] ⨂[ℂ] i, ⨂[ℂ] a, U a i :=
  (PiTensorProduct.congr fun a => binaryLinearEquiv ℂ (U a)).trans
    ((pairTensorEquiv (𝕜 := ℂ) (fun a => U a 0) (fun a => U a 1)).symm.trans
      (binaryLinearEquiv ℂ fun i => ⨂[ℂ] a, U a i).symm)

theorem pairInterchange_tprod (x : ∀ a i, U a i) :
    pairInterchange U (PiTensorProduct.tprod ℂ fun a => PiTensorProduct.tprod ℂ (x a)) =
      PiTensorProduct.tprod ℂ fun i => PiTensorProduct.tprod ℂ fun a => x a i := by
  rw [pairInterchange]
  simp only [LinearEquiv.trans_apply, PiTensorProduct.congr_tprod, binaryLinearEquiv_tprod]
  rw [LinearEquiv.symm_apply_eq, binaryLinearEquiv_tprod, LinearEquiv.symm_apply_eq,
    pairTensorEquiv_tprod]

theorem pairInterchange_map (c : ∀ a i, U a i →ₗ[ℂ] U a i) (x : ⨂[ℂ] a, ⨂[ℂ] i, U a i) :
    pairInterchange U (PiTensorProduct.map (fun a => PiTensorProduct.map (c a)) x) =
      PiTensorProduct.map (fun i => PiTensorProduct.map fun a => c a i) (pairInterchange U x) := by
  have h1 : (PiTensorProduct.congr fun a => binaryLinearEquiv ℂ (U a))
      (PiTensorProduct.map (fun a => PiTensorProduct.map (c a)) x) =
      PiTensorProduct.map (fun a => TensorProduct.map (c a 0) (c a 1))
        ((PiTensorProduct.congr fun a => binaryLinearEquiv ℂ (U a)) x) := by
    induction x using PiTensorProduct.induction_on with
    | smul_tprod c' x =>
      simp only [map_smul, PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod,
        binaryLinearEquiv_map]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  have h2 (z : ⨂[ℂ] a, U a 0 ⊗[ℂ] U a 1) :
      (pairTensorEquiv (𝕜 := ℂ) (fun a => U a 0) (fun a => U a 1)).symm
        (PiTensorProduct.map (fun a => TensorProduct.map (c a 0) (c a 1)) z) =
      TensorProduct.map (PiTensorProduct.map fun a => c a 0) (PiTensorProduct.map fun a => c a 1)
        ((pairTensorEquiv (𝕜 := ℂ) (fun a => U a 0) (fun a => U a 1)).symm z) := by
    rw [LinearEquiv.symm_apply_eq, pairTensorEquiv_map, LinearEquiv.apply_symm_apply]
  have h3 (z : (⨂[ℂ] a, U a 0) ⊗[ℂ] (⨂[ℂ] a, U a 1)) :
      (binaryLinearEquiv ℂ fun i => ⨂[ℂ] a, U a i).symm
        (TensorProduct.map (PiTensorProduct.map fun a => c a 0)
          (PiTensorProduct.map fun a => c a 1) z) =
      PiTensorProduct.map (fun i => PiTensorProduct.map fun a => c a i)
        ((binaryLinearEquiv ℂ fun i => ⨂[ℂ] a, U a i).symm z) := by
    rw [LinearEquiv.symm_apply_eq,
      binaryLinearEquiv_map (fun i => PiTensorProduct.map fun a => c a i),
      LinearEquiv.apply_symm_apply]
  rw [pairInterchange]
  simp only [LinearEquiv.trans_apply]
  rw [h1, h2, h3]

theorem pairTensorEquiv_comp_map
    {L Q W : Fin 2 → Type*}
    [∀ i, AddCommGroup (L i)] [∀ i, Module ℂ (L i)]
    [∀ i, AddCommGroup (Q i)] [∀ i, Module ℂ (Q i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (e : ∀ i, L i ⊗[ℂ] Q i ≃ₗ[ℂ] W i)
    (a : ∀ i, L i →ₗ[ℂ] L i) (b : ∀ i, W i →ₗ[ℂ] W i)
    (he : ∀ i, (e i).toLinearMap ∘ₗ TensorProduct.map (a i) LinearMap.id =
      (b i) ∘ₗ (e i).toLinearMap)
    (z : (⨂[ℂ] i, L i) ⊗[ℂ] (⨂[ℂ] i, Q i)) :
    PiTensorProduct.congr e
        (pairTensorEquiv L Q (TensorProduct.map (PiTensorProduct.map a) LinearMap.id z)) =
      PiTensorProduct.map b (PiTensorProduct.congr e (pairTensorEquiv L Q z)) := by
  have hmap := pairTensorEquiv_map a (fun i => (LinearMap.id : Q i →ₗ[ℂ] Q i)) z
  rw [PiTensorProduct.map_id] at hmap
  rw [hmap]
  change PiTensorProduct.map (fun i => (e i).toLinearMap)
      (PiTensorProduct.map (fun i => TensorProduct.map (a i) LinearMap.id)
        (pairTensorEquiv L Q z)) =
    PiTensorProduct.map b (PiTensorProduct.map (fun i => (e i).toLinearMap)
      (pairTensorEquiv L Q z))
  simpa only [PiTensorProduct.map_comp, LinearMap.comp_apply] using
    congrArg (fun d => PiTensorProduct.map d (pairTensorEquiv L Q z)) (funext he)

variable (Q W : Fin 2 → Type*) [∀ i, AddCommGroup (Q i)] [∀ i, Module ℂ (Q i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- Regrouping `(⨂_a ⨂_i U a i) ⊗ (⨂_i Q i)` as `⨂_i ((⨂_a U a i) ⊗ Q i)`, followed by
given identifications of the factors with `W i`. -/
def regroupEquiv (e : ∀ i, (⨂[ℂ] a, U a i) ⊗[ℂ] Q i ≃ₗ[ℂ] W i) :
    (⨂[ℂ] a, ⨂[ℂ] i, U a i) ⊗[ℂ] (⨂[ℂ] i, Q i) ≃ₗ[ℂ] ⨂[ℂ] i, W i :=
  (TensorProduct.congr (pairInterchange U) (LinearEquiv.refl ℂ _)).trans
    ((pairTensorEquiv (𝕜 := ℂ) (fun i => ⨂[ℂ] a, U a i) Q).trans (PiTensorProduct.congr e))

theorem regroupEquiv_map (e : ∀ i, (⨂[ℂ] a, U a i) ⊗[ℂ] Q i ≃ₗ[ℂ] W i)
    (c : ∀ a i, U a i →ₗ[ℂ] U a i) (b : ∀ i, W i →ₗ[ℂ] W i)
    (he : ∀ i, (e i).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map fun a => c a i) LinearMap.id =
      (b i) ∘ₗ (e i).toLinearMap)
    (z : (⨂[ℂ] a, ⨂[ℂ] i, U a i) ⊗[ℂ] (⨂[ℂ] i, Q i)) :
    regroupEquiv U Q W e
        (TensorProduct.map (PiTensorProduct.map fun a => PiTensorProduct.map (c a))
          LinearMap.id z) =
      PiTensorProduct.map b (regroupEquiv U Q W e z) := by
  have h2 : TensorProduct.congr (pairInterchange U) (LinearEquiv.refl ℂ (⨂[ℂ] i, Q i))
        (TensorProduct.map (PiTensorProduct.map fun a => PiTensorProduct.map (c a))
          LinearMap.id z) =
      TensorProduct.map (PiTensorProduct.map fun i => PiTensorProduct.map fun a => c a i)
        LinearMap.id (TensorProduct.congr (pairInterchange U) (LinearEquiv.refl ℂ _) z) := by
    induction z using TensorProduct.inductionOn with
    | tmul x q =>
      simp only [TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, pairInterchange_map]
    | add x y hx hy => simp only [map_add, hx, hy]
  simp only [regroupEquiv, LinearEquiv.trans_apply]
  rw [h2]
  exact pairTensorEquiv_comp_map e _ b he _

end Interchange

theorem blockTensor_eq_map {R : Type*} [CommRing R] {n : ℕ} (B : GeneralLinear.BlockShape n)
    {V : Fin B.length → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) R) (V i)) (m : B.Levi R) :
    B.blockTensor σ m = PiTensorProduct.map fun i => σ i (m i) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp only [LinearMap.compMultilinearMap_apply, GeneralLinear.BlockShape.blockTensor_tprod,
    PiTensorProduct.map_tprod]

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

local notation "B" => blockShape r t
local notation "Bv" => Shahidi.UnramifiedSection.shape r t
local notation "N" => (r + t + 2)
local notation "Nv" => (r + 1 + (t + 1))

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (C : FiniteRealization F n) : AddCommGroup C.Space :=
  Submodule.addCommGroup _

section Presentation

variable {n : ℕ} {V : FinitePlace F → Type w} [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
  {ρ : ∀ v, Representation ℂ (FiniteLocalGL F n v) (V v)} {E : Finset (FinitePlace F)}
  {e : ∀ v, V v} {he : ∀ v ∉ E, ∀ g ∈ localIntegral F n v, ρ v g (e v) = e v}

/-- Separating the factors at the places of `A` from a restricted tensor product turns a local
insertion at a place of `A` into the action on that factor alone. -/
theorem finiteSeparation_comp_localInclusion (A : Finset (FinitePlace F))
    (hne : ∀ v ∉ E, e v ≠ 0) {v : FinitePlace F} (hv : v ∈ A) (g : FiniteLocalGL F n v) :
    (RestrictedTensor.finiteSeparation (K := ℂ) E A e hne).toLinearMap ∘ₗ
        tensorRepresentation F n ρ E e he (localInclusion F n v g) =
      ((Induction.TensorSections.slot (X := fun i : A => V i.1) ⟨v, hv⟩ (ρ v g)).rTensor _) ∘ₗ
        (RestrictedTensor.finiteSeparation (K := ℂ) E A e hne).toLinearMap :=
  RestrictedTensor.hom_ext_cofinal (K := ℂ) A fun T hT x => by
    have hvT : v ∈ T.1 := hT hv
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [tensorRepresentation_localInclusion_pure F n ρ E e he v g T hvT,
      RestrictedTensor.finiteSeparation_pure E A e hne T hT,
      RestrictedTensor.finiteSeparation_pure E A e hne T hT, LinearMap.rTensor_tmul,
      Induction.TensorSections.slot_tprod]
    congr 1
    · congr 1
      exact Function.update_comp_eq_of_injective' x
        (f := fun i : A => (⟨i.1, hT i.2⟩ : T.1))
        (fun i j h => Subtype.ext (congrArg Subtype.val h : _)) ⟨v, hv⟩ _
    · congr 1
      funext i
      apply Function.update_of_ne
      intro h
      have hi : i.1.1 = v := congrArg Subtype.val h
      exact i.1.2 (hi ▸ hv)

variable {C : FiniteRealization F n} (P : FiniteTensorPresentation F n ρ E e he C)
  (A : Finset (FinitePlace F))

/-- The finite tensor presentation with the factors at the places of `A` separated. -/
def semilocalEquiv :
    (RestrictedTensor.Stage ℂ V A ⊗[ℂ]
      RestrictedTensor.Space ℂ (fun w : RestrictedTensor.Outside A => V w)
        (RestrictedTensor.tailSet A E) (fun w => e w)) ≃ₗ[ℂ] C.Space :=
  (RestrictedTensor.finiteSeparation (K := ℂ) E A e P.reference_nonzero).symm.trans
    P.equiv.toLinearEquiv

set_option maxHeartbeats 1000000 in
/-- After separating the factors at the places of `A`, the local action at a place of `A`
acts on its own factor. -/
theorem semilocalEquiv_comp_slot {v : FinitePlace F} (hv : v ∈ A) (g : FiniteLocalGL F n v) :
    (semilocalEquiv P A).toLinearMap ∘ₗ
        ((Induction.TensorSections.slot (X := fun i : A => V i.1) ⟨v, hv⟩ (ρ v g)).rTensor _) =
      C.localRepresentation v g ∘ₗ (semilocalEquiv P A).toLinearMap := by
  apply LinearMap.ext
  intro z
  obtain ⟨x, rfl⟩ :=
    (RestrictedTensor.finiteSeparation (K := ℂ) E A e P.reference_nonzero).surjective z
  have h := LinearMap.congr_fun
    (finiteSeparation_comp_localInclusion (he := he) A P.reference_nonzero hv g) x
  have hi : (P.equiv.toLinearEquiv : RestrictedTensor.Space ℂ V E e →ₗ[ℂ] C.Space) ∘ₗ
        tensorRepresentation F n ρ E e he (localInclusion F n v g) =
      C.localRepresentation v g ∘ₗ
        (P.equiv.toLinearEquiv : RestrictedTensor.Space ℂ V E e →ₗ[ℂ] C.Space) :=
    P.equiv.isIntertwining' (localInclusion F n v g)
  have hx := LinearMap.congr_fun hi x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe] at h hx
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, ← h]
  simp only [semilocalEquiv, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact hx
end Presentation

section Determinant

private abbrev localData (v : FinitePlace F) :=
  (CompletionPadic.padicField v).canonicalTopologicalData

private theorem detNorm_parabolic (v : FinitePlace F) (p : (Bv).parabolic (FiniteCompletion F v)) :
    let l := (Bv).leviProjection (FiniteCompletion F v) p
    (localData v).determinantNorm Nv p.val =
      (localData v).determinantNorm (r + 1) (l 0) *
        (localData v).determinantNorm (t + 1) (l 1) := by
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  have h := GeneralLinear.determinant_blockParabolic Bv p
  change GeneralLinear.determinant p.val = ∏ i : Fin 2, GeneralLinear.determinant (l i) at h
  rw [Fin.prod_univ_two] at h
  exact (congrArg (localData v).normalizedAbsUnits h).trans (map_mul _ _ _)

private theorem determinantPower_factor {G : Type*} [Group G] (x y : G →* ℝ≥0ˣ) (s : ℂ) :
    complexPower (x ^ (t + 1) * (y ^ (r + 1))⁻¹) (s / ((N : ℕ) : ℂ)) =
      complexPower (x * y) (determinantExponent r t s) *
        (complexPower x (s / 2) * complexPower y (-(s / 2))) := by
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hx : ((t + 1 : ℕ) : ℂ) * (s / ((N : ℕ) : ℂ)) = determinantExponent r t s + s / 2 := by
    unfold determinantExponent
    field_simp
    push_cast
    ring
  have hy : -(((r + 1 : ℕ) : ℂ) * (s / ((N : ℕ) : ℂ))) =
      determinantExponent r t s + -(s / 2) := by
    unfold determinantExponent
    field_simp
    push_cast
    ring
  rw [complexPower_mul, complexPower_pow, complexPower_inv, complexPower_pow,
    ← complexPower_neg, hx, hy, complexPower_add, complexPower_add, complexPower_mul]
  exact mul_mul_mul_comm (G := G →* ℂˣ) _ _ _ _

set_option maxHeartbeats 600000 in
private theorem levFactor_eq_determinantTwist_mul (v : FinitePlace F) (s : ℂ)
    (p : (Bv).parabolic (FiniteCompletion F v)) :
    let l := (Bv).leviProjection (FiniteCompletion F v) p
    levFactor s (localLevi F r t v (l 0) (l 1)) =
      (determinantTwist (r := r) (t := t) v s p.val : ℂ) * sourceCovarianceScalar v s p := by
  let T := localData v
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let x := T.blockDeterminantNorm Bv 0
  let y := T.blockDeterminantNorm Bv 1
  let δ := T.leviModulus Bv
  have hδ : δ = x ^ (t + 1) * (y ^ (r + 1))⁻¹ := by
    apply MonoidHom.ext
    intro a
    simp only [δ, MonoidHom.mul_apply, MonoidHom.pow_apply, MonoidHom.inv_apply,
      ← div_eq_mul_inv]
    exact T.leviModulus_twoBlocks (Nat.succ_pos r) (Nat.succ_pos t) a
  have hreal : ((δ l : ℝ≥0) : ℝ) =
      twoBlockModulus (CompletionPadic.padicField v) (l 0) (l 1) := by
    change ((T.leviModulus Bv l : ℝ≥0) : ℝ) = _
    rw [T.leviModulus_twoBlocks]
    simp only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val, NNReal.coe_div,
      NNReal.coe_pow, twoBlockModulus, T]
    rfl
  have hlev : levFactor s (localLevi F r t v (l 0) (l 1)) =
      (complexPower δ (1 / 2 + s / ((N : ℕ) : ℂ)) l : ℂ) := by
    refine (levFactor_localLevi s v (l 0) (l 1)).trans ?_
    exact (congrArg (fun x : ℝ => (x : ℂ) ^ (1 / 2 + s / ((N : ℕ) : ℂ))) hreal).symm
  have htwist : complexPower δ (s / ((N : ℕ) : ℂ)) =
      complexPower (x * y) (determinantExponent r t s) *
        (complexPower x (s / 2) * complexPower y (-(s / 2))) :=
    hδ.symm ▸ determinantPower_factor (r := r) (t := t) x y s
  have hdet : (complexPower (x * y) (determinantExponent r t s) l : ℂ) =
      (determinantTwist (r := r) (t := t) v s p.val : ℂ) := by
    rw [determinantTwist_apply, complexPower_apply, detNorm_parabolic v p]
    rfl
  have hx : (complexPower x (s / 2) l : ℂ) =
      (T.determinantComplexPower (r + 1) (s / 2) (l 0) : ℂ) :=
    (T.determinantComplexPower_apply _ _ _).symm
  have hy : (complexPower y (-(s / 2)) l : ℂ) =
      (T.determinantComplexPower (t + 1) (-(s / 2)) (l 1) : ℂ) :=
    (T.determinantComplexPower_apply _ _ _).symm
  change levFactor s (localLevi F r t v (l 0) (l 1)) = _
  rw [hlev, complexPower_add, htwist, MonoidHom.mul_apply, Units.val_mul,
    MonoidHom.mul_apply, Units.val_mul, MonoidHom.mul_apply, Units.val_mul, hdet, hx, hy]
  rw [complexPower_half]
  change _ * (_ * (_ * _)) = _ * (_ * (_ * _))
  rw [mul_left_comm]
  rfl

variable (S : Finset (FinitePlace F))

/-- The product over the places of `S` of the determinant characters `determinantTwist`. -/
def semilocalTwist (s : ℂ) (y : ∀ v : S, FiniteLocalGL F Nv v.1) : ℂ :=
  ∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)

theorem semilocalTwist_ne_zero (s : ℂ) (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    semilocalTwist (r := r) (t := t) S s y ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _

theorem semilocalTwist_update (s : ℂ) (y : ∀ v : S, FiniteLocalGL F Nv v.1) (v : S)
    (x : FiniteLocalGL F Nv v.1) :
    semilocalTwist (r := r) (t := t) S s (Function.update y v x) *
        (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ) =
      (determinantTwist (r := r) (t := t) v.1 s x : ℂ) * semilocalTwist (r := r) (t := t) S s y := by
  have h : (fun w : S => (determinantTwist (r := r) (t := t) w.1 s (Function.update y v x w) : ℂ)) =
      Function.update (fun w : S => (determinantTwist (r := r) (t := t) w.1 s (y w) : ℂ)) v
        (determinantTwist (r := r) (t := t) v.1 s x : ℂ) := by
    funext w
    by_cases hw : w = v
    · subst hw
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hw, Function.update_of_ne hw]
  unfold semilocalTwist
  rw [h, Finset.prod_update_of_mem (Finset.mem_univ v), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end Determinant

section LocalPair

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))

local notation "S₁" => D.finiteSlice.subspace
local notation "S₂" => Dd.finiteSlice.subspace

/-- The tensor product `π_v ⊗ π'_v` of the two local factors at a finite place `v`. -/
abbrev PairSpace (v : FinitePlace F) :=
  ⨂[ℂ] i, pairCarrier (D.localFactor v) (Dd.localFactor v) i

/-- The complementary restricted tensor product of a presentation after separating the factors
at the places of `S`. -/
abbrev semilocalTail {a : ℕ} {R : CuspidalOperatorRealization F a}
    (D : CuspidalSpectralPresentation.{u, w} R) (S : Finset (FinitePlace F)) :=
  RestrictedTensor.Space ℂ (fun w : RestrictedTensor.Outside S => D.localFactor w.1)
    (RestrictedTensor.tailSet S D.tensorExceptional) (fun w => D.reference w.1)

private def stageEquiv (i : Fin 2) :
    (⨂[ℂ] a : S, pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i) ⊗[ℂ]
      pairCarrier (semilocalTail D S) (semilocalTail Dd S) i ≃ₗ[ℂ]
      pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space i :=
  match i with
  | 0 => semilocalEquiv D.presentation S
  | 1 => semilocalEquiv Dd.presentation S

/-- The two finite tensor presentations, with the local factors at the places of `S`
separated and regrouped place by place. -/
def separationEquiv :
    ((⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i)) ≃ₗ[ℂ]
      ⨂[ℂ] i, pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space i :=
  regroupEquiv (fun (a : S) i => pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i)
    (pairCarrier (semilocalTail D S) (semilocalTail Dd S))
    (pairCarrier D.finiteSlice.subspace.Space Dd.finiteSlice.subspace.Space) (stageEquiv D Dd S)

/-- The operators acting by a Levi element of the place `v` on the factors at `v`, and
trivially at the other places of `S`. -/
private def pairUpdate (v : S) (l : (Bv).Levi (FiniteCompletion F v.1)) (a : S) (i : Fin 2) :
    pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i →ₗ[ℂ]
      pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i :=
  Function.update
    (fun a : S => (LinearMap.id : pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i →ₗ[ℂ]
      pairCarrier (D.localFactor a.1) (Dd.localFactor a.1) i)) v
    (pairFamily (SmoothRep.representation (D.localFactor v.1))
      (SmoothRep.representation (Dd.localFactor v.1)) i (l i)) a

private theorem slot_blockTensor (v : S) (l : (Bv).Levi (FiniteCompletion F v.1)) :
    Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v
        ((Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
          (SmoothRep.representation (Dd.localFactor v.1))) l) =
      PiTensorProduct.map fun a => PiTensorProduct.map (pairUpdate D Dd S v l a) := by
  unfold Induction.TensorSections.slot
  congr 1
  funext a
  by_cases ha : a = v
  · subst ha
    unfold pairUpdate
    simp only [Function.update_self]
    exact blockTensor_eq_map (Bv) (pairFamily (SmoothRep.representation (D.localFactor a.1))
      (SmoothRep.representation (Dd.localFactor a.1))) l
  · unfold pairUpdate
    simp only [Function.update_of_ne ha]
    exact PiTensorProduct.map_id.symm

set_option maxHeartbeats 1000000 in
private theorem stageEquiv_comp (v : S) (l : (Bv).Levi (FiniteCompletion F v.1)) (i : Fin 2) :
    (stageEquiv D Dd S i).toLinearMap ∘ₗ
        TensorProduct.map (PiTensorProduct.map fun a => pairUpdate D Dd S v l a i) LinearMap.id =
      pairFamily ((S₁).localRepresentation v.1) ((S₂).localRepresentation v.1) i (l i) ∘ₗ
        (stageEquiv D Dd S i).toLinearMap :=
  match i with
  | 0 => semilocalEquiv_comp_slot D.presentation S v.2 (l 0)
  | 1 => semilocalEquiv_comp_slot Dd.presentation S v.2 (l 1)

theorem finiteSliceAction_eq_map (v : FinitePlace F) (l : (Bv).Levi (FiniteCompletion F v)) :
    finiteSliceAction S₁ S₂ v l =
      PiTensorProduct.map fun i => pairFamily ((S₁).localRepresentation v) ((S₂).localRepresentation v) i (l i) :=
  blockTensor_eq_map _ _ _

set_option maxHeartbeats 1000000 in
/-- The separation intertwines the action of a local Levi element on the factor at a place of
`S` with its action on the finite slice tensor. -/
theorem separationEquiv_action (v : S) (l : (Bv).Levi (FiniteCompletion F v.1))
    (z : (⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i)) :
    separationEquiv D Dd S
        ((Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v
          ((Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
            (SmoothRep.representation (Dd.localFactor v.1))) l)).rTensor _ z) =
      finiteSliceAction S₁ S₂ v.1 l (separationEquiv D Dd S z) := by
  calc separationEquiv D Dd S
        ((Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v
          ((Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
            (SmoothRep.representation (Dd.localFactor v.1))) l)).rTensor _ z)
      = separationEquiv D Dd S
          ((PiTensorProduct.map fun a => PiTensorProduct.map (pairUpdate D Dd S v l a)).rTensor
            (⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i) z) :=
        congrArg (fun T => separationEquiv D Dd S
          (LinearMap.rTensor (⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i) T z))
          (slot_blockTensor D Dd S v l)
    _ = PiTensorProduct.map
          (fun i => pairFamily ((S₁).localRepresentation v.1) ((S₂).localRepresentation v.1) i (l i))
          (separationEquiv D Dd S z) :=
        regroupEquiv_map _ _ _ (stageEquiv D Dd S) (pairUpdate D Dd S v l) _
          (stageEquiv_comp D Dd S v l) z
    _ = finiteSliceAction S₁ S₂ v.1 l (separationEquiv D Dd S z) :=
        (LinearMap.congr_fun (finiteSliceAction_eq_map D Dd v.1 l) _).symm

end LocalPair

section Normalized

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable {C₁ : FiniteRealization F (r + 1)} {C₂ : FiniteRealization F (t + 1)}
variable (S : Finset (FinitePlace F))

/-- The semilocal slice with the determinant characters at the places of `S` removed. -/
def normalizedSemilocalSlice {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) : ⨂[ℂ] i, pairCarrier C₁.Space C₂.Space i :=
  (semilocalTwist (r := r) (t := t) S s y)⁻¹ • semilocalSlice S hφ hspan s k₀ y

set_option maxHeartbeats 600000 in
theorem normalizedSemilocalSlice_covariant {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (v : S) (p : (Bv).parabolic (FiniteCompletion F v.1))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    normalizedSemilocalSlice S hφ hspan s k₀ (Function.update y v (p.val * y v)) =
      sourceCovarianceScalar v.1 s p •
        finiteSliceAction C₁ C₂ v.1 ((Bv).leviProjection (FiniteCompletion F v.1) p)
          (normalizedSemilocalSlice S hφ hspan s k₀ y) := by
  let l := (Bv).leviProjection (FiniteCompletion F v.1) p
  let z := semilocalSlice S hφ hspan s k₀ y
  let A := finiteSliceAction C₁ C₂ v.1 l
  let c := sourceCovarianceScalar v.1 s p
  let χ : ℂ := (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)
  let χp : ℂ := (determinantTwist (r := r) (t := t) v.1 s p.val : ℂ)
  let τ := semilocalTwist (r := r) (t := t) S s y
  let τ' := semilocalTwist (r := r) (t := t) S s (Function.update y v (p.val * y v))
  have hmul : (determinantTwist (r := r) (t := t) v.1 s (p.val * y v) : ℂ) = χp * χ :=
    (congrArg (fun a : ℂˣ => (a : ℂ)) (map_mul _ p.val (y v))).trans (Units.val_mul _ _)
  have hupd : τ' * χ = (χp * χ) * τ :=
    (semilocalTwist_update (r := r) (t := t) S s y v (p.val * y v)).trans
      (congrArg (· * τ) hmul)
  have hτ' : τ' = χp * τ := by
    have hχ : χ ≠ 0 := Units.ne_zero _
    apply mul_right_cancel₀ hχ
    rw [hupd]
    ring
  have hc : τ'⁻¹ * levFactor s (localLevi F r t v.1 (l 0) (l 1)) = c * τ⁻¹ := by
    rw [hτ', levFactor_eq_determinantTwist_mul]
    change (χp * τ)⁻¹ * (χp * c) = c * τ⁻¹
    have hχp : χp ≠ 0 := Units.ne_zero _
    have hτ : τ ≠ 0 := semilocalTwist_ne_zero (r := r) (t := t) S s y
    field_simp
  change τ'⁻¹ • semilocalSlice S hφ hspan s k₀ (Function.update y v (p.val * y v)) =
    c • A (τ⁻¹ • z)
  calc
    _ = τ'⁻¹ • (levFactor s (localLevi F r t v.1 (l 0) (l 1)) • A z) :=
      congrArg (τ'⁻¹ • ·) (semilocalSlice_covariant S hφ hspan s k₀ v p y)
    _ = (c * τ⁻¹) • A z := (smul_smul _ _ _).trans (congrArg (· • A z) hc)
    _ = _ := (smul_smul _ _ _).symm.trans (congrArg (c • ·) (map_smul A _ _).symm)

set_option maxHeartbeats 600000 in
theorem normalizedSemilocalSlice_right_invariant {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) (hspan : HasFiniteSliceSpan C₁ C₂ φ) (s : ℂ)
    (k₀ : standardCompact F N) (hk₀ : ∀ v ∈ S, comp F N v k₀.val = 1) :
    ∃ J : ∀ v : S, OpenSubgroup (FiniteLocalGL F Nv v.1),
      (∀ v, ∀ j ∈ J v, j ∈ FiniteAdelicGL.localIntegral F Nv v.1) ∧
      ∀ v, ∀ j ∈ J v, ∀ y : ∀ v : S, FiniteLocalGL F Nv v.1,
        normalizedSemilocalSlice S hφ hspan s k₀ (Function.update y v (y v * j)) =
          normalizedSemilocalSlice S hφ hspan s k₀ y := by
  obtain ⟨J, hJint, hJ⟩ := semilocalSlice_right_invariant S hφ hspan s k₀ hk₀
  refine ⟨J, hJint, fun v j hj y => ?_⟩
  have h2 : (determinantTwist (r := r) (t := t) v.1 s (y v * j) : ℂ) =
      (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ) := by
    rw [map_mul, determinantTwist_eq_one_of_integral v.1 s (hJint v j hj), mul_one]
  have h1 := semilocalTwist_update (r := r) (t := t) S s y v (y v * j)
  rw [h2] at h1
  have htw : semilocalTwist (r := r) (t := t) S s (Function.update y v (y v * j)) =
      semilocalTwist (r := r) (t := t) S s y :=
    mul_right_cancel₀ (Units.ne_zero _) (h1.trans (mul_comm _ _))
  change (semilocalTwist (r := r) (t := t) S s (Function.update y v (y v * j)))⁻¹ •
      semilocalSlice S hφ hspan s k₀ (Function.update y v (y v * j)) =
    (semilocalTwist (r := r) (t := t) S s y)⁻¹ • semilocalSlice S hφ hspan s k₀ y
  exact congrArg₂ (fun (a : ℂ) b => a⁻¹ • b) htw (hJ v j hj y)

end Normalized

section Expansion

variable [CompactSpace (AdeleQuotient F)]
variable {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
variable (D : CuspidalSpectralPresentation.{u, w} T)
  (Dd : CuspidalSpectralPresentation.{u, w} (dualRealization T')) (S : Finset (FinitePlace F))

local notation "S₁" => D.finiteSlice.subspace
local notation "S₂" => Dd.finiteSlice.subspace

/-- Shahidi's twisted action of the local parabolic subgroup at `v` on `π_v ⊗ π'_v`. -/
private abbrev sourceAction (v : FinitePlace F) (s : ℂ) :=
  twist ((localData v).parabolicHalfModulus Bv)
    (((Bv).blockTensor ((localData v).shahidiTwistedPair s
      (SmoothRep.representation (D.localFactor v))
      (SmoothRep.representation (Dd.localFactor v)))).comp
      ((Bv).leviProjection (FiniteCompletion F v)))

set_option maxHeartbeats 600000 in
private theorem sourceAction_apply (v : FinitePlace F) (s : ℂ)
    (p : (Bv).parabolic (FiniteCompletion F v)) (x : PairSpace D Dd v) :
    sourceAction D Dd v s p x = sourceCovarianceScalar v s p •
      (Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v))
        (SmoothRep.representation (Dd.localFactor v)))
        ((Bv).leviProjection (FiniteCompletion F v) p) x := by
  let Ld := localData v
  let l := (Bv).leviProjection (FiniteCompletion F v) p
  let χ₁ := Ld.determinantComplexPower (r + 1) (s / 2)
  let χ₂ := Ld.determinantComplexPower (t + 1) (-(s / 2))
  let δ := (Ld.parabolicHalfModulus Bv p : ℂ)
  have h := LinearMap.congr_fun
    (blockTensor_pairFamily_twist (Nat.succ_pos r) (Nat.succ_pos t) χ₁ χ₂
      (SmoothRep.representation (D.localFactor v))
      (SmoothRep.representation (Dd.localFactor v)) l) x
  change δ • (((Bv).blockTensor (pairFamily (twist χ₁ (SmoothRep.representation (D.localFactor v)))
    (twist χ₂ (SmoothRep.representation (Dd.localFactor v))))) l x) = _
  exact (congrArg (δ • ·) h).trans (smul_smul _ _ _)

/-- The normalized semilocal slice with the factors at the places of `S` separated. -/
private def separatedSlice {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan S₁ S₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    (⨂[ℂ] a : S, PairSpace D Dd a.1) ⊗[ℂ]
      (⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i) :=
  (separationEquiv D Dd S).symm (normalizedSemilocalSlice S hφ hspan s k₀ y)

set_option maxHeartbeats 1000000 in
private theorem separatedSlice_covariant {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan S₁ S₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (v : S) (p : (Bv).parabolic (FiniteCompletion F v.1))
    (y : ∀ v : S, FiniteLocalGL F Nv v.1) :
    separatedSlice D Dd S hφ hspan s k₀ (Function.update y v (p.val * y v)) =
      (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v
        (sourceAction D Dd v.1 s p)).rTensor _ (separatedSlice D Dd S hφ hspan s k₀ y) := by
  let l := (Bv).leviProjection (FiniteCompletion F v.1) p
  let c := sourceCovarianceScalar v.1 s p
  let A := (Bv).blockTensor (pairFamily (SmoothRep.representation (D.localFactor v.1))
    (SmoothRep.representation (Dd.localFactor v.1))) l
  let e := separationEquiv D Dd S
  let Q := ⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i
  let R := Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v A
  let z := separatedSlice D Dd S hφ hspan s k₀ y
  have hsrc : sourceAction D Dd v.1 s p = c • A :=
    LinearMap.ext fun x => sourceAction_apply D Dd v.1 s p x
  have hz : e z = normalizedSemilocalSlice S hφ hspan s k₀ y := e.apply_symm_apply _
  have hact : e (R.rTensor Q z) = finiteSliceAction S₁ S₂ v.1 l (e z) :=
    separationEquiv_action D Dd S v l z
  calc
    _ = e.symm (c • finiteSliceAction S₁ S₂ v.1 l (e z)) :=
      congrArg e.symm ((normalizedSemilocalSlice_covariant S hφ hspan s k₀ v p y).trans
        (congrArg (fun w => c • finiteSliceAction S₁ S₂ v.1 l w) hz.symm))
    _ = c • e.symm (finiteSliceAction S₁ S₂ v.1 l (e z)) := map_smul e.symm c _
    _ = c • R.rTensor Q z := congrArg (c • ·) (e.symm_apply_eq.mpr hact.symm)
    _ = (c • R).rTensor Q z :=
      ((LinearMap.congr_fun (LinearMap.rTensor_smul Q c R) z).trans
        (LinearMap.smul_apply c (R.rTensor Q) z)).symm
    _ = (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v (c • A)).rTensor Q z :=
      congrArg (fun f => f.rTensor Q z) (Induction.TensorSections.slot_smul v c A).symm
    _ = _ := congrArg (fun f =>
        (Induction.TensorSections.slot (X := fun a : S => PairSpace D Dd a.1) v f).rTensor Q z)
        hsrc.symm

omit [CompactSpace (AdeleQuotient F)] in
private theorem finite_doubleCoset (v : FinitePlace F) (J : OpenSubgroup (FiniteLocalGL F Nv v)) :
    Finite (DoubleCoset.Quotient
      (((Bv).parabolic (FiniteCompletion F v) : Subgroup (FiniteLocalGL F Nv v)) :
        Set (FiniteLocalGL F Nv v))
      (J.toSubgroup : Set (FiniteLocalGL F Nv v))) := by
  let P : Subgroup (FiniteLocalGL F Nv v) := (Bv).parabolic (FiniteCompletion F v)
  let u := DoubleCoset.mk P J.toSubgroup
  have hu (j : J) (y : FiniteLocalGL F Nv v) : u (y * j.val) = u y :=
    DoubleCoset.mk_mul_mem (H := P) (K := J.toSubgroup) ⟨j.val, j.property⟩ y
  have hfin := finite_range_on_localIntegral v u J hu
  have hsurj : (Set.range fun k : FiniteAdelicGL.localIntegral F Nv v => u k.val) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro q
    obtain ⟨p, k, hk⟩ := FiniteAdelicGL.exists_local_parabolic_mul_integral F Bv v q.out
    refine ⟨k, ?_⟩
    change DoubleCoset.mk P J.toSubgroup k.val = q
    rw [← DoubleCoset.mk_mem_mul p k.val, ← hk]
    exact DoubleCoset.out_eq' q
  rw [hsurj] at hfin
  exact Set.finite_univ_iff.mp hfin

set_option maxHeartbeats 600000 in
private theorem exists_sourceSection (v : FinitePlace F) (s : ℂ)
    (f : FiniteLocalGL F Nv v → PairSpace D Dd v)
    (hcov : ∀ (p : (Bv).parabolic (FiniteCompletion F v)) x,
      f (p.val * x) = sourceAction D Dd v s p (f x))
    (J : OpenSubgroup (FiniteLocalGL F Nv v)) (hJ : ∀ j ∈ J, ∀ x, f (x * j) = f x) :
    ∃ g : PadicSourceSpace D Dd v s, ∀ y,
      (localData v).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s
        (SmoothRep.representation (D.localFactor v))
        (SmoothRep.representation (Dd.localFactor v)) g y = f y := by
  let sub := J.toSubgroup
  have hinv (j : sub) (x : FiniteLocalGL F Nv v) : f (x * j.val) = f x := hJ j.val j.property x
  let Ld := localData v
  have ho : @IsOpen (FiniteLocalGL F Nv v) (Ld.generalLinearTopology Nv)
      (sub : Set (FiniteLocalGL F Nv v)) := by
    change @IsOpen _ ((CompletionPadic.padicField v).canonicalGeneralLinearTopology Nv) _
    rw [← localGL_topology_eq F v Nv]
    exact J.isOpen
  let : TopologicalSpace (FiniteLocalGL F Nv v) := Ld.generalLinearTopology Nv
  let : IsTopologicalGroup (FiniteLocalGL F Nv v) := Ld.generalLinearTopologicalGroup Nv
  let K : OpenSubgroup (FiniteLocalGL F Nv v) := ⟨sub, ho⟩
  exact ⟨Induction.smoothFunctionOf ((Bv).parabolic (FiniteCompletion F v))
    (sourceAction D Dd v s) f hcov K (fun k x => hinv ⟨k.val, k.property⟩ x), fun _ => rfl⟩

set_option maxHeartbeats 1000000 in
private theorem exists_semilocal_sections {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan S₁ S₂ φ) (s : ℂ) (k₀ : standardCompact F N)
    (hk₀ : ∀ v ∈ S, comp F N v k₀.val = 1) :
    ∃ (d : ℕ) (f : Fin d → ∀ v : S, PadicSourceSpace D Dd v.1 s)
      (q : Fin d → ⨂[ℂ] i, pairCarrier (semilocalTail D S) (semilocalTail Dd S) i), ∀ y,
      separatedSlice D Dd S hφ hspan s k₀ y =
        ∑ k, PiTensorProduct.tprod ℂ (fun v : S =>
          (localData v.1).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s
            (SmoothRep.representation (D.localFactor v.1))
            (SmoothRep.representation (Dd.localFactor v.1)) (f k v) (y v)) ⊗ₜ[ℂ] q k := by
  obtain ⟨J, -, hJ⟩ := normalizedSemilocalSlice_right_invariant S hφ hspan s k₀ hk₀
  have : ∀ v : S, Finite (DoubleCoset.Quotient
      (((Bv).parabolic (FiniteCompletion F v.1) : Subgroup (FiniteLocalGL F Nv v.1)) :
        Set (FiniteLocalGL F Nv v.1))
      ((J v).toSubgroup : Set (FiniteLocalGL F Nv v.1))) :=
    fun v => finite_doubleCoset v.1 (J v)
  obtain ⟨d, f, q, hcov, hinv, hsum⟩ := Induction.TensorSections.exists_sum_tprod_sections
    (G := fun v : S => FiniteLocalGL F Nv v.1)
    (fun v => (Bv).parabolic (FiniteCompletion F v.1)) (fun v => (J v).toSubgroup)
    (X := fun v : S => PairSpace D Dd v.1) (fun v => sourceAction D Dd v.1 s)
    (separatedSlice D Dd S hφ hspan s k₀)
    (fun v p y => separatedSlice_covariant D Dd S hφ hspan s k₀ v p y)
    (fun v j hj y => congrArg (separationEquiv D Dd S).symm (hJ v j hj y))
  choose g hg using fun k (v : S) => exists_sourceSection D Dd v.1 s (f k v)
    (fun p x => hcov k v p x) (J v) (fun j hj x => hinv k v x j hj)
  exact ⟨d, g, q, fun y => (hsum y).trans (Finset.sum_congr rfl fun k _ =>
    congrArg (fun x => PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] q k)
      (funext fun v => (hg k v (y v)).symm))⟩

/-- **Simultaneous Shahidi source sections at the places of `S`.** The height-twisted section
`y ↦ twisted φ s (ι_S(y) h)`, on families `y = (y_v)_{v ∈ S}` of local matrices, is the product
of the determinant characters `determinantTwist v s (y v)` and a finite sum of multilinear
functionals of `π_v ⊗ π'_v` (`v ∈ S`) evaluated at Shahidi source sections at the points
`y v`. -/
def PadicSemilocalSectionExpansionStatement (φ : AdelicGL F N → ℂ) (s : ℂ)
    (h : AdelicGL F N) : Prop :=
  ∃ (d : ℕ) (f : Fin d → ∀ v : S, PadicSourceSpace D Dd v.1 s)
    (Λ : Fin d → MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ),
    ∀ y : ∀ v : S, FiniteLocalGL F Nv v.1,
      twisted (r := r) (t := t) φ s (blockSemilocal r t S y * h) =
        (∏ v : S, (determinantTwist (r := r) (t := t) v.1 s (y v) : ℂ)) *
          ∑ j, Λ j (fun v =>
            (CompletionPadic.padicField v.1).canonicalTopologicalData.shahidiSourceEval
              (Nat.succ_pos r) (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v.1))
              (SmoothRep.representation (Dd.localFactor v.1)) (f j v) (y v))

set_option maxHeartbeats 1500000 in
theorem exists_padic_semilocal_sections {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    (hspan : HasFiniteSliceSpan S₁ S₂ φ) (s : ℂ) (h : AdelicGL F N)
    (hh : ∀ v ∈ S, comp F N v h = 1) :
    PadicSemilocalSectionExpansionStatement D Dd S φ s h := by
  obtain ⟨p, k, hp, hk, hpk⟩ := exists_parabolic_compact_away_finset S h hh
  let M := (B).leviProjection (Adeles F) p
  let m := (B).leviEmbedding (Adeles F) M
  let n : AdelicGL F N :=
    (((B).unipotentPart (Adeles F) p : (B).parabolic (Adeles F)) : AdelicGL F N)
  obtain ⟨d, f, q, hf⟩ := exists_semilocal_sections D Dd S hφ hspan s k hk
  let e := separationEquiv D Dd S
  let eval : Module.Dual ℂ (⨂[ℂ] i, pairCarrier (S₁).Space (S₂).Space i) :=
    levFactor s M • (LinearMap.proj M).comp (finiteSliceEvaluation S₁ S₂)
  let Λ (j : Fin d) : MultilinearMap ℂ (fun v : S => PairSpace D Dd v.1) ℂ :=
    ((eval.comp e.toLinearMap).comp ((TensorProduct.mk ℂ _ _).flip (q j))).compMultilinearMap
      (PiTensorProduct.tprod ℂ)
  refine ⟨d, f, Λ, fun y => ?_⟩
  let b := blockSemilocal r t S y
  let τ := semilocalTwist (r := r) (t := t) S s y
  let src (j : Fin d) (v : S) :=
    (localData v.1).shahidiSourceEval (Nat.succ_pos r) (Nat.succ_pos t) s
      (SmoothRep.representation (D.localFactor v.1))
      (SmoothRep.representation (Dd.localFactor v.1)) (f j v) (y v)
  have hb : b * p.val = p.val * b := (commute_semilocalAt S hp _).eq.symm
  have harg : b * h = n * (m * (b * k.val)) := calc
    _ = b * (p.val * k.val) := congrArg (b * ·) hpk.symm
    _ = p.val * (b * k.val) :=
      ((mul_assoc _ _ _).symm.trans (congrArg (· * k.val) hb)).trans (mul_assoc _ _ _)
    _ = _ := (congrArg (· * (b * k.val)) (Oneplace.parabolic_eq_unipotent_mul_levi p)).trans
      (mul_assoc _ _ _)
  have h1 : e (separatedSlice D Dd S hφ hspan s k y) =
      τ⁻¹ • semilocalSlice S hφ hspan s k y := e.apply_symm_apply _
  have hz : semilocalSlice S hφ hspan s k y = τ • e (separatedSlice D Dd S hφ hspan s k y) := calc
    _ = (1 : ℂ) • semilocalSlice S hφ hspan s k y := (one_smul _ _).symm
    _ = (τ * τ⁻¹) • semilocalSlice S hφ hspan s k y :=
      congrArg (· • semilocalSlice S hφ hspan s k y)
        (mul_inv_cancel₀ (semilocalTwist_ne_zero (r := r) (t := t) S s y)).symm
    _ = τ • (τ⁻¹ • semilocalSlice S hφ hspan s k y) := (smul_smul _ _ _).symm
    _ = _ := congrArg (τ • ·) h1.symm
  have hΛ : eval (e (separatedSlice D Dd S hφ hspan s k y)) =
      ∑ j, Λ j (fun v => src j v) := calc
    _ = eval (e (∑ j, PiTensorProduct.tprod ℂ (fun v => src j v) ⊗ₜ[ℂ] q j)) :=
      congrArg (fun x => eval (e x)) (hf y)
    _ = ∑ j, eval (e (PiTensorProduct.tprod ℂ (fun v => src j v) ⊗ₜ[ℂ] q j)) :=
      map_sum (eval.comp e.toLinearMap) _ _
    _ = _ := Finset.sum_congr rfl fun j _ => rfl
  calc
    _ = twisted (r := r) (t := t) φ s (n * (m * (b * k.val))) :=
      congrArg (twisted (r := r) (t := t) φ s) harg
    _ = twisted (r := r) (t := t) φ s (m * (b * k.val)) :=
      Oneplace.twisted_unipotent_mul hφ s n (Oneplace.unipotentPart_mem p) _
    _ = levFactor s M * finiteSliceEvaluation S₁ S₂ (semilocalSlice S hφ hspan s k y) M :=
      semilocalSlice_spec S hφ hspan s k y M
    _ = eval (semilocalSlice S hφ hspan s k y) := rfl
    _ = eval (τ • e (separatedSlice D Dd S hφ hspan s k y)) := congrArg eval hz
    _ = τ * eval (e (separatedSlice D Dd S hφ hspan s k y)) :=
      (map_smul eval τ _).trans (smul_eq_mul _ _)
    _ = _ := congrArg (τ * ·) hΛ

end Expansion

end Langlands.Global.CuspidalPairEisenstein.Semilocal
