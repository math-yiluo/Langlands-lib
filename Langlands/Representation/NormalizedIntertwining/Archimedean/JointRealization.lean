import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealizationLaws

/-! # Joint Levi realizations over a finite family of archimedean places

For a finite family of archimedean fields `𝕜 i` (`i : ι`), one block shape `B`, blocks `π i` over
`𝕜 i` and a complex vector space `W` (the coefficients at the remaining places), a *joint
realization* is a linear map `Θ : W ⊗ (⨂_i LeviCoefficients (π i)) → ((∀ i, Levi_B(𝕜 i)) → ℂ)`
which is a Levi realization (`IsLeviRealization`) in each place separately. Its *transport*
`jointTransport s Θ` is induction at every place at once, computed with the chosen
parabolic–unitary factorizations; with all places but one fixed it is the one-place
`transportRealization` (`jointTransport_update`). The *permuted* joint realization
`jointPermuted σ Θ` reindexes the coefficients and the Levi arguments at every place. -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Stages

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]

omit [Fintype ι] [DecidableEq ι] in
/-- Two linear maps out of `W ⊗ (⨂_i M_i)` agreeing on the tensors `c ⊗ ⨂_i f_i` are equal. -/
theorem linearMap_ext_tmul_tprod {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module ℂ (M i)] {P : Type*} [AddCommGroup P] [Module ℂ P]
    {φ ψ : W ⊗[ℂ] (⨂[ℂ] i, M i) →ₗ[ℂ] P}
    (h : ∀ (c : W) (f : ∀ i, M i),
      φ (c ⊗ₜ PiTensorProduct.tprod ℂ f) = ψ (c ⊗ₜ PiTensorProduct.tprod ℂ f)) : φ = ψ := by
  apply TensorProduct.ext'
  intro c y
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a f => rw [TensorProduct.tmul_smul, map_smul, map_smul, h]
  | add y z hy hz => rw [TensorProduct.tmul_add, map_add, map_add, hy, hz]

variable (W) in
/-- The joint coefficient space `W ⊗ (⨂_i LeviCoefficients (π i))`. -/
abbrev JointCoefficients (π : ∀ i, Blocks (𝕜 i) B) :=
  W ⊗[ℂ] (⨂[ℂ] i, LeviCoefficients (π i))

variable (𝕜 B) in
/-- Joint Levi points: a block Levi element at every place. -/
abbrev JointLevi := ∀ i, B.Levi (𝕜 i)

variable {π : ∀ i, Blocks (𝕜 i) B}

/-- The map of one place `i` obtained from `Θ` by fixing the vector `c ∈ W`, the coefficient
vectors `w j` and the Levi arguments `m j` at the other places `j ≠ i`. -/
def slotRealization (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι) (c : W)
    (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B) :
    LeviCoefficients (π i) →ₗ[ℂ] (B.Levi (𝕜 i) → ℂ) :=
  (LinearMap.funLeft ℂ ℂ (Function.update m i)).comp
    (Θ.comp ((TensorProduct.mk ℂ W _ c).comp
      ((PiTensorProduct.tprod ℂ).toLinearMap w i)))

omit [Fintype ι] in
theorem slotRealization_apply (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι)
    (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B)
    (v : LeviCoefficients (π i)) (a : B.Levi (𝕜 i)) :
    slotRealization Θ i c w m v a =
      Θ (c ⊗ₜ PiTensorProduct.tprod ℂ (Function.update w i v)) (Function.update m i a) := by
  simp [slotRealization, LinearMap.funLeft_apply, MultilinearMap.toLinearMap_apply]

omit [Fintype ι] in
/-- The slot map at `i` does not see the entries at `i` of the fixed data. -/
theorem slotRealization_congr (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι)
    (c : W) {w w' : ∀ j, LeviCoefficients (π j)} {m m' : JointLevi 𝕜 B}
    (hw : ∀ j, j ≠ i → w j = w' j) (hm : ∀ j, j ≠ i → m j = m' j) :
    slotRealization Θ i c w m = slotRealization Θ i c w' m' := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [slotRealization_apply, slotRealization_apply]
  have h₁ : Function.update w i v = Function.update w' i v := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hw j hj]
  have h₂ : Function.update m i a = Function.update m' i a := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hm j hj]
  rw [h₁, h₂]

/-- **Joint realizations.** `Θ` is a Levi realization in each place: for every place `i`, every
`c ∈ W`, all coefficient vectors and all Levi arguments at the other places, the slot map at `i`
satisfies `IsLeviRealization`. -/
def IsJointRealization (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) : Prop :=
  ∀ (i : ι) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B),
    IsLeviRealization (slotRealization Θ i c w m)

/-! ### The transport -/

variable (s : ι → Fin B.length → ℂ)

/-- The joint compact slice: the Levi tensors of the slices of the sections at unitary
points `k i`, one place at a time. -/
def jointSlice (k : ∀ i, unitaryCompact (𝕜 i) N) :
    (⨂[ℂ] i, inducedKFinite (π i) (s i)) →ₗ[ℂ] (⨂[ℂ] i, LeviCoefficients (π i)) :=
  PiTensorProduct.map fun i => leviTensorSlice (s i) (k i)

/-- The value of the joint transport in parabolic–unitary coordinates `g_i = p_i k_i`:
`∏_i χ_{s_i}(m(p_i)) · Θ(c ⊗ ⨂_i slice of f_i at k_i)((m(p_i))_i)`. -/
def jointValue (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ))
    (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N) :
    W ⊗[ℂ] (⨂[ℂ] i, inducedKFinite (π i) (s i)) →ₗ[ℂ] ℂ :=
  (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) •
    (LinearMap.proj (R := ℂ) (φ := fun _ : JointLevi 𝕜 B => ℂ)
      (fun i => B.leviProjection (𝕜 i) (p i))).comp
      (Θ.comp (LinearMap.lTensor W (jointSlice s k)))

/-- **The joint transport** `T_Θ`: induction at every place, with the chosen parabolic–unitary
factorizations of the components `g i`. -/
def jointTransport (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) :
    W ⊗[ℂ] (⨂[ℂ] i, inducedKFinite (π i) (s i)) →ₗ[ℂ]
      ((∀ i, Langlands.GeneralLinear N (𝕜 i)) → ℂ) :=
  LinearMap.pi fun g => jointValue s Θ (fun i => iwasawaParabolic B (g i))
    (fun i => iwasawaCompact B (g i))

variable {s}

omit [DecidableEq ι] in
theorem jointValue_tmul_tprod (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ))
    (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) :
    jointValue s Θ p k (c ⊗ₜ PiTensorProduct.tprod ℂ f) =
      (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) *
        Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => leviTensorSlice (s i) (k i) (f i))
          (fun i => B.leviProjection (𝕜 i) (p i)) := by
  simp [jointValue, jointSlice, PiTensorProduct.map_tprod]

/-- In each place the value is a one-place transport. -/
theorem jointValue_eq_transport {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (i : ι) (p : ∀ i, B.parabolic (𝕜 i))
    (k : ∀ i, unitaryCompact (𝕜 i) N) (c : W) (f : ∀ i, inducedKFinite (π i) (s i)) :
    jointValue s Θ p k (c ⊗ₜ PiTensorProduct.tprod ℂ f) =
      (∏ j ∈ Finset.univ.erase i,
          inducingCharacter B (s j) (B.leviProjection (𝕜 j) (p j))) *
        transportRealization (s i)
          (slotRealization Θ i c (fun j => leviTensorSlice (s j) (k j) (f j))
            (fun j => B.leviProjection (𝕜 j) (p j)))
          (f i) ((p i : Langlands.GeneralLinear N (𝕜 i)) * (k i : Langlands.GeneralLinear N (𝕜 i))) := by
  rw [transportRealization_parabolic (hΘ i _ _ _) (f i) (p i) (k i), slotRealization_apply,
    Function.update_eq_self, Function.update_eq_self, jointValue_tmul_tprod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  ring

/-- Changing the factorization at one place does not change the value. -/
theorem jointValue_update {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (p : ∀ i, B.parabolic (𝕜 i))
    (k : ∀ i, unitaryCompact (𝕜 i) N) (i : ι) (q : B.parabolic (𝕜 i))
    (κ : unitaryCompact (𝕜 i) N)
    (h : (q : Langlands.GeneralLinear N (𝕜 i)) * κ = (p i : Langlands.GeneralLinear N (𝕜 i)) * k i) :
    jointValue s Θ (Function.update p i q) (Function.update k i κ) = jointValue s Θ p k := by
  refine linearMap_ext_tmul_tprod fun c f => ?_
  rw [jointValue_eq_transport hΘ i, jointValue_eq_transport hΘ i, Function.update_self,
    Function.update_self, h]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · exact congrArg (fun ρ => transportRealization (s i) ρ (f i) _)
      (slotRealization_congr Θ i c (fun j hj => by simp only [Function.update_of_ne hj])
        (fun j hj => by simp only [Function.update_of_ne hj]))

/-- The value depends only on the products `p_i k_i`. -/
theorem jointValue_congr {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) {p p' : ∀ i, B.parabolic (𝕜 i)}
    {k k' : ∀ i, unitaryCompact (𝕜 i) N}
    (h : ∀ i, (p i : Langlands.GeneralLinear N (𝕜 i)) * k i =
      (p' i : Langlands.GeneralLinear N (𝕜 i)) * k' i) :
    jointValue s Θ p k = jointValue s Θ p' k' := by
  classical
  have key : ∀ A : Finset ι,
      jointValue s Θ (fun i => if i ∈ A then p' i else p i)
        (fun i => if i ∈ A then k' i else k i) = jointValue s Θ p k := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      rw [← ih]
      have hp : (fun i => if i ∈ insert a A then p' i else p i) =
          Function.update (fun i => if i ∈ A then p' i else p i) a (p' a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [Finset.mem_insert, hj]
      have hk : (fun i => if i ∈ insert a A then k' i else k i) =
          Function.update (fun i => if i ∈ A then k' i else k i) a (k' a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [Finset.mem_insert, hj]
      rw [hp, hk]
      exact jointValue_update hΘ _ _ a _ _ (by simp [ha, h a])
  have h₀ := key Finset.univ
  simp only [Finset.mem_univ, ite_true] at h₀
  exact h₀.symm

/-- **Evaluation of the joint transport in any parabolic–unitary factorization.** -/
theorem jointTransport_parabolic {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (p : ∀ i, B.parabolic (𝕜 i))
    (k : ∀ i, unitaryCompact (𝕜 i) N) (x : W ⊗[ℂ] (⨂[ℂ] i, inducedKFinite (π i) (s i))) :
    jointTransport s Θ x (fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i) =
      jointValue s Θ p k x := by
  change jointValue s Θ _ _ x = _
  exact LinearMap.congr_fun (jointValue_congr hΘ fun i => (iwasawa_eq B _).symm) x

theorem jointTransport_tmul_tprod_parabolic
    {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)} (hΘ : IsJointRealization Θ)
    (p : ∀ i, B.parabolic (𝕜 i)) (k : ∀ i, unitaryCompact (𝕜 i) N) (c : W)
    (f : ∀ i, inducedKFinite (π i) (s i)) :
    jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f)
        (fun i => (p i : Langlands.GeneralLinear N (𝕜 i)) * k i) =
      (∏ i, inducingCharacter B (s i) (B.leviProjection (𝕜 i) (p i))) *
        Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i => leviTensorSlice (s i) (k i) (f i))
          (fun i => B.leviProjection (𝕜 i) (p i)) := by
  rw [jointTransport_parabolic hΘ, jointValue_tmul_tprod]

/-- **One place at a time.** With the sections and the points at the other places fixed, the
joint transport is, up to the inducing characters of the other places, the one-place
`transportRealization` of the slot map. -/
theorem jointTransport_update {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (c : W) (f : ∀ i, inducedKFinite (π i) (s i))
    (g : ∀ i, Langlands.GeneralLinear N (𝕜 i)) (i : ι) (x : Langlands.GeneralLinear N (𝕜 i)) :
    jointTransport s Θ (c ⊗ₜ PiTensorProduct.tprod ℂ f) (Function.update g i x) =
      (∏ j ∈ Finset.univ.erase i,
          inducingCharacter B (s j) (B.leviProjection (𝕜 j) (iwasawaParabolic B (g j)))) *
        transportRealization (s i)
          (slotRealization Θ i c (fun j => leviTensorSlice (s j) (iwasawaCompact B (g j)) (f j))
            (fun j => B.leviProjection (𝕜 j) (iwasawaParabolic B (g j))))
          (f i) x := by
  change jointValue s Θ _ _ _ = _
  rw [jointValue_eq_transport hΘ i]
  have hx : ((iwasawaParabolic B (Function.update g i x i) : Langlands.GeneralLinear N (𝕜 i)) *
      (iwasawaCompact B (Function.update g i x i) : Langlands.GeneralLinear N (𝕜 i))) = x := by
    rw [← iwasawa_eq B, Function.update_self]
  rw [hx]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · exact congrArg (fun ρ => transportRealization (s i) ρ (f i) _)
      (slotRealization_congr Θ i c (fun j hj => by simp only [Function.update_of_ne hj])
        (fun j hj => by simp only [Function.update_of_ne hj]))

/-! ### The permuted joint realization -/

/-- **The permuted joint realization** `Θ^σ`: `permutedRealization σ` at every place (reindexing
the coefficient tensor and the Levi argument), the factor `W` unchanged. -/
def jointPermuted (σ : Equiv.Perm (Fin B.length))
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) :
    JointCoefficients W (fun i => permutedBlocks σ (π i)) →ₗ[ℂ]
      (JointLevi 𝕜 (permutedShape B σ) → ℂ) :=
  (LinearMap.funLeft ℂ ℂ fun m i => (reindexLevi B σ).symm (m i)).comp
    (Θ.comp (LinearMap.lTensor W (PiTensorProduct.map fun i =>
      (PiTensorProduct.reindex ℂ (fun b => (π i b).KFinite) σ).symm.toLinearMap)))

omit [Fintype ι] [DecidableEq ι] in
theorem jointPermuted_apply (σ : Equiv.Perm (Fin B.length))
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (c : W)
    (w : ∀ i, LeviCoefficients (permutedBlocks σ (π i))) (m : JointLevi 𝕜 (permutedShape B σ)) :
    jointPermuted σ Θ (c ⊗ₜ PiTensorProduct.tprod ℂ w) m =
      Θ (c ⊗ₜ PiTensorProduct.tprod ℂ fun i =>
          (PiTensorProduct.reindex ℂ (fun b => (π i b).KFinite) σ).symm (w i))
        (fun i => (reindexLevi B σ).symm (m i)) := by
  simp [jointPermuted, LinearMap.funLeft_apply, PiTensorProduct.map_tprod]
  rfl

omit [Fintype ι] in
/-- The slot maps of `Θ^σ` are the permuted slot maps of `Θ`. -/
theorem slotRealization_jointPermuted (σ : Equiv.Perm (Fin B.length))
    (Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)) (i : ι) (c : W)
    (w : ∀ j, LeviCoefficients (permutedBlocks σ (π j)))
    (m : JointLevi 𝕜 (permutedShape B σ)) :
    slotRealization (jointPermuted σ Θ) i c w m =
      permutedRealization σ (slotRealization Θ i c
        (fun j => (PiTensorProduct.reindex ℂ (fun b => (π j b).KFinite) σ).symm (w j))
        (fun j => (reindexLevi B σ).symm (m j))) := by
  refine LinearMap.ext fun v => funext fun a => ?_
  rw [slotRealization_apply, jointPermuted_apply]
  change _ = slotRealization Θ i c _ _ ((PiTensorProduct.reindex ℂ (fun b => (π i b).KFinite) σ).symm v)
    ((reindexLevi B σ).symm a)
  rw [slotRealization_apply]
  simp only [Function.apply_update (fun j x => (reindexLevi (F := 𝕜 j) B σ).symm x),
    Function.apply_update (fun j x =>
      (PiTensorProduct.reindex ℂ (fun b => (π j b).KFinite) σ).symm x)]

omit [Fintype ι] in
/-- The permuted joint realization is a joint realization. -/
theorem IsJointRealization.permuted {Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ)}
    (hΘ : IsJointRealization Θ) (σ : Equiv.Perm (Fin B.length)) :
    IsJointRealization (jointPermuted σ Θ) := by
  intro i c w m
  rw [slotRealization_jointPermuted]
  exact (hΘ i c _ _).permuted σ

end Langlands.NormalizedIntertwining.Archimedean
