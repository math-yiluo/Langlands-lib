import Langlands.Cohomology.DivisibleSystem.Cokernel
import Langlands.Cohomology.DivisibleSystem.PowerReductionRefinement

/-!
# Divisible systems from scalar-power reduction systems

`divisibleSystem` builds an `ℓ`-divisible system (Milne, *Étale Cohomology*, Chapter V, §1) on a
tower `T : ℕᵒᵖ ⥤ C` in an abelian category such that `ℓ ^ m` kills `T m`, every transition
`T m ⟶ T n` is a cokernel of `ℓ ^ n`, and multiplication by `ℓ ^ a` and by `ℓ ^ b` form an exact
sequence on `T (a + b)`. The inclusions `T r ⟶ T s` are induced by `ℓ ^ (s - r)`.

In an `R`-linear abelian category, let `L` be a tower whose transitions `L m ⟶ L n` are cokernels
of `ϖ ^ (n + 1)` (`IsPowerCokernelSystem ϖ L (· + 1)`) and on whose levels `L k` the kernel of
`ϖ ^ β` is the image of `ϖ ^ α` when `α + β = k + 1`. The interpolated system
`refinedPowerSystem ϖ L` (degree `N` is `L N / ϖ ^ N`) read off at the multiples of `e`
(`tower ϖ L e`) satisfies the hypotheses above for every natural number `ℓ` associated to
`ϖ ^ e` (`towerDivisibleSystem`). For `e > 0`, applying any functor to `L` and to this tower gives
isomorphic limits (`towerLimitIso`).
-/

noncomputable section

namespace Langlands.Cohomology.PowerReductionDivisible

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Generic

variable {C : Type u} [Category.{v} C] [Abelian C] (ℓ : ℕ) (T : ℕᵒᵖ ⥤ C)
  (hzero : ∀ m : ℕ, powSMul ℓ m (T.obj (op m)) = 0)
  (hw : ∀ (n m : ℕ) (h : n ≤ m), powSMul ℓ n (T.obj (op m)) ≫ T.map (homOfLE h).op = 0)
  (hc : ∀ (n m : ℕ) (h : n ≤ m), IsColimit (CokernelCofork.ofπ _ (hw n m h)))
  (hflat : ∀ a b : ℕ, (ShortComplex.mk (powSMul ℓ a (T.obj (op (a + b))))
      (powSMul ℓ b (T.obj (op (a + b))))
      (by rw [powSMul_comp_powSMul, hzero])).Exact)

/-- The map `T r ⟶ T s` induced by multiplication by `ℓ ^ (s - r)` on `T s`. -/
def inclusion {r s : ℕ} (hrs : r < s) : T.obj (op r) ⟶ T.obj (op s) :=
  (CokernelCofork.IsColimit.desc' (hc r s hrs.le) (powSMul ℓ (s - r) (T.obj (op s))) (by
    rw [powSMul_comp_powSMul, Nat.add_sub_of_le hrs.le, hzero])).1

/-- The projection `T s ⟶ T r` followed by the inclusion is multiplication by `ℓ ^ (s - r)`. -/
@[reassoc]
theorem map_inclusion {r s : ℕ} (hrs : r < s) :
    T.map (homOfLE hrs.le).op ≫ inclusion ℓ T hzero hw hc hrs =
      powSMul ℓ (s - r) (T.obj (op s)) :=
  (CokernelCofork.IsColimit.desc' (hc r s hrs.le) (powSMul ℓ (s - r) (T.obj (op s))) (by
    rw [powSMul_comp_powSMul, Nat.add_sub_of_le hrs.le, hzero])).2

include hw hc in
/-- The transitions of the tower are epimorphisms. -/
theorem epi_map {n m : ℕ} (h : n ≤ m) : Epi (T.map (homOfLE h).op) :=
  Cofork.IsColimit.epi (hc n m h)

/-- The inclusion `T r ⟶ T s` followed by the projection `T s ⟶ T (s - r)` is zero. -/
theorem inclusion_comp {r s : ℕ} (hrs : r < s) :
    inclusion ℓ T hzero hw hc hrs ≫ T.map (homOfLE (Nat.sub_le s r)).op = 0 := by
  have := epi_map ℓ T hw hc hrs.le
  rw [← cancel_epi (T.map (homOfLE hrs.le).op), map_inclusion_assoc, comp_zero]
  exact hw (s - r) s (Nat.sub_le s r)

include hflat in
/-- The inclusions `T r ⟶ T s` are monomorphisms. -/
theorem mono_inclusion {r s : ℕ} (hrs : r < s) : Mono (inclusion ℓ T hzero hw hc hrs) := by
  have hexactAt : ∀ t : ℕ, (heq : r + (s - r) = t) →
      (ShortComplex.mk (powSMul ℓ r (T.obj (op t))) (powSMul ℓ (s - r) (T.obj (op t)))
        (by rw [powSMul_comp_powSMul, heq, hzero])).Exact := by
    rintro t rfl
    exact hflat r (s - r)
  have hexact := hexactAt s (by omega)
  have hmono := hexact.mono_cokernelDesc
  let e := (hc r s hrs.le).coconePointUniqueUpToIso
    (cokernelIsCokernel (powSMul ℓ r (T.obj (op s))))
  have he : inclusion ℓ T hzero hw hc hrs = e.hom ≫ cokernel.desc _ _ (by
      rw [powSMul_comp_powSMul, Nat.add_sub_of_le hrs.le, hzero]) := by
    have := epi_map ℓ T hw hc hrs.le
    rw [← cancel_epi (T.map (homOfLE hrs.le).op), map_inclusion]
    have h1 : T.map (homOfLE hrs.le).op ≫ e.hom = cokernel.π _ :=
      (hc r s hrs.le).comp_coconePointUniqueUpToIso_hom
        (cokernelIsCokernel (powSMul ℓ r (T.obj (op s)))) WalkingParallelPair.one
    rw [reassoc_of% h1, cokernel.π_desc]
  rw [he]
  exact mono_comp _ _

include hflat in
/-- The rows `0 → T r → T s → T (s - r) → 0`. -/
theorem shortExact {r s : ℕ} (hrs : r < s) :
    (ShortComplex.mk (inclusion ℓ T hzero hw hc hrs) (T.map (homOfLE (Nat.sub_le s r)).op)
      (inclusion_comp ℓ T hzero hw hc hrs)).ShortExact := by
  have hepi := epi_map ℓ T hw hc hrs.le
  have hepi' := epi_map ℓ T hw hc (Nat.sub_le s r)
  have hmono := mono_inclusion ℓ T hzero hw hc hflat hrs
  refine { exact := ?_, mono_f := hmono, epi_g := hepi' }
  let S₁ := ShortComplex.mk (powSMul ℓ (s - r) (T.obj (op s)))
    (T.map (homOfLE (Nat.sub_le s r)).op) (hw (s - r) s (Nat.sub_le s r))
  have h₁ : S₁.Exact := S₁.exact_of_g_is_cokernel (hc (s - r) s (Nat.sub_le s r))
  let φ : S₁ ⟶ ShortComplex.mk (inclusion ℓ T hzero hw hc hrs)
      (T.map (homOfLE (Nat.sub_le s r)).op) (inclusion_comp ℓ T hzero hw hc hrs) :=
    { τ₁ := T.map (homOfLE hrs.le).op
      τ₂ := 𝟙 _
      τ₃ := 𝟙 _
      comm₁₂ := by
        change T.map (homOfLE hrs.le).op ≫ inclusion ℓ T hzero hw hc hrs =
          powSMul ℓ (s - r) (T.obj (op s)) ≫ 𝟙 _
        rw [Category.comp_id, map_inclusion]
      comm₂₃ := by
        change 𝟙 _ ≫ T.map (homOfLE (Nat.sub_le s r)).op =
          T.map (homOfLE (Nat.sub_le s r)).op ≫ 𝟙 _
        rw [Category.id_comp, Category.comp_id] }
  have : Epi φ.τ₁ := hepi
  have : IsIso φ.τ₂ := by change IsIso (𝟙 _); infer_instance
  have : Mono φ.τ₃ := by change Mono (𝟙 _); infer_instance
  exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).mp h₁

/-- The `ℓ`-divisible system on a tower whose transitions are cokernels of powers of `ℓ`. -/
def divisibleSystem : DivisibleSystem C ℓ :=
  DivisibleSystem.ofFlat T (fun h => inclusion ℓ T hzero hw hc h) hzero
    (fun h => inclusion_comp ℓ T hzero hw hc h)
    (fun h => shortExact ℓ T hzero hw hc hflat h) hflat

@[simp]
theorem divisibleSystem_tower : (divisibleSystem ℓ T hzero hw hc hflat).tower = T := rfl

end Generic

section Refinement

open PowerReductionRefinement

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]

/-- Multiplication by `ℓ ^ n` is the scalar action of `(ℓ : R) ^ n`. -/
theorem powSMul_eq_smul (ℓ n : ℕ) (X : C) : powSMul ℓ n X = ((ℓ : R) ^ n) • 𝟙 X := by
  rw [powSMul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

/-- Scalars differing by a unit annihilate the same morphisms. -/
theorem smul_comp_eq_zero_iff {X Y : C} {c d : R} (t : Rˣ) (h : c * t = d) (φ : X ⟶ Y) :
    (c • 𝟙 X) ≫ φ = 0 ↔ (d • 𝟙 X) ≫ φ = 0 := by
  simp only [Linear.smul_comp, Category.id_comp]
  rw [← h, mul_comm, mul_smul]
  exact t.isUnit.smul_eq_zero.symm

/-- Multiplying both maps of a short complex by units does not change exactness. -/
theorem exact_units_smul_iff (S : ShortComplex C) (t₁ t₂ : Rˣ)
    (w : ((t₁ : R) • S.f) ≫ ((t₂ : R) • S.g) = 0) :
    (ShortComplex.mk ((t₁ : R) • S.f) ((t₂ : R) • S.g) w).Exact ↔ S.Exact := by
  let e₁ : S.X₁ ≅ S.X₁ :=
    { hom := ((t₁⁻¹ : Rˣ) : R) • 𝟙 _
      inv := (t₁ : R) • 𝟙 _
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.inv_mul,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.mul_inv,
          one_smul] }
  let e₃ : S.X₃ ≅ S.X₃ :=
    { hom := (t₂ : R) • 𝟙 _
      inv := ((t₂⁻¹ : Rˣ) : R) • 𝟙 _
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.mul_inv,
          one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, Units.inv_mul,
          one_smul] }
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := S)
    (S₂ := ShortComplex.mk ((t₁ : R) • S.f) ((t₂ : R) • S.g) w) e₁ (Iso.refl _) e₃ ?_ ?_)).symm
  · change (((t₁⁻¹ : Rˣ) : R) • 𝟙 _) ≫ ((t₁ : R) • S.f) = S.f ≫ 𝟙 _
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id, smul_smul,
      Units.inv_mul, one_smul]
  · change 𝟙 _ ≫ ((t₂ : R) • S.g) = S.g ≫ ((t₂ : R) • 𝟙 _)
    rw [Category.id_comp, Linear.comp_smul, Category.comp_id]

/-- Exactness of a scalar short complex transfers along an isomorphism of objects. -/
theorem exact_scalar_of_iso {X Y : C} (e : X ≅ Y) (a b : R)
    (wX : (a • 𝟙 X) ≫ (b • 𝟙 X) = 0) (wY : (a • 𝟙 Y) ≫ (b • 𝟙 Y) = 0)
    (h : (ShortComplex.mk (a • 𝟙 X) (b • 𝟙 X) wX).Exact) :
    (ShortComplex.mk (a • 𝟙 Y) (b • 𝟙 Y) wY).Exact := by
  refine (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk e e e ?_ ?_)).mp h <;>
  · change e.hom ≫ (_ • 𝟙 Y) = (_ • 𝟙 X) ≫ e.hom
    rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]

variable (ϖ : R) (L : ℕᵒᵖ ⥤ C)

/-- A scalar kills the cokernel of its own action. -/
theorem smul_pow_cokernel_eq_zero {X : C} (c : R) : c • 𝟙 (cokernel (c • 𝟙 X)) = 0 := by
  rw [← cancel_epi (cokernel.π (c • 𝟙 X)), comp_zero, Linear.comp_smul, Category.comp_id,
    ← Category.id_comp (cokernel.π _), ← Linear.smul_comp, cokernel.condition]

/-- Degree `0` of the interpolated system is zero. -/
theorem isZero_refinedPowerSystem_zero : IsZero ((refinedPowerSystem ϖ L).obj (op 0)) := by
  change IsZero (cokernel (ϖ ^ 0 • 𝟙 (L.obj (op 0))))
  have : Epi (ϖ ^ 0 • 𝟙 (L.obj (op 0))) := by
    rw [pow_zero, one_smul]
    infer_instance
  exact isZero_cokernel_of_epi _

variable (hL : IsPowerCokernelSystem ϖ L (· + 1))

/-- The quotient of `L (k + 1)` by `ϖ ^ (k + 1)` is `L k`. -/
def refinedSuccIso (k : ℕ) : (refinedPowerSystem ϖ L).obj (op (k + 1)) ≅ L.obj (op k) :=
  (cokernelIsCokernel (ϖ ^ (k + 1) • 𝟙 (L.obj (op (k + 1))))).coconePointUniqueUpToIso
    (hL k (k + 1) (Nat.le_succ k)).choose_spec.some

include hL in
/-- Each degree of the interpolated system is zero or isomorphic to a level of `L`. -/
theorem refinedPowerSystem_obj_cases (N : ℕ) :
    IsZero ((refinedPowerSystem ϖ L).obj (op N)) ∨
      ∃ k, Nonempty ((refinedPowerSystem ϖ L).obj (op N) ≅ L.obj (op k)) := by
  cases N with
  | zero => exact Or.inl (isZero_refinedPowerSystem_zero ϖ L)
  | succ k => exact Or.inr ⟨k, ⟨refinedSuccIso ϖ L hL k⟩⟩

variable (hflatL : ∀ (k α β : ℕ) (w : (ϖ ^ α • 𝟙 (L.obj (op k))) ≫ (ϖ ^ β • 𝟙 (L.obj (op k))) = 0),
  α + β = k + 1 → (ShortComplex.mk _ _ w).Exact)

include hL hflatL in
/-- The exactness of multiplication by `ϖ ^ α` and `ϖ ^ β` passes to the interpolated system. -/
theorem refined_flat (N α β : ℕ) (hN : α + β = N)
    (w : (ϖ ^ α • 𝟙 ((refinedPowerSystem ϖ L).obj (op N))) ≫
      (ϖ ^ β • 𝟙 ((refinedPowerSystem ϖ L).obj (op N))) = 0) :
    (ShortComplex.mk _ _ w).Exact := by
  cases N with
  | zero => exact ShortComplex.exact_of_isZero_X₂ _ (isZero_refinedPowerSystem_zero ϖ L)
  | succ k =>
    let e := refinedSuccIso ϖ L hL k
    have wL : (ϖ ^ α • 𝟙 (L.obj (op k))) ≫ (ϖ ^ β • 𝟙 (L.obj (op k))) = 0 := by
      rw [← cancel_epi e.hom, comp_zero, ← Category.assoc]
      have h1 : ∀ c : R, e.hom ≫ (c • 𝟙 (L.obj (op k))) =
          (c • 𝟙 ((refinedPowerSystem ϖ L).obj (op (k + 1)))) ≫ e.hom := by
        intro c
        rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp]
      rw [h1, Category.assoc, h1, ← Category.assoc, w, zero_comp]
    exact exact_scalar_of_iso e.symm _ _ wL w (hflatL k α β wL hN)

/-- Multiplication by `e` is monotone. -/
theorem mul_monotone (e : ℕ) : Monotone (e * ·) := fun _ _ h => Nat.mul_le_mul_left e h

/-- The interpolated system read off at the multiples of `e`. -/
def tower (e : ℕ) : ℕᵒᵖ ⥤ C := (mul_monotone e).functor.op ⋙ refinedPowerSystem ϖ L

/-- If `c` is associated to `ϖ ^ e`, then `c ^ n` is associated to `ϖ ^ (e * n)`. -/
theorem exists_unit_pow {c : R} {e : ℕ} (he : Associated c (ϖ ^ e)) (n : ℕ) :
    ∃ t : Rˣ, c ^ n * t = ϖ ^ (e * n) := by
  obtain ⟨u, hu⟩ := he
  exact ⟨u ^ n, by rw [Units.val_pow_eq_pow_val, ← mul_pow, hu, pow_mul]⟩

/-- Exactness of a short complex depends only on its maps. -/
theorem exact_of_eq {X₁ X₂ X₃ : C} {f f' : X₁ ⟶ X₂} {g g' : X₂ ⟶ X₃} (w : f ≫ g = 0)
    (w' : f' ≫ g' = 0) (hf : f = f') (hg : g = g') (h : (ShortComplex.mk f g w).Exact) :
    (ShortComplex.mk f' g' w').Exact := by
  subst hf hg
  exact h

variable (ℓ e : ℕ) (he : Associated (ℓ : R) (ϖ ^ e))

include he in
/-- `ℓ ^ m` kills degree `m` of the tower. -/
theorem tower_powSMul_eq_zero (m : ℕ) : powSMul ℓ m ((tower ϖ L e).obj (op m)) = 0 := by
  obtain ⟨t, ht⟩ := exists_unit_pow ϖ he m
  rw [powSMul_eq_smul (R := R)]
  have h0 : (ϖ ^ (e * m) • 𝟙 ((tower ϖ L e).obj (op m))) ≫ 𝟙 _ = 0 := by
    rw [Category.comp_id]
    exact smul_pow_cokernel_eq_zero (X := L.obj (op (e * m))) _
  simpa using (smul_comp_eq_zero_iff t ht (𝟙 _)).mpr h0

include he hL in
/-- `ℓ ^ n` composed with the transition from degree `m` to degree `n` is zero. -/
theorem tower_map_eq_zero (n m : ℕ) (h : n ≤ m) :
    powSMul ℓ n ((tower ϖ L e).obj (op m)) ≫ (tower ϖ L e).map (homOfLE h).op = 0 := by
  obtain ⟨t, ht⟩ := exists_unit_pow ϖ he n
  obtain ⟨w, -⟩ := refinedPowerSystem_isPowerCokernelSystem ϖ L (fun n => n.le_succ) hL
    (e * n) (e * m) (mul_monotone e h)
  rw [powSMul_eq_smul (R := R)]
  exact (smul_comp_eq_zero_iff t ht _).mpr w

/-- The transitions of the tower are cokernels of powers of `ℓ`. -/
def towerIsColimit (n m : ℕ) (h : n ≤ m) :
    IsColimit (CokernelCofork.ofπ _ (tower_map_eq_zero ϖ L hL ℓ e he n m h)) :=
  CokernelCofork.isColimitOfIsColimitOfIff'
    (refinedPowerSystem_isPowerCokernelSystem ϖ L (fun n => n.le_succ) hL
      (e * n) (e * m) (mul_monotone e h)).choose_spec.some _ (fun W φ => by
        obtain ⟨t, ht⟩ := exists_unit_pow ϖ he n
        rw [powSMul_eq_smul (R := R)]
        exact (smul_comp_eq_zero_iff t ht φ).symm)

include he hL hflatL in
/-- Multiplication by `ℓ ^ a` and by `ℓ ^ b` is exact on degree `a + b` of the tower. -/
theorem tower_flat (a b : ℕ) :
    (ShortComplex.mk (powSMul ℓ a ((tower ϖ L e).obj (op (a + b))))
      (powSMul ℓ b ((tower ϖ L e).obj (op (a + b))))
      (by rw [powSMul_comp_powSMul, tower_powSMul_eq_zero ϖ L ℓ e he])).Exact := by
  obtain ⟨t₁, ht₁⟩ := exists_unit_pow ϖ he a
  obtain ⟨t₂, ht₂⟩ := exists_unit_pow ϖ he b
  have wϖ : (ϖ ^ (e * a) • 𝟙 ((tower ϖ L e).obj (op (a + b)))) ≫
      (ϖ ^ (e * b) • 𝟙 ((tower ϖ L e).obj (op (a + b)))) = 0 := by
    rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul, ← pow_add, ← mul_add]
    exact smul_pow_cokernel_eq_zero (X := L.obj (op (e * (a + b)))) _
  have h1 := refined_flat ϖ L hL hflatL (e * (a + b)) (e * a) (e * b) (by ring) wϖ
  let S := ShortComplex.mk (powSMul ℓ a ((tower ϖ L e).obj (op (a + b))))
      (powSMul ℓ b ((tower ϖ L e).obj (op (a + b))))
      (by rw [powSMul_comp_powSMul, tower_powSMul_eq_zero ϖ L ℓ e he])
  have hf : ϖ ^ (e * a) • 𝟙 ((tower ϖ L e).obj (op (a + b))) = (t₁ : R) • S.f := by
    change _ = (t₁ : R) • powSMul ℓ a _
    rw [powSMul_eq_smul (R := R), smul_smul, mul_comm (t₁ : R), ht₁]
  have hg : ϖ ^ (e * b) • 𝟙 ((tower ϖ L e).obj (op (a + b))) = (t₂ : R) • S.g := by
    change _ = (t₂ : R) • powSMul ℓ b _
    rw [powSMul_eq_smul (R := R), smul_smul, mul_comm (t₂ : R), ht₂]
  have w' : ((t₁ : R) • S.f) ≫ ((t₂ : R) • S.g) = 0 := by rw [← hf, ← hg]; exact wϖ
  exact (exact_units_smul_iff S t₁ t₂ w').mp (exact_of_eq wϖ w' hf hg h1)

/-- The `ℓ`-divisible system carried by the interpolated system at the multiples of `e`,
where `ℓ` is associated to `ϖ ^ e`. -/
def towerDivisibleSystem : DivisibleSystem C ℓ :=
  divisibleSystem ℓ (tower ϖ L e) (tower_powSMul_eq_zero ϖ L ℓ e he)
    (tower_map_eq_zero ϖ L hL ℓ e he) (towerIsColimit ϖ L hL ℓ e he)
    (tower_flat ϖ L hL hflatL ℓ e he)

@[simp]
theorem towerDivisibleSystem_tower :
    (towerDivisibleSystem ϖ L hL hflatL ℓ e he).tower = tower ϖ L e := rfl

omit [Linear R C] in
/-- For `e > 0`, multiplication by `e` dominates the identity. -/
theorem mul_monotone_le {e : ℕ} (he0 : 0 < e) (n : ℕ) : n ≤ e * n :=
  Nat.le_mul_of_pos_left n he0

/-- After applying a functor, the limit of the original system agrees with the limit of the
interpolated system read off at the multiples of `e`. -/
def towerLimitIso {e : ℕ} (he0 : 0 < e) {D : Type*} [Category D] [HasLimitsOfShape ℕᵒᵖ D]
    (F : C ⥤ D) : limit (L ⋙ F) ≅ limit (tower ϖ L e ⋙ F) := by
  have : (mul_monotone e).functor.op.Initial :=
    initial_of_le_reindex (mul_monotone e) (mul_monotone_le he0)
  exact refinedPowerLimitIso ϖ L (r := (· + 1)) (fun _ _ h => Nat.add_le_add_right h 1)
      (fun n => n.le_succ) hL F ≪≫
    (Functor.Initial.limitIso (mul_monotone e).functor.op (refinedPowerSystem ϖ L ⋙ F)).symm ≪≫
    HasLimit.isoOfNatIso (Functor.associator _ _ _).symm

end Refinement

end Langlands.Cohomology.PowerReductionDivisible
