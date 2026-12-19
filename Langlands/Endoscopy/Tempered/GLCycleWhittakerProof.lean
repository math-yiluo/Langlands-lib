import Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement

/-!
# Proof of the stability of Whittaker data on twisted cyclic products

This file proves `Langlands.Endoscopy.Tempered.GLCycleWhittakerStatement`.

A homomorphism `η` of `H^{m+1}` of the form `η g i = φᵢ (g (π i))`, with `π` a
permutation of the factors and `φᵢ` endomorphisms of `H`, preserves a product datum
`(N^{m+1}, χ^{⊠(m+1)})` exactly when every `φᵢ` preserves `(N, χ)`
(`preservesCharacter_pi`): testing on elements supported on a single factor gives one
direction, and reindexing the product by `π` the other.  The two cyclic shifts have
`φᵢ = θ` at one index and the identity elsewhere, the reversal has every `φᵢ` the
identity.  For `GL(n, E)` the standard datum is preserved by the entrywise automorphism
`σ` because `σ` fixes `0` and `1` and commutes with the superdiagonal sum, and by
`glTwist` through `Langlands.Endoscopy.entrywiseCharacter_upperTwist`.
-/

namespace Langlands.Endoscopy.Tempered

open BaseChange GeneralLinear Whittaker HarmonicAnalysis

universe u v w

section Generic

variable {H : Type u} [Group H]

theorem mem_cycleSubgroup {N : Subgroup H} {m : ℕ} {g : Fin (m + 1) → H} :
    g ∈ cycleSubgroup N m ↔ ∀ i, g i ∈ N :=
  ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

theorem mulSingle_mem_cycleSubgroup {N : Subgroup H} {m : ℕ} (j : Fin (m + 1)) (x : H) :
    Pi.mulSingle j x ∈ cycleSubgroup N m ↔ x ∈ N := by
  rw [mem_cycleSubgroup]
  constructor
  · intro h
    simpa using h j
  · intro h i
    by_cases hi : i = j
    · subst hi
      simpa using h
    · rw [Pi.mulSingle_eq_of_ne hi]
      exact one_mem N

theorem cycleCharacter_apply (N : Subgroup H) (m : ℕ) (χ : N →* ℂˣ) (u : cycleSubgroup N m) :
    cycleCharacter N m χ u = ∏ i, χ ⟨u.val i, mem_cycleSubgroup.mp u.prop i⟩ := by
  simp only [cycleCharacter, MonoidHom.finsetProd_apply, MonoidHom.comp_apply]
  rfl

theorem cycleCharacter_mulSingle (N : Subgroup H) (m : ℕ) (χ : N →* ℂˣ) (j : Fin (m + 1))
    (x : N) (h : Pi.mulSingle j x.val ∈ cycleSubgroup N m) :
    cycleCharacter N m χ ⟨Pi.mulSingle j x.val, h⟩ = χ x := by
  rw [cycleCharacter_apply, Finset.prod_eq_single j]
  · exact congrArg χ (Subtype.ext (by exact Pi.mulSingle_eq_same (M := fun _ => H) j x.val))
  · intro i _ hi
    have h1 : ∀ hm, (⟨Pi.mulSingle (M := fun _ => H) j x.val i, hm⟩ : N) = 1 := fun hm => by
      apply Subtype.ext
      exact Pi.mulSingle_eq_of_ne (M := fun _ => H) hi x.val
    change χ ⟨Pi.mulSingle (M := fun _ => H) j x.val i, _⟩ = 1
    rw [h1, map_one]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem preservesCharacter_id (N : Subgroup H) (χ : N →* ℂˣ) :
    PreservesCharacter (MonoidHom.id H) N χ :=
  ⟨Subgroup.comap_id N, fun _ _ => rfl⟩

/-- A homomorphism acting on `H^{m+1}` through a permutation `π` of the factors and an
endomorphism `φ i` of each factor preserves the product datum exactly when every `φ i`
preserves `(N, χ)`. -/
theorem preservesCharacter_pi {m : ℕ} (η : (Fin (m + 1) → H) →* (Fin (m + 1) → H))
    (φ : Fin (m + 1) → H →* H) (π : Equiv.Perm (Fin (m + 1)))
    (hη : ∀ g i, η g i = φ i (g (π i))) (N : Subgroup H) (χ : N →* ℂˣ) :
    PreservesCharacter η (cycleSubgroup N m) (cycleCharacter N m χ) ↔
      ∀ i, PreservesCharacter (φ i) N χ := by
  have hsingle : ∀ i (x : H), η (Pi.mulSingle (π i) x) = Pi.mulSingle i (φ i x) := by
    intro i x
    funext k
    rw [hη]
    by_cases hk : k = i
    · subst hk
      simp
    · have hπ : π k ≠ π i := fun h => hk (π.injective h)
      rw [Pi.mulSingle_eq_of_ne hπ, Pi.mulSingle_eq_of_ne hk, map_one]
  constructor
  · rintro ⟨hcomap, hchar⟩ i
    refine ⟨?_, fun x hx => ?_⟩
    · ext x
      have h := SetLike.ext_iff.mp hcomap (Pi.mulSingle (π i) x)
      rw [Subgroup.mem_comap, hsingle, mulSingle_mem_cycleSubgroup,
        mulSingle_mem_cycleSubgroup] at h
      exact h
    · have hu : Pi.mulSingle (π i) x.val ∈ cycleSubgroup N m :=
        (mulSingle_mem_cycleSubgroup _ _).mpr x.prop
      have hv : η (Pi.mulSingle (π i) x.val) ∈ cycleSubgroup N m := by
        rw [hsingle, mulSingle_mem_cycleSubgroup]
        exact hx
      have hv' : Pi.mulSingle i (⟨φ i x.val, hx⟩ : N).val ∈ cycleSubgroup N m :=
        (mulSingle_mem_cycleSubgroup _ _).mpr hx
      have key := hchar ⟨_, hu⟩ hv
      rw [cycleCharacter_mulSingle] at key
      have lhs : cycleCharacter N m χ ⟨η (Pi.mulSingle (π i) x.val), hv⟩ =
          χ ⟨φ i x.val, hx⟩ := by
        rw [show (⟨η (Pi.mulSingle (π i) x.val), hv⟩ : cycleSubgroup N m) =
            ⟨Pi.mulSingle i (⟨φ i x.val, hx⟩ : N).val, hv'⟩ from Subtype.ext (hsingle i x.val)]
        exact cycleCharacter_mulSingle N m χ i ⟨φ i x.val, hx⟩ hv'
      exact lhs.symm.trans key
  · intro h
    have hmem : ∀ i (y : H), φ i y ∈ N ↔ y ∈ N := fun i y =>
      SetLike.ext_iff.mp (h i).1 y
    refine ⟨?_, fun u hu => ?_⟩
    · ext g
      rw [Subgroup.mem_comap, mem_cycleSubgroup, mem_cycleSubgroup]
      simp only [hη, hmem]
      exact ⟨fun h j => by simpa using h (π.symm j), fun h i => h (π i)⟩
    · rw [cycleCharacter_apply, cycleCharacter_apply]
      have e : ∀ i, χ ⟨(η u.val) i, mem_cycleSubgroup.mp hu i⟩ =
          χ ⟨u.val (π i), mem_cycleSubgroup.mp u.prop (π i)⟩ := by
        intro i
        have hi : φ i (u.val (π i)) ∈ N := hη u.val i ▸ mem_cycleSubgroup.mp hu i
        calc χ ⟨(η u.val) i, mem_cycleSubgroup.mp hu i⟩ = χ ⟨φ i (u.val (π i)), hi⟩ :=
              congrArg χ (Subtype.ext (hη u.val i))
          _ = χ ⟨u.val (π i), mem_cycleSubgroup.mp u.prop (π i)⟩ :=
              (h i).2 ⟨u.val (π i), mem_cycleSubgroup.mp u.prop (π i)⟩ hi
      rw [Finset.prod_congr rfl fun i _ => e i]
      exact Equiv.prod_comp π fun j => χ ⟨u.val j, mem_cycleSubgroup.mp u.prop j⟩

theorem ite_monoidHom_apply (c : Prop) [Decidable c] (θ : H →* H) (x : H) :
    (if c then θ else MonoidHom.id H) x = if c then θ x else x := by
  split_ifs <;> rfl

theorem forall_preservesCharacter_ite {m : ℕ} (i₀ : Fin (m + 1)) (θ : H →* H)
    (N : Subgroup H) (χ : N →* ℂˣ) :
    (∀ i, PreservesCharacter (if i = i₀ then θ else MonoidHom.id H) N χ) ↔
      PreservesCharacter θ N χ := by
  constructor
  · intro h
    simpa using h i₀
  · intro h i
    by_cases hi : i = i₀
    · simpa [hi] using h
    · simpa [hi] using preservesCharacter_id N χ

theorem preservesCharacter_cycleShift_iff (θ : H →* H) (N : Subgroup H) (χ : N →* ℂˣ)
    (m : ℕ) :
    PreservesCharacter (cycleShift θ m) (cycleSubgroup N m) (cycleCharacter N m χ) ↔
      PreservesCharacter θ N χ :=
  (preservesCharacter_pi (cycleShift θ m) (fun i => if i = Fin.last m then θ else MonoidHom.id H)
    (finRotate (m + 1)) (fun g i => by rw [ite_monoidHom_apply, cycleShift_apply]) N χ).trans
    (forall_preservesCharacter_ite (Fin.last m) θ N χ)

theorem preservesCharacter_kmswShift_iff (θ : H →* H) (N : Subgroup H) (χ : N →* ℂˣ)
    (m : ℕ) :
    PreservesCharacter (kmswShift θ m) (cycleSubgroup N m) (cycleCharacter N m χ) ↔
      PreservesCharacter θ N χ :=
  (preservesCharacter_pi (kmswShift θ m) (fun i => if i = 0 then θ else MonoidHom.id H)
    (finRotate (m + 1)).symm (fun g i => by rw [ite_monoidHom_apply]; rfl) N χ).trans
    (forall_preservesCharacter_ite 0 θ N χ)

theorem preservesCharacter_cycleReverse (N : Subgroup H) (χ : N →* ℂˣ) (m : ℕ) :
    PreservesCharacter (cycleReverse m) (cycleSubgroup N m) (cycleCharacter N m χ) :=
  (preservesCharacter_pi (cycleReverse m) (fun _ => MonoidHom.id H) Fin.revPerm
    (fun _ _ => rfl) N χ).mpr fun _ => preservesCharacter_id N χ

end Generic

section GeneralLinearCase

variable {F : Type v} {E : Type w} [Field F] [Field E] [Algebra F E]

theorem entrywiseAut_mem_upper_iff (σ : E ≃ₐ[F] E) {n : ℕ} (g : GeneralLinear n E) :
    entrywiseAut σ n g ∈ upperUnipotent n E ↔ g ∈ upperUnipotent n E := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have h := h1 hij
      change σ (g.val i j) = 0 at h
      exact (map_eq_zero_iff σ σ.injective).mp h
    · have h := h2 i
      rw [entrywiseAut_apply_apply] at h
      exact (map_eq_one_iff σ σ.injective).mp h
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · change σ (g.val i j) = 0
      rw [h1 hij, map_zero]
    · rw [entrywiseAut_apply_apply, h2 i, map_one]

theorem preservesCharacter_entrywiseAut (σ : E ≃ₐ[F] E) (ψ : AddChar E ℂ)
    (hψ : ∀ x, ψ (σ x) = ψ x) (n : ℕ) :
    PreservesCharacter (entrywiseAut σ n).toMonoidHom (upperUnipotent n E)
      (entrywiseCharacter ψ n) := by
  refine ⟨?_, fun u hu => ?_⟩
  · ext g
    exact entrywiseAut_mem_upper_iff σ g
  · cases n with
    | zero => rfl
    | succ k =>
      apply Units.ext
      rw [entrywiseCharacter_apply_sum, entrywiseCharacter_apply_sum]
      change ψ (∑ i : Fin k, σ (u.val.val i.castSucc i.succ)) = _
      rw [← map_sum σ, hψ]

theorem preservesCharacter_glTwist (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (ψ : AddChar E ℂ)
    (hψ : ∀ x, ψ (σ x) = ψ x) (n : ℕ) :
    PreservesCharacter (glTwist σ n hσ).toMonoidHom (upperUnipotent n E)
      (entrywiseCharacter ψ n) := by
  refine ⟨?_, fun u hu => ?_⟩
  · ext g
    rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom]
    constructor
    · intro h
      simpa using glTwist_mem_upper σ hσ ⟨_, h⟩
    · intro h
      exact glTwist_mem_upper σ hσ ⟨g, h⟩
  · have e : (⟨(glTwist σ n hσ).toMonoidHom u.val, hu⟩ : upperUnipotent n E) =
        upperTwist σ hσ n u := Subtype.ext rfl
    rw [e]
    exact entrywiseCharacter_upperTwist σ hσ ψ hψ u

theorem preservesCharacter_gl (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n m : ℕ) (ψ : AddChar E ℂ)
    (hψ : ∀ x, ψ (σ x) = ψ x) (θ : GeneralLinear n E →* GeneralLinear n E)
    (hθ : θ ∈ ({MonoidHom.id (GeneralLinear n E), (entrywiseAut σ n).toMonoidHom,
          (glTwist σ n hσ).toMonoidHom} : Set (GeneralLinear n E →* GeneralLinear n E))) :
    PreservesCharacter θ (upperUnipotent n E) (entrywiseCharacter ψ n) ∧
      PreservesCharacter (cycleShift θ m) (cycleSubgroup (upperUnipotent n E) m)
        (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n)) ∧
      PreservesCharacter (kmswShift θ m) (cycleSubgroup (upperUnipotent n E) m)
        (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n)) ∧
      PreservesCharacter (cycleReverse m) (cycleSubgroup (upperUnipotent n E) m)
        (cycleCharacter (upperUnipotent n E) m (entrywiseCharacter ψ n)) := by
  have h : PreservesCharacter θ (upperUnipotent n E) (entrywiseCharacter ψ n) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hθ
    rcases hθ with rfl | rfl | rfl
    · exact preservesCharacter_id _ _
    · exact preservesCharacter_entrywiseAut σ ψ hψ n
    · exact preservesCharacter_glTwist σ hσ ψ hψ n
  exact ⟨h, (preservesCharacter_cycleShift_iff θ _ _ m).mpr h,
    (preservesCharacter_kmswShift_iff θ _ _ m).mpr h, preservesCharacter_cycleReverse _ _ m⟩

end GeneralLinearCase

theorem glCycleWhittaker : GLCycleWhittakerStatement.{u, v, w} := by
  refine ⟨fun H _ θ N χ m => ⟨preservesCharacter_cycleShift_iff θ N χ m,
    preservesCharacter_kmswShift_iff θ N χ m, preservesCharacter_cycleReverse N χ m⟩, ?_, ?_⟩
  · intro F E _ _ _ σ hσ n m ψ hψ θ hθ
    exact preservesCharacter_gl σ hσ n m ψ hψ θ hθ
  · intro F E _ _ _ _ _ _ _ _ _ σ hσ n m ψ θ hθ
    have hψ : ∀ x, ψ.tracePullback.complex (σ x) = ψ.tracePullback.complex x := by
      intro x
      rw [UnitaryAdditiveCharacter.complex_apply, UnitaryAdditiveCharacter.complex_apply,
        UnitaryAdditiveCharacter.tracePullback_apply,
        UnitaryAdditiveCharacter.tracePullback_apply, Algebra.trace_eq_of_algEquiv]
    rw [← entrywiseCharacter_eq_standardCharacter]
    exact preservesCharacter_gl σ hσ (n + 1) m ψ.tracePullback.complex hψ θ hθ

end Langlands.Endoscopy.Tempered
