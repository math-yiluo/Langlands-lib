import Langlands.Endoscopy.TransferFactor.RootProductStatement
import Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence
import Mathlib.NumberTheory.NumberField.ProductFormula

/-! # Langlands–Shelstad products of the root and discriminant factors -/

noncomputable section

open Langlands.Global Langlands.ClassFieldTheory.Global Multiplicative
open scoped Classical

namespace Langlands.Endoscopy.TransferFactor.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u w

namespace RootProof

private lemma finite_product {I J : Type*} (s : Finset J) (f : I → J → ℂ)
    (hf : ∀ j ∈ s, HasFiniteProduct (fun i => f i j) 1) :
    HasFiniteProduct (fun i => ∏ j ∈ s, f i j) 1 := by
  induction s using Finset.induction_on with
  | empty => simp [HasFiniteProduct, Function.HasFiniteMulSupport]
  | @insert j s hj ih =>
    have ha := hf j (Finset.mem_insert_self j s)
    have hb := ih (fun k hk => hf k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hj]
    exact ⟨ha.1.mul hb.1, (finprod_mul_distrib ha.1 hb.1).trans (by rw [ha.2, hb.2, one_mul])⟩

variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] {X : Type w} [AddCommGroup X]
    {ρ : Representation ℤ (L ≃ₐ[F] L) X} {R RH : Finset X}
    {γ : Multiplicative X →* Lˣ} {a : X → Lˣ}

private lemma local_data (ha : IsGlobalADatum ρ R a) (hγ : IsRationalPoint ρ γ)
    {v : Places F} (b : Above F L v) : letI := b.base
    IsADatum (localAction ρ b) R (localA b a) ∧
    IsRationalPoint (localAction ρ b) (localPoint b γ) := by
  let _ := b.base
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro σ α hα
    change algebraMap L (Completion L b.place) (a (ρ (b.restrict σ) α) : L) =
      σ (algebraMap L (Completion L b.place) (a α : L))
    rw [ha.galois _ _ hα, b.restrict_apply]
  · intro α hα
    change algebraMap L (Completion L b.place) (a (-α) : L) =
      -algebraMap L (Completion L b.place) (a α : L)
    rw [ha.neg _ hα, map_neg]
  · intro σ α
    change algebraMap L (Completion L b.place) (γ (ofAdd (ρ (b.restrict σ) α)) : L) =
      σ (algebraMap L (Completion L b.place) (γ (ofAdd α) : L))
    rw [hγ, b.restrict_apply]

section Orbits

local notation "mkG" => Quotient.mk (orbitSetoid ρ)

private lemma out_mem {M N : Type*} [Field M] [Field N] [Algebra M N]
    (r : Representation ℤ (N ≃ₐ[M] N) X) (T : Finset X)
    (ht : ∀ σ α, α ∈ T → r σ α ∈ T) (Q : Quotient (orbitSetoid r)) :
    Q ∈ orbits r T ↔ Q.out ∈ T := by
  unfold orbits
  rw [Finset.mem_image]
  constructor
  · rintro ⟨α, hα, he⟩
    have hq : Quotient.mk (orbitSetoid r) Q.out = Quotient.mk (orbitSetoid r) α := by
      rw [he, Quotient.out_eq]
    obtain ⟨σ, hσ⟩ : ∃ σ, r σ α = Q.out := Quotient.exact hq
    exact hσ ▸ ht σ α hα
  · exact fun h => ⟨Q.out, h, Quotient.out_eq Q⟩

omit [NumberField F] [NumberField L] in
private lemma diff_mem (hR : IsGaloisRootSet ρ R) (hH : IsGaloisRootSet ρ RH)
    (σ : L ≃ₐ[F] L) (α : X) (ha : α ∈ R \ RH) : ρ σ α ∈ R \ RH := by
  obtain ⟨h, hn⟩ := Finset.mem_sdiff.mp ha
  refine Finset.mem_sdiff.mpr ⟨hR.galois_mem σ α h, fun hh => hn ?_⟩
  simpa only [Representation.inv_self_apply] using hH.galois_mem σ⁻¹ _ hh

private lemma same_fiber (hR : IsGaloisRootSet ρ R) (hH : IsGaloisRootSet ρ RH)
    {v : Places F} (b : Above F L v) (O : Quotient (orbitSetoid ρ))
    (hO : O ∈ orbits ρ (R \ RH)) : letI := b.base
    (orbits (localAction ρ b) (R \ RH)).filter (fun Q => mkG Q.out = O) =
      orbits (localAction ρ b) (R.filter fun β => mkG β = mkG O.out) := by
  let _ := b.base
  have ht : ∀ σ α, α ∈ R \ RH → localAction ρ b σ α ∈ R \ RH :=
    fun σ => diff_mem hR hH (b.restrict σ)
  have hα := (out_mem ρ _ (diff_mem hR hH) O).mp hO
  have hr : ∀ σ α, α ∈ R.filter (fun β => mkG β = mkG O.out) →
      localAction ρ b σ α ∈ R.filter (fun β => mkG β = mkG O.out) := by
    intro σ α h
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨hR.galois_mem (b.restrict σ) α h₁,
      (Quotient.sound (s := orbitSetoid ρ) ⟨b.restrict σ, rfl⟩).trans h₂⟩
  ext Q
  rw [Finset.mem_filter, out_mem _ _ ht, out_mem _ _ hr, Finset.mem_filter]
  constructor
  · exact fun ⟨hq, he⟩ => ⟨(Finset.mem_sdiff.mp hq).1, he.trans (Quotient.out_eq O).symm⟩
  · rintro ⟨-, he⟩
    obtain ⟨σ, hσ⟩ : ∃ σ, ρ σ O.out = Q.out := Quotient.exact he
    exact ⟨hσ ▸ diff_mem hR hH σ _ hα, he.trans (Quotient.out_eq O)⟩

private def argUnit (a : X → Lˣ) (γ : Multiplicative X →* Lˣ) (α : X) : Lˣ :=
  if h : rootArgument a γ α = 0 then 1 else Units.mk0 _ h

omit [NumberField L] in
private lemma arg_val (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) {α : X} (hα : α ∈ R) :
    (argUnit a γ α : L) = rootArgument a γ α := by
  have h : rootArgument a γ α ≠ 0 := div_ne_zero (sub_ne_zero.mpr (hreg α hα)) (a α).ne_zero
  rw [argUnit, dite_eq_right h]
  rfl

private lemma coord_diag (v : Places L) (x : Lˣ) :
    (coordinate L v (diagonalUnits L x) : Completion L v) =
      algebraMap L (Completion L v) (x : L) := by
  cases v <;> rfl

omit [NumberField F] in
private lemma aut_diag (σ : L ≃ₐ[F] L) (x : Lˣ) :
    relativeIdeleAut F L σ (diagonalUnits L x) =
      diagonalUnits L (Units.map σ.toRingEquiv.toMonoidHom x) :=
  relativeIdeleAut_unitEmbedding F L σ x

private lemma chi_component (ha : IsGlobalADatum ρ R a) (hγ : IsRationalPoint ρ γ)
    (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) {α β : X} (hα : α ∈ R) (he : mkG β = mkG α)
    {v : Places F} (b : Above F L v) (χ : X → (Completion L b.place)ˣ → ℂˣ) :
    chiValue (χ β) (rootArgument (localA b a) (localPoint b γ) β) =
      (χ β (coordinate L b.place (relativeIdeleAut F L (transporter ρ α β)
        (diagonalUnits L (argUnit a γ α)))) : ℂ) := by
  have ex : ∃ σ, ρ σ α = β := Quotient.exact he
  have ht : ρ (transporter ρ α β) α = β := by rw [transporter, dite_eq_left ex]; exact ex.choose_spec
  let y := coordinate L b.place (relativeIdeleAut F L (transporter ρ α β)
    (diagonalUnits L (argUnit a γ α)))
  have hy : (y : Completion L b.place) = rootArgument (localA b a) (localPoint b γ) β := by
    unfold y
    rw [aut_diag, coord_diag]
    change algebraMap L (Completion L b.place) (transporter ρ α β (argUnit a γ α : L)) = _
    rw [arg_val hreg hα, ← rootArgument_galois ha hγ _ hα, ht]
    simp only [rootArgument, map_div₀, map_sub, map_one]
    rfl
  rw [← hy, chiValue, dite_eq_right y.ne_zero,
    show Units.mk0 (y : Completion L b.place) y.ne_zero = y from Units.ext rfl]

private lemma local_delta (hR : IsGaloisRootSet ρ R) (hH : IsGaloisRootSet ρ RH)
    (ha : IsGlobalADatum ρ R a) (hγ : IsRationalPoint ρ γ)
    (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) {v : Places F} (b : Above F L v)
    (χ : X → (Completion L b.place)ˣ → ℂˣ) : letI := b.base
    deltaII (localAction ρ b) R RH (localA b a) χ (localPoint b γ) =
      ∏ O ∈ orbits ρ (R \ RH), componentProduct ρ b R χ O.out (diagonalUnits L (argUnit a γ O.out)) := by
  let _ := b.base
  have ht : ∀ σ α, α ∈ R \ RH → localAction ρ b σ α ∈ R \ RH :=
    fun σ => diff_mem hR hH (b.restrict σ)
  have hm : ∀ Q ∈ orbits (localAction ρ b) (R \ RH), mkG Q.out ∈ orbits ρ (R \ RH) := by
    intro Q hQ
    exact Finset.mem_image_of_mem _ ((out_mem _ _ ht Q).mp hQ)
  unfold deltaII
  rw [← Finset.prod_fiberwise_of_maps_to (g := fun Q => mkG Q.out) hm]
  refine Finset.prod_congr rfl fun O hO => ?_
  have hα := (Finset.mem_sdiff.mp ((out_mem ρ _ (diff_mem hR hH) O).mp hO)).1
  unfold componentProduct
  rw [← same_fiber hR hH b O hO]
  refine Finset.prod_congr rfl fun Q hQ => chi_component ha hγ hreg hα ?_ b χ
  exact (Finset.mem_filter.mp hQ).2.trans (Quotient.out_eq O).symm

private lemma prod_deltaII (hR : IsGaloisRootSet ρ R) (hH : IsGaloisRootSet ρ RH)
    (ha : IsGlobalADatum ρ R a) (hγ : IsRationalPoint ρ γ) (hreg : ∀ α ∈ R, rootValue γ α ≠ 1)
    {b : ∀ v, Above F L v} {χ : X → Ideles L → ℂˣ}
    {χv : ∀ v, X → (Completion L (b v).place)ˣ → ℂˣ}
    (hχ : IsGlobalChiDatum ρ R χ) (hv : IsChiLocalization ρ b R χ χv) :
    HasFiniteProduct (fun v => letI := (b v).base
      deltaII (localAction ρ (b v)) R RH (localA (b v) a) (χv v) (localPoint (b v) γ)) 1 := by
  have heq : (fun v => letI := (b v).base
      deltaII (localAction ρ (b v)) R RH (localA (b v) a) (χv v) (localPoint (b v) γ)) =
      (fun v => ∏ O ∈ orbits ρ (R \ RH), componentProduct ρ (b v) R (χv v) O.out
        (diagonalUnits L (argUnit a γ O.out))) :=
    funext fun v => local_delta hR hH ha hγ hreg (b v) (χv v)
  rw [heq]
  refine finite_product (orbits ρ (R \ RH)) (fun v O => componentProduct ρ (b v) R (χv v) O.out
      (diagonalUnits L (argUnit a γ O.out))) ?_
  intro O hO
  have hα := (Finset.mem_sdiff.mp ((out_mem ρ _ (diff_mem hR hH) O).mp hO)).1
  have hfield : argUnit a γ O.out ∈ rootFieldUnits ρ O.out := by
    intro σ hσ
    rw [arg_val hreg hα, ← rootArgument_galois ha hγ σ hα, hσ]
  have hi : RootIdele ρ O.out (diagonalUnits L (argUnit a γ O.out)) := by
    intro σ hσ
    rw [aut_diag]
    exact congrArg (diagonalUnits L) (Units.ext (hfield σ hσ))
  obtain ⟨hs, hp⟩ := hv.components _ hα _ hi
  rw [hχ.principal _ hα _ hfield, Units.val_one] at hp
  exact ⟨hs, hp⟩

end Orbits

private def normalized (x : F) (v : Places F) : ℝ :=
  completionAbs F v (algebraMap F (Completion F v) x) ^ placePower v

private lemma normalized_infinite (x : F) (v : InfinitePlace F) :
    normalized x (.inl v) = v x ^ v.mult := by
  change ‖algebraMap F (InfiniteCompletion F v) x‖ ^ v.mult = _
  rw [NumberField.InfinitePlace.Completion.algebraMap_apply]
  rw [← (WithAbs.equiv v.1).apply_symm_apply x]
  exact congrArg (fun z : ℝ => z ^ v.mult)
    (NumberField.InfinitePlace.Completion.norm_coe (v := v) _)

private lemma normalized_finite (x : F) (v : FinitePlace F) :
    normalized x (.inr v) = NumberField.FinitePlace.equivHeightOneSpectrum.symm v x := by
  unfold normalized
  rw [placePower, pow_one, NumberField.FinitePlace.equivHeightOneSpectrum_symm_apply]
  rfl

private lemma prod_normalized {x : F} (hx : x ≠ 0) : HasFiniteProduct (normalized x) 1 := by
  have hf : (fun v : FinitePlace F => normalized x (.inr v)).HasFiniteMulSupport := by
    simp only [normalized_finite]
    change (Function.mulSupport ((fun v : NumberField.FinitePlace F => v x) ∘
      NumberField.FinitePlace.equivHeightOneSpectrum.symm)).Finite
    rw [Function.mulSupport_comp_eq_preimage]
    exact (NumberField.FinitePlace.hasFiniteMulSupport hx).preimage (Equiv.injective _).injOn
  let s := (Finset.univ : Finset (InfinitePlace F)).disjSum hf.toFinset
  have hs : Function.mulSupport (normalized x) ⊆ (s : Set (Places F)) := by
    rintro (v | v) hv
    · exact Finset.inl_mem_disjSum.mpr (Finset.mem_univ _)
    · exact Finset.inr_mem_disjSum.mpr (hf.mem_toFinset.mpr hv)
  refine ⟨s.finite_toSet.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_disjSum,
    ← finprod_eq_prod _ hf]
  simp only [normalized_infinite, normalized_finite]
  rw [finprod_comp_equiv NumberField.FinitePlace.equivHeightOneSpectrum.symm
    (f := fun w : NumberField.FinitePlace F => w x)]
  exact NumberField.prod_abs_eq_one hx

private lemma prod_sqrt {I : Type*} {f : I → ℝ}
    (hp : HasFiniteProduct f 1) (hn : ∀ i, 0 ≤ f i) :
    HasFiniteProduct (fun i => Real.sqrt (f i)) 1 := by
  obtain ⟨hf, he⟩ := hp
  have hs : Function.mulSupport (fun i => Real.sqrt (f i)) ⊆ Function.mulSupport f := by
    intro i hi h
    exact hi ((congrArg Real.sqrt h).trans Real.sqrt_one)
  refine ⟨hf.subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset_of_finite _ hs hf,
    ← Real.sqrt_prod _ (fun i _ => hn i), ← finprod_eq_prod _ hf, he, Real.sqrt_one]

private lemma sqrt_pow (x : ℝ) (h : 0 ≤ x) (n : ℕ) : Real.sqrt x ^ n = Real.sqrt (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ih, Real.sqrt_mul (pow_nonneg h n)]

private lemma global_disc [IsGalois F L] (hR : IsGaloisRootSet ρ R)
    (hγ : IsRationalPoint ρ γ) (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) :
    ∃ x : F, x ≠ 0 ∧ algebraMap F L x = ∏ α ∈ R, (rootValue γ α - 1) := by
  let _ : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have hr : (∏ α ∈ R, (rootValue γ α - 1)) ∈ Set.range (algebraMap F L) := by
    apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    rw [map_prod]
    refine Finset.prod_bij (fun α _ => ρ σ α) (hR.galois_mem σ) ?_ ?_ ?_
    · intro α _ β _ he
      simpa only [Representation.inv_self_apply] using congrArg (ρ σ⁻¹) he
    · intro β hβ
      exact ⟨_, hR.galois_mem σ⁻¹ β hβ, Representation.self_inv_apply ρ σ β⟩
    · intro α _
      rw [map_sub, map_one, rootValue, rootValue, hγ]
  obtain ⟨x, hx⟩ := hr
  refine ⟨x, ?_, hx⟩
  intro hz
  rw [hz, map_zero] at hx
  exact (Finset.prod_ne_zero_iff.mpr fun α hα => sub_ne_zero.mpr (hreg α hα)) hx.symm

private lemma local_disc {x : F} (hx : algebraMap F L x = ∏ α ∈ R, (rootValue γ α - 1))
    {v : Places F} (b : Above F L v) : letI := b.base
    weylDiscriminant (completionAbs F v) R (localPoint b γ) ^ placePower v =
      Real.sqrt (normalized x v) := by
  let _ := b.base
  have hmap : algebraMap (Completion F v) (Completion L b.place)
      (algebraMap F (Completion F v) x) =
      ∏ α ∈ R, (rootValue (localPoint b γ) α - 1) := by
    rw [b.square, hx, map_prod]
    refine Finset.prod_congr rfl fun α _ => ?_
    rw [map_sub, map_one]
    rfl
  have hd : ∃ y : Completion F v, algebraMap (Completion F v) (Completion L b.place) y =
      ∏ α ∈ R, (rootValue (localPoint b γ) α - 1) := ⟨_, hmap⟩
  have he : hd.choose = algebraMap F (Completion F v) x :=
    (algebraMap (Completion F v) (Completion L b.place)).injective
      (hd.choose_spec.trans hmap.symm)
  rw [weylDiscriminant, descend, dite_eq_left hd, he]
  exact sqrt_pow _ ((completionAbs F v).nonneg _) _

private lemma prod_disc [IsGalois F L] (b : ∀ v, Above F L v)
    (hR : IsGaloisRootSet ρ R) (hγ : IsRationalPoint ρ γ)
    (hreg : ∀ α ∈ R, rootValue γ α ≠ 1) :
    HasFiniteProduct (fun v => letI := (b v).base
      weylDiscriminant (completionAbs F v) R (localPoint (b v) γ) ^ placePower v) 1 := by
  obtain ⟨x, hx, he⟩ := global_disc hR hγ hreg
  have hw : (fun v => letI := (b v).base
      weylDiscriminant (completionAbs F v) R (localPoint (b v) γ) ^ placePower v) =
      (fun v => Real.sqrt (normalized x v)) := funext fun v => local_disc he (b v)
  rw [hw]
  exact prod_sqrt (prod_normalized hx) fun v => pow_nonneg ((completionAbs F v).nonneg _) _

end RootProof

open RootProof in
/-- Finite support and product one for both LS root factors on a rational point. -/
theorem rootProduct : RootProductStatement.{u,w} := by
  intro F L _ _ _ _ _ _ b X _ ρ R RH γ a χ χv hR hH hsub hγ hreg ha hχ hv
  refine ⟨fun v => local_data ha hγ (b v), prod_deltaII hR hH ha hγ hreg hχ hv, ?_⟩
  have hg := prod_disc b hR hγ hreg
  have hh := prod_disc b hH hγ (fun α hα => hreg α (hsub hα))
  simp only [deltaIV, div_pow]
  exact ⟨hg.1.div hh.1, (finprod_div_distrib hg.1 hh.1).trans (by rw [hg.2, hh.2, div_one])⟩

end Langlands.Endoscopy.TransferFactor.Global
