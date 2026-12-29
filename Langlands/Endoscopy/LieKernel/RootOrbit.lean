import Langlands.Endoscopy.LieKernel.RootWeil
import Langlands.Endoscopy.TransferFactor.MWRoot
import Langlands.Endoscopy.Weighted.RootNorm
import Langlands.Group.Unitary.Basic

/-! # A symmetric root orbit as a quadratic extension -/

noncomputable section

open TensorProduct Langlands.Endoscopy.TransferFactor

universe u v

namespace Langlands.Endoscopy.LieKernel.RootWeil

variable {F K X : Type u} [Field F] [Field K] [Algebra F K] [AddCommGroup X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X} {α : X}

theorem agree {σ τ : K ≃ₐ[F] K} (he : ρ σ α = ρ τ α) (z : rootField ρ α) :
    σ (z : K) = τ (z : K) := by
  have h := (mem_rootField_iff ρ α z).mp z.property (τ⁻¹ * σ) (by
    rw [map_mul, Module.End.mul_apply, he, ρ.inv_self_apply])
  apply τ.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  exact h

namespace Splitting

variable {V : Type v} [AddCommGroup V] [Module F V] [DecidableEq X] (D : Splitting V ρ R)
  {s : X → Prop}

theorem orbit_ext (hs : ∀ i, s i ↔ ∃ σ, ρ σ α = i) {x y : D.piece s}
    (h : D.coord α x = D.coord α y) : x = y := by
  apply Subtype.ext
  apply D.coord_ext
  intro i
  by_cases hi : s i
  · obtain ⟨σ, rfl⟩ := (hs i).mp hi
    rw [← D.act_coord, ← D.act_coord, h]
  · rw [x.property i hi, y.property i hi]

theorem orbit_realize [IsGalois F K] [FiniteDimensional F V]
    (hs : ∀ i, s i ↔ ∃ σ, ρ σ α = i) (v : V) (z : rootField ρ α) :
    ∃ w : D.piece s, D.coord α w = (z : K) • D.coord α v := by
  classical
  have hc (i) (hi : s i) : ∃ σ, ρ σ α = i := (hs i).mp hi
  choose σ hσ using hc
  let f := fun i => if h : s i then σ i h (z : K) else (0 : K)
  have hf (τ : K ≃ₐ[F] K) : f (ρ τ α) = τ (z : K) := by
    have hi := (hs _).mpr ⟨τ, rfl⟩
    unfold f
    rw [dite_eq_left hi]
    exact agree (hσ _ hi) z
  have hg (τ : K ≃ₐ[F] K) (i : X) : τ (f i) = f (ρ τ i) := by
    by_cases hi : s i
    · obtain ⟨γ, rfl⟩ := (hs _).mp hi
      rw [hf, ← Module.End.mul_apply, ← map_mul, hf]; rfl
    · have hj : ¬s (ρ τ i) := by
        intro hj
        obtain ⟨γ, he⟩ := (hs _).mp hj
        exact hi ((hs _).mpr ⟨τ⁻¹ * γ, by rw [map_mul, Module.End.mul_apply, he, ρ.inv_self_apply]⟩)
      simp [f, hi, hj]
  obtain ⟨w, hw⟩ := D.realize (fun i => f i • D.coord i v)
    (fun i => Submodule.smul_mem _ _ (D.coord_mem i v))
    (fun τ i => by rw [act_smul, hg, D.act_coord])
  refine ⟨⟨w, fun i hi => by simp [hw, f, hi]⟩, ?_⟩
  have h1 : f α = (z : K) := by simpa using hf 1
  exact (hw α).trans (by rw [h1])

/-- Identifying the root orbit space by one weight coordinate. -/
theorem orbit_equiv [IsGalois F K] [FiniteDimensional F V] (hα : α ∈ R)
    (hs : ∀ i, s i ↔ ∃ σ, ρ σ α = i) :
    ∃ e : rootField ρ α ≃ₗ[F] D.piece s, ∀ z (σ : K ≃ₐ[F] K),
      D.coord (ρ σ α) (e z) = σ (z : K) • D.coord (ρ σ α) (e 1) := by
  obtain ⟨v, hv⟩ := D.coord_nonzero hα
  choose f hf using D.orbit_realize hs v
  let A : rootField ρ α →ₗ[F] D.piece s := {
    toFun := f
    map_add' := fun z w => D.orbit_ext hs (by
      simp only [hf, Submodule.coe_add, map_add, IntermediateField.coe_add, add_smul])
    map_smul' := fun c z => D.orbit_ext hs (by
      simp only [hf, RingHom.id_apply, Submodule.coe_smul_of_tower, map_smul,
        IntermediateField.coe_smul, smul_assoc]) }
  have hi : Function.Injective A := by
    intro z w he
    apply Subtype.ext
    apply smul_left_injective K hv
    exact (hf z).symm.trans ((congrArg (fun a : D.piece s => D.coord α a) he).trans (hf w))
  have hu : Function.Surjective A := by
    intro w
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (D.line α hα)
      (x := ⟨_, D.coord_mem α v⟩) (fun h => hv (congrArg Subtype.val h)) ⟨_, D.coord_mem α w⟩
    have he : c • D.coord α v = D.coord α w := congrArg Subtype.val hc
    have hc' : c ∈ rootField ρ α := by
      refine (mem_rootField_iff ρ α c).mpr fun σ hσ => ?_
      have hg := congrArg (act σ) he
      rw [act_smul, D.act_coord, D.act_coord, hσ, ← he] at hg
      exact smul_left_injective K hv hg
    exact ⟨⟨c, hc'⟩, D.orbit_ext hs ((hf _).trans he)⟩
  refine ⟨LinearEquiv.ofBijective A ⟨hi, hu⟩, fun z σ => ?_⟩
  change D.coord (ρ σ α) (f z) = σ (z : K) • D.coord (ρ σ α) (f 1)
  rw [← D.act_coord, ← D.act_coord, hf, hf, IntermediateField.coe_one, one_smul, act_smul]

/-- Moving a scalar across the form conjugates it. -/
theorem move_scalar {B : LinearMap.BilinForm F V} (ho : D.Opposite B)
    (hs : ∀ i, s i ↔ ∃ σ, ρ σ α = i) {τ : K ≃ₐ[F] K} (hτ : ρ τ α = -α)
    (z : rootField ρ α) (v w : D.piece s) (x y : V)
    (hv : ∀ σ, D.coord (ρ σ α) v = σ (z : K) • D.coord (ρ σ α) w)
    (hy : ∀ σ, D.coord (ρ σ α) y = σ (τ (z : K)) • D.coord (ρ σ α) x) :
    B v x = B w y := by
  apply (algebraMap F K).injective
  rw [D.pairing ho, D.pairing ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : s i
  · obtain ⟨σ, rfl⟩ := (hs i).mp hi
    have h := hy (σ * τ)
    rw [map_mul, Module.End.mul_apply, hτ, map_neg] at h
    have he : (σ * τ) (τ (z : K)) = σ (z : K) := by
      change (σ * τ * τ) (z : K) = _
      apply agree _ z
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hτ, map_neg, hτ, neg_neg]
    rw [hv, h, he, map_smul, LinearMap.smul_apply, map_smul]
  · rw [v.property i hi, w.property i hi, map_zero, LinearMap.zero_apply, LinearMap.zero_apply]

end Splitting

private theorem quadratic_fixed {L : Type u} [Field L] [CharZero L] [Algebra F L] [FiniteDimensional F L]
    (σ : L ≃ₐ[F] L) (hs : Function.Involutive σ) {δ b : L} (hd : δ ≠ 0)
    (hd' : σ δ = -δ) (hb : σ b = b) (hb' : b ≠ 0) :
    ∃ (E : IntermediateField F L) (c : L →ₐ[E] L) (t : Eˣ),
      IsQuadraticInvolution c δ ∧ (∀ x, c x = σ x) ∧ algebraMap E L t = b := by
  have hn : σ ≠ 1 := by
    intro h
    have he : δ = -δ := (show σ δ = δ by rw [h]; rfl).symm.trans hd'
    exact (mul_ne_zero (two_ne_zero (α := L)) hd) (by rw [two_mul, ← sub_neg_eq_add, ← he, sub_self])
  let H := Weighted.RootCharacter.signSubgroup σ hs
  let E := IntermediateField.fixedField H
  have hr : Module.finrank E L = 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, Nat.card_eq_two_iff' 1]
    exact ⟨⟨σ, Or.inr rfl⟩, fun e => hn (congrArg Subtype.val e),
      fun g hg => Subtype.ext (g.property.resolve_left (fun e => hg (Subtype.ext e)))⟩
  have hfix (x : E) : σ x = (x : L) :=
    (IntermediateField.mem_fixedField_iff H x).mp x.property σ (Or.inr rfl)
  let c : L →ₐ[E] L := { σ.toRingEquiv.toRingHom with commutes' := hfix }
  have hlin : LinearIndependent E ![(1 : L), δ] := by
    refine linearIndependent_fin2.mpr ⟨hd, fun a he => ?_⟩
    change a • δ = (1 : L) at he
    have he' := congrArg c he
    rw [Algebra.smul_def, map_mul, c.commutes, show c δ = -δ from hd', mul_neg, ← Algebra.smul_def, he, map_one] at he'
    exact (two_ne_zero (α := L)) (by rw [one_add_one_eq_two.symm, ← sub_neg_eq_add, he', sub_self])
  have hcard : Fintype.card (Fin 2) = Module.finrank E L := by rw [Fintype.card_fin, hr]
  have hmem : b ∈ E := by
    apply (IntermediateField.mem_fixedField_iff H _).mpr
    rintro τ (rfl | rfl)
    · rfl
    · exact hb
  refine ⟨E, c, Units.mk0 ⟨b, hmem⟩ (fun he => hb' (congrArg Subtype.val he)),
    ⟨isUnit_iff_ne_zero.mpr hd, hd', ?_⟩, fun _ => rfl, rfl⟩
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hlin hcard, by simp, by simp⟩

variable {a a' : X → Kˣ}

theorem quadratic_root [CharZero K] [IsGalois F K] (hR : IsGaloisRootSet ρ R) (hα : α ∈ R) (ha : IsADatum ρ R a)
    (ha' : IsADatum ρ R a') {σ : K ≃ₐ[F] K} (hσ : ρ σ α = -α) :
    ∃ (E : IntermediateField F (rootField ρ α)) (c : rootField ρ α →ₐ[E] rootField ρ α)
      (δ : rootField ρ α) (t : Eˣ), IsQuadraticInvolution c δ ∧
      (∀ z, (c z : K) = σ (z : K)) ∧ ((algebraMap E (rootField ρ α) t : rootField ρ α) : K) =
        (↑(a' α / a α) : K) := by
  have : FiniteDimensional F (rootField ρ α) := rootField_finite hR hα
  let L := rootField ρ α
  have hmem (z : L) : σ (z : K) ∈ L := by
    refine (mem_rootField_iff ρ α _).mpr fun γ hγ => ?_
    change (γ * σ) (z : K) = σ (z : K)
    exact agree (by rw [map_mul, Module.End.mul_apply, hσ, map_neg, hγ]) z
  let f : L →ₐ[F] L := (σ.toAlgHom.comp L.val).codRestrict L.toSubalgebra hmem
  have hi : Function.Involutive f := by
    intro z
    apply Subtype.ext
    change (σ * σ) (z : K) = (1 : K ≃ₐ[F] K) (z : K)
    exact agree (by rw [map_mul, Module.End.mul_apply, hσ, map_neg, hσ, neg_neg, map_one]; rfl) z
  let g := AlgEquiv.ofBijective f hi.bijective
  let δ : L := ⟨a α, (mem_rootField_iff ρ α _).mpr fun γ hγ => by
    rw [← ha.galois γ α hα, hγ]⟩
  let b : L := ⟨↑(a' α / a α), (mem_rootField_iff ρ α _).mpr (ha.div_mem ha' hα)⟩
  have hd : g δ = -δ := by
    apply Subtype.ext
    change σ (a α : K) = -(a α : K)
    rw [← ha.galois σ α hα, hσ, ha.neg α hα]
  have hb : g b = b := by
    apply Subtype.ext
    change σ (↑(a' α / a α) : K) = _
    have he := ha.div_galois ha' σ hα
    rw [hσ, ha.div_neg ha' hα] at he
    exact congrArg Units.val he.symm
  obtain ⟨E, c, t, hc, he, ht⟩ := quadratic_fixed g hi
    (fun h => (a α).ne_zero (congrArg Subtype.val h)) hd hb
    (fun h => (a' α / a α).ne_zero (congrArg Subtype.val h))
  exact ⟨E, c, δ, t, hc, fun z => congrArg Subtype.val (he z), congrArg Subtype.val ht⟩

theorem isRootNorm_iff [CharZero F] {σ : K ≃ₐ[F] K} (hσ : ρ σ α = -α)
    {E : IntermediateField F (rootField ρ α)} {c : rootField ρ α →ₐ[E] rootField ρ α}
    {δ : rootField ρ α} (hc : IsQuadraticInvolution c δ) (he : ∀ z, (c z : K) = σ (z : K))
    {t : Eˣ} {b : Kˣ} (ht : ((algebraMap E (rootField ρ α) t : rootField ρ α) : K) = (b : K)) :
    IsRootNorm ρ α b ↔ ∃ y : rootField ρ α, Algebra.norm E y = t := by
  have : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  have hn (z : rootField ρ α) : Algebra.norm E z = t ↔ (b : K) = z * σ (z : K) := by
    rw [← (algebraMap E (rootField ρ α)).injective.eq_iff, hc.algebraMap_norm,
      ← Subtype.val_injective.eq_iff, IntermediateField.coe_mul, he, ht, eq_comm]
  constructor
  · rintro ⟨y, hy, τ, hτ, h⟩
    let z : rootField ρ α := ⟨y, (mem_rootField_iff ρ α _).mpr hy⟩
    refine ⟨z, (hn z).mpr ?_⟩
    rw [agree (hσ.trans hτ.symm) z]; exact h
  · rintro ⟨z, hz⟩
    have h := (hn z).mp hz
    have hne : (z : K) ≠ 0 := fun e => b.ne_zero (by rw [h, e, zero_mul])
    exact ⟨Units.mk0 z hne, (mem_rootField_iff ρ α _).mp z.property, σ, hσ, h⟩

end Langlands.Endoscopy.LieKernel.RootWeil
