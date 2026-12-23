import Langlands.Endoscopy.Rigid.GerbeStatement
import Langlands.Endoscopy.Rigid.GerbeCocycles

/-! # Algebra of locally constant `2`-cocycles and of their invariants -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section TwoCocycle

variable {Γ A B : Type*} [Group Γ] [TopologicalSpace Γ] [CommGroup A] [MulDistribMulAction Γ A]
  [CommGroup B] [MulDistribMulAction Γ B]

theorem IsTwoCocycle.map_hom {c : Γ → Γ → A} (hc : IsTwoCocycle c) (φ : A →* B)
    (hφ : ∀ (σ : Γ) (x : A), φ (σ • x) = σ • φ x) :
    IsTwoCocycle fun σ τ => φ (c σ τ) := by
  refine ⟨hc.1.comp φ, fun σ τ ρ => ?_⟩
  rw [← hφ, ← map_mul, ← map_mul, hc.2]

/-- The coboundary `(σ, τ) ↦ σ b(τ) · b(στ)⁻¹ · b(σ)` of a locally constant `1`-cochain with
values in a discrete module with open stabilizers is a locally constant `2`-cocycle. -/
theorem isTwoCocycle_coboundary [IsTopologicalGroup Γ] [TopologicalSpace A] [DiscreteTopology A]
    (hA : ∀ x : A, IsLocallyConstant fun σ : Γ => σ • x) {b : Γ → A} (hb : IsLocallyConstant b) :
    IsTwoCocycle fun σ τ => σ • b τ * (b (σ * τ))⁻¹ * b σ := by
  refine ⟨?_, fun σ τ ρ => ?_⟩
  · have hact : Continuous fun q : Γ × A => q.1 • q.2 :=
      continuous_prod_of_discrete_right.2 fun x => (hA x).continuous
    have h1 : Continuous fun p : Γ × Γ => p.1 • b p.2 :=
      hact.comp (continuous_fst.prodMk (hb.continuous.comp continuous_snd))
    have h2 : Continuous fun p : Γ × Γ => b (p.1 * p.2) :=
      hb.continuous.comp (continuous_fst.mul continuous_snd)
    have h3 : Continuous fun p : Γ × Γ => b p.1 := hb.continuous.comp continuous_fst
    exact (IsLocallyConstant.iff_continuous _).2 ((h1.mul h2.inv).mul h3)
  · apply Additive.ofMul.injective
    simp only [smul_mul', smul_inv', mul_smul, ofMul_mul, ofMul_inv, mul_assoc]
    abel

theorem IsTwoCoboundary.isTwoCocycle [IsTopologicalGroup Γ] [TopologicalSpace A]
    [DiscreteTopology A] (hA : ∀ x : A, IsLocallyConstant fun σ : Γ => σ • x) {c : Γ → Γ → A}
    (hc : IsTwoCoboundary c) : IsTwoCocycle c := by
  obtain ⟨b, hb, hcb⟩ := hc
  have h := isTwoCocycle_coboundary hA hb
  have : c = fun σ τ => σ • b τ * (b (σ * τ))⁻¹ * b σ := funext fun σ => funext fun τ => hcb σ τ
  rwa [this]

end TwoCocycle

section CocycleFunction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {k : Type u}
  [CommRing k] (A : Rep.{u} k G) [IsSmoothRep A] {n : ℕ}

theorem cocycleFunction_add (c₁ c₂ : cocycles A n) :
    cocycleFunction A (c₁ + c₂) = cocycleFunction A c₁ + cocycleFunction A c₂ := by
  simp only [cocycleFunction, map_add]
  rfl

theorem cocycleFunction_zero : cocycleFunction A (0 : cocycles A n) = 0 := by
  simp only [cocycleFunction, map_zero]
  rfl

theorem cocycleFunction_neg (c : cocycles A n) :
    cocycleFunction A (-c) = -cocycleFunction A c := by
  simp only [cocycleFunction, map_neg]
  rfl

end CocycleFunction

section HasInvariant

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}

theorem HasInvariant.congr {f g : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q : RationalModIntegers}
    (hf : HasInvariant inv f q) (h : ∀ σ τ, f σ τ = g σ τ) : HasInvariant inv g q := by
  have : f = g := funext fun σ => funext fun τ => h σ τ
  rwa [← this]

theorem hasInvariant_one_of_map_add (hadd : ∀ x y, inv (x + y) = inv x + inv y) :
    HasInvariant inv (fun _ _ => 1) 0 := by
  refine ⟨0, ?_, ?_⟩
  · rw [cocycleFunction_zero]
    rfl
  · rw [map_zero]
    exact (AddMonoidHom.mk' inv hadd).map_zero

theorem HasInvariant.mul (hadd : ∀ x y, inv (x + y) = inv x + inv y)
    {f g : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q q' : RationalModIntegers}
    (hf : HasInvariant inv f q) (hg : HasInvariant inv g q') :
    HasInvariant inv (fun σ τ => f σ τ * g σ τ) (q + q') := by
  obtain ⟨c, hc, hcq⟩ := hf
  obtain ⟨c', hc', hcq'⟩ := hg
  refine ⟨c + c', ?_, ?_⟩
  · rw [cocycleFunction_add, hc, hc']
    rfl
  · rw [map_add, hadd, hcq, hcq']

theorem HasInvariant.inv' (hadd : ∀ x y, inv (x + y) = inv x + inv y)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q : RationalModIntegers}
    (hf : HasInvariant inv f q) : HasInvariant inv (fun σ τ => (f σ τ)⁻¹) (-q) := by
  obtain ⟨c, hc, hcq⟩ := hf
  refine ⟨-c, ?_, ?_⟩
  · rw [cocycleFunction_neg, hc]
    rfl
  · rw [map_neg, ← hcq]
    exact (AddMonoidHom.mk' inv hadd).map_neg _

theorem HasInvariant.pow (hadd : ∀ x y, inv (x + y) = inv x + inv y)
    {f : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} {q : RationalModIntegers}
    (hf : HasInvariant inv f q) (b : ℕ) : HasInvariant inv (fun σ τ => f σ τ ^ b) (b • q) := by
  induction b with
  | zero =>
    simp only [pow_zero, zero_smul]
    exact hasInvariant_one_of_map_add hadd
  | succ b ih =>
    simp only [pow_succ, succ_nsmul]
    exact ih.mul hadd hf

end HasInvariant

end Langlands.Endoscopy.Rigid
