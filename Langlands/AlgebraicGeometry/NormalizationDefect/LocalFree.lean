import Langlands.AlgebraicGeometry.NormalizationDefect.Local
import Langlands.AlgebraicGeometry.NormalizationDefect.Induced
import Langlands.AlgebraicGeometry.NormalizationDefect.DeckSections

/-! # The invariant defect over a local ring when the outer group acts freely -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.AlgebraicGeometry.Defect

variable {W : Type v} [Group W] {D : Type w} [Group D] {φ : D →* MulAut W}

lemma diagonal_inl {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {L : Type*} [AddCommGroup L] (κ : W ⋊[φ] D →* (L ≃ₗ[ℤ] L)) (a : W ⋊[φ] D → M →ₗ[R] M)
    (w : W) : diagonal (κ.comp SemidirectProduct.inl) (fun w => a (SemidirectProduct.inl w)) w =
      diagonal κ a (SemidirectProduct.inl w) := by
  simp only [diagonal, MonoidHom.comp_apply, map_inv]

variable {Y A : Scheme.{u}} {y : Y ⟶ A} {ρ : W ⋊[φ] D →* Aut (Over.mk y)}
  {R : Type u} [CommRing R] {b : Spec (.of R) ⟶ A}
  (M : EquivariantNormalizationFamily ρ b)
  {L : Type z} [AddCommGroup L] (κ : W ⋊[φ] D →* (L ≃ₗ[ℤ] L))

/-- The rank of the vectors fixed by the normal factor `W` in the dual lattice tensored with
the sections of the normalization quotient over the local ring. -/
def rankW : ℕ := Module.finrank R (fixed (R := R)
    (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] space M)
    (fun w : W => diagonal κ (act M) (SemidirectProduct.inl w)))

lemma linear_mul (K : Type u) [Field K] {a : Spec (.of K) ⟶ A} {Z : Scheme.{u}}
    {ξ : Z ⟶ pullback y a} (σ : W ⋊[φ] D →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (fibreAction y ρ K a g).asIso.hom)
    (g h : W ⋊[φ] D) (x : Sections (pullback.snd y a) ξ) :
    linear (hσ (g * h)⁻¹) (fibreAction_hom y ρ K a (g * h)⁻¹) x =
      linear (hσ g⁻¹) (fibreAction_hom y ρ K a g⁻¹)
        (linear (hσ h⁻¹) (fibreAction_hom y ρ K a h⁻¹) x) := by
  change pull (hσ (g*h)⁻¹) x = pull (hσ g⁻¹) (pull (hσ h⁻¹) x)
  rw [pull_comp, mul_inv_rev]
  congr 1 <;> rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

variable [Module.Free ℤ L] [Module.Finite ℤ L]

/-- At a geometric point of the local scheme where `D` moves every geometric point of the
fibre, `|D|` times each value of the invariant defect is the rank of the `W`-fixed part over
the local ring. -/
lemma eq_rankW [IsLocalRing R] [Finite W] [Fintype D] (K : Type u) [Field K] [IsAlgClosed K]
    (ψ : CommRingCat.of R ⟶ CommRingCat.of K) (hu : IsUnit (Nat.card W : R))
    (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (Spec.map ψ ≫ b)))
    (hfree : ∀ (q : Spec (.of K) ⟶ pullback y (Spec.map ψ ≫ b)) (g : W ⋊[φ] D),
      q ≫ (fibreAction y ρ K (Spec.map ψ ≫ b) g).asIso.hom = q → g.right = 1)
    {n : ℕ} (hn : n ∈ fibreNormalizationDefects y ρ κ K (Spec.map ψ ≫ b)) :
    Fintype.card D * n = rankW M κ := by
  have : Finite (W ⋊[φ] D) := Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  obtain ⟨Z, ξ, hξ, σ, hσ, rfl⟩ := hn
  let := ψ.hom.toAlgebra
  obtain ⟨hfin, hfree'⟩ := finite_free _ _ hb M.family.normalization
  obtain ⟨e, he⟩ := specialize M K ψ hb ht hξ σ hσ
  let N := Sections (pullback.snd y (Spec.map ψ ≫ b)) ξ
  let c (g : W ⋊[φ] D) : N →ₗ[K] N :=
    linear (hσ g⁻¹) (fibreAction_hom y ρ K (Spec.map ψ ≫ b) g⁻¹)
  have hc (g h : W ⋊[φ] D) (x : N) : c (g * h) x = c g (c h x) := linear_mul K σ hσ g h x
  have hW := diagonal_rank (R := R) (K := K) (M := space M) (N := N) (κ.comp SemidirectProduct.inl)
    (fun w => act M (SemidirectProduct.inl w))
    (fun g h x => by rw [map_mul]; exact act_mul M _ _ x) hu
    (fun w => c (SemidirectProduct.inl w)) e (fun w x => he _ x)
  have e1 : (fun w => diagonal (κ.comp SemidirectProduct.inl)
      (fun w => c (SemidirectProduct.inl w)) w) =
      fun w => diagonal κ c (SemidirectProduct.inl w) := funext (diagonal_inl κ c)
  have e2 : (fun w => diagonal (κ.comp SemidirectProduct.inl)
      (fun w => act M (SemidirectProduct.inl w)) w) =
      fun w => diagonal κ (act M) (SemidirectProduct.inl w) := funext (diagonal_inl κ (act M))
  obtain ⟨p, hsum, horth, hcomm⟩ := deck_projections (fibreAction y ρ K (Spec.map ψ ≫ b))
    SemidirectProduct.rightHom ht hξ σ hσ (fibreAction_hom y ρ K (Spec.map ψ ≫ b))
    (fun q _ g hg => hfree q g hg)
  let S : Splitting c :=
    { piece := p
      sum_eq := LinearMap.ext fun s => by
        rw [LinearMap.sum_apply, LinearMap.id_apply]; exact hsum s
      orth := fun i j hij => LinearMap.ext fun s => by simpa using horth i j hij s
      comm := fun g i => LinearMap.ext fun s => hcomm g i s }
  have : Module.Finite K N := Module.Finite.equiv e
  have hD := finrank_fixedW_eq (diagonal_mul κ c hc) (S.diagonal κ)
  change Fintype.card D * Module.finrank K (fixed (R := K)
    (M := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) (diagonal κ c)) = _
  rw [← hD]
  unfold rankW
  rw [← e2, ← hW]
  exact congrArg (fun f => Module.finrank K (fixed (R := K)
    (M := Module.Dual K (K ⊗[ℤ] L) ⊗[K] N) f)) e1.symm

/-- The local `W`-rank divided by `|D|` computes the defect at every geometric point of the
local scheme when `D` moves every geometric point of every geometric fibre. -/
theorem local_constancy_free [IsLocalRing R] [Finite W] [Finite D] [Fintype D]
    (K : Type u) [Field K] [IsAlgClosed K] (hu : IsUnit (Nat.card W : R))
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) (hb : IsReducedCurveFamily (pullback.snd y b))
    (hfree : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A)
      (q : Spec (.of K) ⟶ pullback y a) (g : W ⋊[φ] D),
      q ≫ (fibreAction y ρ K a g).asIso.hom = q → g.right = 1)
    (t : Spec (.of K) ⟶ Spec (.of R)) :
    fibrewiseNormalizationDefect y ρ κ K (t ≫ b) = rankW M κ / Fintype.card D := by
  have : Finite (W ⋊[φ] D) := Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = t := ⟨Spec.preimage t, Spec.map_preimage t⟩
  have h := eq_rankW M κ K ψ hu hb (hA K _) (hfree K _)
    (Nat.sInf_mem (defects_nonempty K κ hA (Spec.map ψ ≫ b)))
  rw [← h, Nat.mul_div_cancel_left _ Fintype.card_pos]
  rfl

end Langlands.AlgebraicGeometry.Defect
