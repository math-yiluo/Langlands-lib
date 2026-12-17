import Langlands.AlgebraicGeometry.NormalizationDefect.Algebra
import Langlands.AlgebraicGeometry.NormalizationDefect.Fibres

/-! # The invariant defect in a simultaneously normalized family over a local ring -/

noncomputable section
universe u v w
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.AlgebraicGeometry.Defect

variable {Y A : Scheme.{u}} {y : Y ⟶ A} {G : Type v} [Group G]
  {ρ : G →* Aut (Over.mk y)} {R : Type u} [CommRing R] {b : Spec (.of R) ⟶ A}
  (M : EquivariantNormalizationFamily ρ b)

abbrev space := Sections (pullback.snd y b) M.family.ξ

def act (g : G) : space M →ₗ[R] space M :=
  linear (lifted_comm M g⁻¹) (changed_snd ρ b g⁻¹)

lemma act_mul (g h : G) (x : space M) : act M (g*h) x = act M g (act M h x) := by
  change pull (lifted_comm M (g*h)⁻¹) x = pull (lifted_comm M g⁻¹) (pull (lifted_comm M h⁻¹) x)
  rw [pull_comp, mul_inv_rev]
  congr 1 <;> rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

variable (K : Type u) [Field K] [IsAlgClosed K] (φ : CommRingCat.of R ⟶ CommRingCat.of K)
    {Z : Scheme.{u}} {ξ : Z ⟶ pullback y (Spec.map φ ≫ b)}

/-- Specialization is an equivariant isomorphism after scalar extension for
any normalization of the geometric fibre and any lift of the given action. -/
lemma specialize (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (Spec.map φ ≫ b))) (hξ : IsCurveNormalization ξ)
    (σ : G →* Aut Z)
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (fibreAction y ρ K (Spec.map φ ≫ b) g).asIso.hom) :
    letI := φ.hom.toAlgebra
    let t := Spec.map φ
    ∃ e : K ⊗[R] space M ≃ₗ[K] Sections (pullback.snd y (t ≫ b)) ξ,
      ∀ g x, e (1 ⊗ₜ[R] act M g x) =
        linear (hσ g⁻¹) (fibreAction_hom y ρ K (t ≫ b) g⁻¹) (e (1 ⊗ₜ[R] x)) := by
  let := φ.hom.toAlgebra
  let t := Spec.map φ
  obtain ⟨E, hE⟩ := sections_equiv _ _ hb M.family.normalization K φ
  obtain ⟨i, hi⟩ := compare_normalization M K t hb ht hξ
  let l := linear hi (pullbackLeftPullbackSndIso_inv_snd_snd y b t)
  let e := E ≪≫ₗ LinearEquiv.ofBijective l (bijective_pull hi)
  let p := i.hom ≫ pullback.fst (M.family.ξ ≫ pullback.snd y b) t
  have hp : p ≫ M.family.ξ = ξ ≫ fibreMap K t := by
    unfold p
    rw [Category.assoc, fst_comp_eq_normalizationBaseChange_comp_fst,
        ← Category.assoc, hi, Category.assoc]
  have he (x : space M) : e (1 ⊗ₜ[R] x) = pull hp x := by
    change pull hi (E (1 ⊗ₜ[R] x)) = _
    rw [hE, pull_comp]
  refine ⟨e, fun g x => ?_⟩
  change e (1 ⊗ₜ[R] act M g x) = pull (hσ g⁻¹) (e (1 ⊗ₜ[R] x))
  rw [he, he]
  exact pull_square hp (lifted_comm M g⁻¹) (hσ g⁻¹) hp
    (fibreMap_comm K t g⁻¹).symm (compare_lift M K t hb ht hξ p hp σ hσ g⁻¹).symm x

variable [Finite G] {L : Type w} [AddCommGroup L] (κ : G →* (L ≃ₗ[ℤ] L))

lemma defects_nonempty
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) (a : Spec (.of K) ⟶ A) :
    (fibreNormalizationDefects y ρ κ K a).Nonempty := by
  have hn := normalizationGeometricPoints.{u,v} Y A y hA
  obtain ⟨N⟩ := (hn.2.2 G ρ |>.1 K a).1
  exact ⟨_, N.family.Z, N.family.ξ, (hn.1 K a).2 N.family, lifted N, lifted_comm N, rfl⟩

variable [IsLocalRing R] [Module.Free ℤ L] [Module.Finite ℤ L]

def rank : ℕ := Module.finrank R (fixed (R := R) (M := Module.Dual R (R ⊗[ℤ] L) ⊗[R] space M)
    (diagonal κ (act M)))

lemma eq_rank (hu : IsUnit (Nat.card G : R)) (hb : IsReducedCurveFamily (pullback.snd y b))
    (ht : IsReducedCurveFamily (pullback.snd y (Spec.map φ ≫ b))) {n : ℕ}
    (hn : n ∈ fibreNormalizationDefects y ρ κ K (Spec.map φ ≫ b)) : n = rank M κ := by
  obtain ⟨Z, ξ, hξ, σ, hσ, rfl⟩ := hn
  let := φ.hom.toAlgebra
  obtain ⟨hfin, hfree⟩ := finite_free _ _ hb M.family.normalization
  obtain ⟨e, he⟩ := specialize M K φ hb ht hξ σ hσ
  exact diagonal_rank (R := R) (K := K) (M := space M)
    (N := Sections (pullback.snd y (Spec.map φ ≫ b)) ξ) κ (act M) (act_mul M) hu
    (fun g => linear (hσ g⁻¹) (fibreAction_hom y ρ K (Spec.map φ ≫ b) g⁻¹)) e he

/-- The local rank computes the defect at every geometric point of the
local scheme, including points lying over nonclosed primes. -/
theorem local_constancy (hu : IsUnit (Nat.card G : R))
    (hA : ∀ (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (.of K) ⟶ A),
      IsReducedCurveFamily (pullback.snd y a)) (hb : IsReducedCurveFamily (pullback.snd y b))
    (t : Spec (.of K) ⟶ Spec (.of R)) :
    fibrewiseNormalizationDefect y ρ κ K (t ≫ b) = rank M κ := by
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Spec.map ψ = t := ⟨Spec.preimage t, Spec.map_preimage t⟩
  exact eq_rank M K ψ κ hu hb (hA K _) (Nat.sInf_mem (defects_nonempty K κ hA _))

end Langlands.AlgebraicGeometry.Defect
