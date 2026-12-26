import Langlands.Endoscopy.Weighted.FacetFrobeniusConjugate
import Langlands.GroupScheme.Reductive.PinnedGaloisDatum
import Langlands.GroupScheme.Descent.SemilinearSolution
import Langlands.GroupScheme.Descent.SquareTower
import Langlands.GroupScheme.Descent.AffineEffectivityProof

/-! # Finite Galois descent twisted by a cocycle of automorphisms -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Twisted

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  (H : GroupScheme (Spec (CommRingCat.of k)))

/-- The canonical semilinear transport followed by an automorphism. -/
def twistedSemilinearIso
    (a : (K ≃ₐ[k] K) → CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (σ : K ≃ₐ[k] K) :
    (GroupScheme.baseChange (galoisBaseMap k K σ)).obj
        ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) ≅
      (GroupScheme.baseChange (algebraBaseMap k K)).obj H :=
  descentBaseChangeIso (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ) H ≪≫
    (a σ).asIso

variable {H}

/-- A cocycle of automorphisms gives semilinear transports satisfying the tower law. -/
theorem twistedSemilinearIso_mul
    (a : (K ≃ₐ[k] K) → CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (ha : ∀ σ τ, a (σ * τ) = a σ * galoisAutAction σ (a τ)) (σ τ : K ≃ₐ[k] K) :
    Descent.pullbackComparison (galoisBaseMap k K τ) (galoisBaseMap k K σ)
        (galoisBaseMap k K (σ * τ)) (galoisBaseMap_mul k K σ τ).symm
        ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) ≪≫
        twistedSemilinearIso H a (σ * τ) =
      (GroupScheme.baseChange (galoisBaseMap k K σ)).mapIso (twistedSemilinearIso H a τ) ≪≫
        twistedSemilinearIso H a σ := by
  apply Iso.ext
  have ht := congrArg Iso.hom (Descent.descentBaseChangeIso_tower (algebraBaseMap k K)
    (galoisBaseMap k K σ) (galoisBaseMap k K τ) (galoisBaseMap k K (σ * τ))
    (galoisBaseMap_mul k K σ τ).symm (galoisBaseMap_over k K σ) (galoisBaseMap_over k K τ)
    (galoisBaseMap_over k K (σ * τ)) H)
  simp only [Iso.trans_hom, Functor.mapIso_hom] at ht
  simp only [twistedSemilinearIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc]
  rw [ha σ τ]
  change _ ≫ _ ≫ (descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ)
    (galoisBaseMap_over k K σ) (a τ).asIso.hom ≫ (a σ).asIso.hom) = _
  rw [← Category.assoc, ht]
  simp only [descentConjugate, Category.assoc, Iso.hom_inv_id_assoc]

theorem twistedSemilinearIso_mul_of_eq
    (a : (K ≃ₐ[k] K) → CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (ha : ∀ σ τ, a (σ * τ) = a σ * galoisAutAction σ (a τ)) (σ τ υ : K ≃ₐ[k] K)
    (hυ : σ * τ = υ)
    (hbc : galoisBaseMap k K σ ≫ galoisBaseMap k K τ = galoisBaseMap k K υ) :
    Descent.pullbackComparison (galoisBaseMap k K τ) (galoisBaseMap k K σ)
        (galoisBaseMap k K υ) hbc ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) ≪≫
        twistedSemilinearIso H a υ =
      (GroupScheme.baseChange (galoisBaseMap k K σ)).mapIso (twistedSemilinearIso H a τ) ≪≫
        twistedSemilinearIso H a σ := by
  subst hυ
  exact twistedSemilinearIso_mul a ha σ τ

variable [FiniteDimensional k K] [IsGalois k K]

/-- The Čech descent datum given by a cocycle of automorphisms. -/
def twistedDatum
    (a : (K ≃ₐ[k] K) → CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (ha : ∀ σ τ, a (σ * τ) = a σ * galoisAutAction σ (a τ)) :
    Descent.Datum (Descent.fieldMap k K) ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) :=
  Descent.SemilinearComponents.datumOfSemilinear (Descent.fieldMap k K)
    (Descent.finiteGaloisComponent k K)
    (fun i => galoisBaseMap k K (Descent.galoisIndexEquiv k K i))
    (Descent.finiteGaloisComponent_fst k K) (Descent.finiteGaloisComponent_snd k K)
    (Descent.finiteGaloisIndexMul k K) (Descent.finiteGaloisBaseMap_comp k K)
    ((GroupScheme.baseChange (algebraBaseMap k K)).obj H)
    (fun i => twistedSemilinearIso H a (Descent.galoisIndexEquiv k K i))
    (fun i j => twistedSemilinearIso_mul_of_eq a ha _ _ _
      (Descent.galoisIndexEquiv_mul k K i j).symm (Descent.finiteGaloisBaseMap_comp k K i j))

/-- A solution of the twisted datum intertwines conjugation with the cocycle. -/
theorem twistedDatum_solution_semilinear
    (a : (K ≃ₐ[k] K) → CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (ha : ∀ σ τ, a (σ * τ) = a σ * galoisAutAction σ (a τ))
    (s : Descent.Solution (twistedDatum a ha)) (σ : K ≃ₐ[k] K) :
    descentConjugate (algebraBaseMap k K) (galoisBaseMap k K σ) (galoisBaseMap_over k K σ)
        s.iso.hom ≫ (a σ).asIso.hom = s.iso.hom := by
  obtain ⟨i, rfl⟩ := (Descent.galoisIndexEquiv k K).surjective σ
  have h := s.semilinear (galoisBaseMap k K (Descent.galoisIndexEquiv k K i))
    (galoisBaseMap_over k K _) (Descent.finiteGaloisComponent k K i)
    (Descent.finiteGaloisComponent_fst k K i) (Descent.finiteGaloisComponent_snd k K i)
    (twistedSemilinearIso H a (Descent.galoisIndexEquiv k K i))
    (Descent.SemilinearComponents.pullIso_datumOfSemilinear _ _ _ _ _ _ _ _ _ _ _)
  simp only [twistedSemilinearIso, Iso.trans_hom] at h
  simp only [descentConjugate, Category.assoc]
  rw [h]
  exact Iso.inv_hom_id_assoc _ _

end Twisted

section Cocycle

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {H : GroupScheme (Spec (CommRingCat.of k))}

set_option quotPrecheck false in
local notation "AutK" =>
  CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H)

/-- Powers of a pair in the semidirect product. -/
theorem semidirect_pow_succ_left (α : AutK) (γ : K ≃ₐ[k] K) (n : ℕ) :
    ((SemidirectProduct.mk α γ : AutK ⋊[galoisAutAction] (K ≃ₐ[k] K)) ^ (n + 1)).left =
      ((SemidirectProduct.mk α γ : AutK ⋊[galoisAutAction] (K ≃ₐ[k] K)) ^ n).left *
        galoisAutAction (γ ^ n) α := by
  have hr : ∀ m : ℕ, ((SemidirectProduct.mk α γ : AutK ⋊[galoisAutAction] (K ≃ₐ[k] K)) ^ m).right =
      γ ^ m := fun m => by
    rw [← SemidirectProduct.rightHom_eq_right, map_pow, SemidirectProduct.rightHom_eq_right]
  rw [pow_succ, SemidirectProduct.mul_left, hr]

/-- A cyclic Galois group and a pair of finite order give a cocycle. -/
theorem exists_cocycle (γ : K ≃ₐ[k] K) (hγ : ∀ σ : K ≃ₐ[k] K, σ ∈ Subgroup.zpowers γ)
    (α : AutK)
    (hord : orderOf (SemidirectProduct.mk α γ : AutK ⋊[galoisAutAction] (K ≃ₐ[k] K)) ∣
      orderOf γ) :
    ∃ a : (K ≃ₐ[k] K) → AutK,
      (∀ σ τ, a (σ * τ) = a σ * galoisAutAction σ (a τ)) ∧ a γ = α := by
  let s := monoidHomOfForallMemZpowers hγ hord
  have hs : s γ = SemidirectProduct.mk α γ := monoidHomOfForallMemZpowers_apply_gen hγ hord
  have hright : ∀ σ, (s σ).right = σ := by
    intro σ
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hγ σ)
    rw [← SemidirectProduct.rightHom_eq_right, map_zpow, map_zpow,
      SemidirectProduct.rightHom_eq_right, hs]
  refine ⟨fun σ => (s σ).left, fun σ τ => ?_, by simp only [hs]⟩
  simp only [map_mul, SemidirectProduct.mul_left, hright]

end Cocycle

section Existence

variable {k K : Type u} [Field k] [Field K] [Algebra k K] [FiniteDimensional k K] [IsGalois k K]
  (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]

local instance twistedBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj H).X.hom := by
  change IsAffineHom (Limits.pullback.snd H.X.hom (algebraBaseMap k K))
  infer_instance

/-- An automorphism `α` of `H_K` such that the pair `(α, γ)` has order dividing that of a
generator `γ` of the Galois group defines a twisted form of `H` over `k`. -/
theorem exists_twistedForm (γ : K ≃ₐ[k] K) (hγ : ∀ σ : K ≃ₐ[k] K, σ ∈ Subgroup.zpowers γ)
    (α : CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H))
    (hord : orderOf (SemidirectProduct.mk α γ :
      CategoryTheory.Aut ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) ⋊[galoisAutAction]
        (K ≃ₐ[k] K)) ∣ orderOf γ) :
    ∃ (G : GroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom G.X.hom)
      (s : (GroupScheme.baseChange (algebraBaseMap k K)).obj G ≅
        (GroupScheme.baseChange (algebraBaseMap k K)).obj H),
      descentConjugate (algebraBaseMap k K) (galoisBaseMap k K γ) (galoisBaseMap_over k K γ)
        s.hom ≫ α.asIso.hom = s.hom := by
  obtain ⟨a, ha, hγa⟩ := exists_cocycle γ hγ α hord
  obtain ⟨sol, hsol⟩ := affineGroupSchemeFiniteGaloisObjectDescent k K
    ((GroupScheme.baseChange (algebraBaseMap k K)).obj H) inferInstance (twistedDatum a ha)
  refine ⟨sol.obj, hsol, sol.iso, ?_⟩
  rw [← hγa]
  exact twistedDatum_solution_semilinear a ha sol γ

end Existence

end Langlands.GroupScheme
