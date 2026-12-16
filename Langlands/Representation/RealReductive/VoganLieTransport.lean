import Langlands.Representation.RealReductive.VoganLieEigenbasis

/-! # Transport of real grading directions by a Cartan identification -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u q i k
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {K H : LieSubalgebra ℂ Q}

/-- All finite dimensional representations in the indicated universe admit
transport of their weight bases from `H` to `K` along `t`. -/
def TransportsBases (t : K ≃ₗ⁅ℂ⁆ H) : Prop :=
  ∀ (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (d : Q →ₗ⁅ℂ⁆ Module.End ℂ V) (I : Type) [Fintype I] (b : Module.Basis I ℂ V)
    (η : I → H →ₗ[ℂ] ℂ), (∀ i (x : H), d x (b i) = η i x • b i) →
    ∃ b' : Module.Basis I ℂ V, ∀ i (x : K), d x (b' i) = η i (t x) • b' i

theorem exists_transportsBases [FiniteDimensional ℂ Q] (hK : IsSplitCartan K)
    (hH : IsSplitCartan H) (Λ : Module.Dual ℂ K) (Λ' : Module.Dual ℂ H)
    (hc : highestWeightParameterCharacter hK Λ = highestWeightParameterCharacter hH Λ') :
    ∃ (t : K ≃ₗ⁅ℂ⁆ H) (e : Q ≃ₗ⁅ℂ⁆ Q), (∀ x : K, e x = (t x : Q)) ∧
      (∀ x, Λ' (t x) = Λ x) ∧ TransportsBases.{u} t := by
  obtain ⟨e,hm,he,_,hb⟩ := exists_jacquet_identification.{u} hK hH Λ Λ' hc
  exact ⟨e.ofSubalgebras K H hm,e,fun _ => rfl,fun x => DFunLike.congr_fun he x,hb⟩

namespace TransportsBases
variable {t : K ≃ₗ⁅ℂ⁆ H} (ht : TransportsBases.{u} t)
  {L : Type u} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  (j : Q →ₗ⁅ℂ⁆ L) {X : K}
include ht

/-- Test by scalar representations killing brackets to detect membership
in the ambient derived algebra. -/
theorem derived (hd : j X ∈ derivedSeries ℂ L 1) : j (t X) ∈ derivedSeries ℂ L 1 := by
  change j (t X) ∈ (derivedSeries ℂ L 1).toSubmodule
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  let d : Q →ₗ⁅ℂ⁆ Module.End ℂ L :=
    { toFun := fun x => f (j x) • (1 : Module.End ℂ L)
      map_add' := fun _ _ => by rw [map_add,map_add,add_smul]
      map_smul' := fun _ _ => by rw [map_smul,map_smul,smul_assoc]; rfl
      map_lie' := by
        intro x y
        have h0 : f (j ⁅x,y⁆) = 0 := by
          apply hker
          rw [LieHom.map_lie]
          change ⁅j x,j y⁆ ∈ (⁅(⊤ : LieIdeal ℂ L),(⊤ : LieIdeal ℂ L)⁆).toSubmodule
          rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
          exact Submodule.subset_span ⟨j x,trivial,j y,trivial,rfl⟩
        rw [h0,zero_smul,smul_lie,lie_smul,lie_self,smul_zero,smul_zero] }
  let η := f.comp (j.toLinearMap.comp H.incl.toLinearMap)
  obtain ⟨b,hb⟩ := ht L d _ (Module.finBasis ℂ L) (fun _ => η) (fun _ _ => rfl)
  let _ : Nontrivial L := ⟨j (t X),0,fun h => hf (by rw [h,map_zero])⟩
  let i : Fin (Module.finrank ℂ L) := ⟨0,Module.finrank_pos⟩
  have he : f (j X) • b i = f (j (t X)) • b i := hb i X
  exact hf ((smul_left_injective ℂ (b.ne_zero i) he).symm.trans (hker hd))

/-- The adjoint basis transports even when its indexing type is large.
Reality at the original direction forces the transported weight values
at its image to be real. -/
theorem real_basis {I : Type i} [Fintype I] (b : Module.Basis I ℂ L)
    (a : I → Module.Dual ℂ H) (hb : ∀ (x : H) i, ⁅j x,b i⁆ = a i x • b i)
    {J : Type k} {c : Module.Basis J ℂ L} {d : J → ℝ} (he : IsRealAdBasis (j X) c d) :
    (∀ i, (a i (t X)).im = 0) ∧
      ∃ b' : Module.Basis I ℂ L, IsRealAdBasis (j X) b' (fun i => (a i (t X)).re) := by
  let p := Fintype.equivFin I
  obtain ⟨b',hb'⟩ := ht L ((ad ℂ L).comp j) _ (b.reindex p) (a ∘ p.symm)
    (fun i x => by rw [Module.Basis.reindex_apply]; exact hb x _)
  let B := b'.reindex p.symm
  have hB (i : I) : ⁅j X,B i⁆ = a i (t X) • B i := by
    simp only [B,Module.Basis.reindex_apply,Equiv.symm_symm]
    have hh := hb' (p i) X
    simp only [Function.comp_apply,Equiv.symm_apply_apply] at hh
    exact hh
  have hr (i) := he.real_eigenvalue (B.ne_zero i) (hB i)
  refine ⟨hr,B,fun i => ?_⟩
  rw [hB,show ((a i (t X)).re : ℂ) = a i (t X) from Complex.ext rfl (hr i).symm]

end TransportsBases
end Langlands.RealReductive.VoganLieResolution
