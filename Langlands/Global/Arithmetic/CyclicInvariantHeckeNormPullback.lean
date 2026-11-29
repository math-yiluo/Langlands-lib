import Langlands.ClassFieldTheory.Global.CyclicHasseNormProof
import Langlands.Global.AdelicFunctoriality.IdeleNormOpen
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Topology.ComplexCharacterExtension

/-! # Invariant unitary Hecke characters and the cyclic norm -/

noncomputable section

namespace Langlands.Global.HeckeCharacter

open NumberField Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.FundamentalClass
open scoped NumberField

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]

/-- The kernel of the idele-class norm of a cyclic extension consists of
coboundaries for a chosen generator. -/
private theorem exists_cyclicCoboundary_of_ideleClassNorm_eq_one
    (g : E ≃ₐ[F] E) (hg : ∀ σ : E ≃ₐ[F] E, σ ∈ Subgroup.zpowers g)
    (a : IdeleClassGroup (𝓞 E) E) (ha : ideleClassNorm (K := F) a = 1) :
    ∃ b : IdeleClassGroup (𝓞 E) E, relativeIdeleClassAut F E g b / b = a := by
  classical
  let : CommGroup (E ≃ₐ[F] E) := IsCyclic.commGroup
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  let A := relativeIdeleClassRepresentation F E
  have hz : Additive.ofMul a ∈ LinearMap.ker A.norm.asHom.hom.toLinearMap := by
    change A.ρ.norm (Additive.ofMul a) = 0
    have hsum (x : A) : A.ρ.norm x = ∑ σ, A.ρ σ x := by
      rw [Representation.norm, LinearMap.sum_apply]
    refine (hsum _).trans ?_
    change ∑ σ : E ≃ₐ[F] E, Additive.ofMul (relativeIdeleClassAut F E σ a) = 0
    rw [← ofMul_prod, ← ideleClassNormGaloisProduct F E a, ha, map_one]
    rfl
  let z : LinearMap.ker A.norm.asHom.hom.toLinearMap := ⟨Additive.ofMul a, hz⟩
  have hzero : Rep.FiniteCyclicGroup.groupCohomologyπOdd A g hg 1 odd_one z = 0 :=
    (ideleClassH1Vanishing F E).elim _ _
  obtain ⟨c, hc⟩ := (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff
    A g hg 1 odd_one z).mp hzero
  refine ⟨@Additive.toMul (IdeleClassGroup (𝓞 E) E) c, ?_⟩
  change A.ρ g c - c = Additive.ofMul a at hc
  exact congrArg (@Additive.toMul (IdeleClassGroup (𝓞 E) E)) hc

omit [IsCyclic (E ≃ₐ[F] E)] in
private theorem ideleClassNorm_inclusion_pow (a : IdeleClassGroup (𝓞 F) F) :
    ideleClassNorm (K := F) (ideleClassInclusion (L := E) a) = a ^ Module.finrank F E := by
  classical
  let : Fintype (E ≃ₐ[F] E) := Fintype.ofFinite _
  let ι := ideleClassInclusion (K := F) (L := E)
  obtain ⟨hinj, hfixed⟩ := ideleClassGaloisDescent F E
  apply hinj
  rw [ideleClassNormGaloisProduct F E, map_pow]
  have h := (hfixed (ι a)).mpr ⟨a, rfl⟩
  change (∏ σ : E ≃ₐ[F] E, relativeIdeleClassAut F E σ (ι a)) = (ι a) ^ Module.finrank F E
  rw [← IsGalois.card_aut_eq_finrank F E, Nat.card_eq_fintype_card]
  simp only [h, Finset.prod_const, Finset.card_univ]

/-- A unitary Hecke character invariant under the cyclic Galois group is
the norm pullback of a unitary Hecke character of the base field. -/
def CyclicInvariantHeckeNormPullbackStatement : Prop :=
  ∀ (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] (ξ : HeckeCharacter E),
    (∀ a, ‖(ξ a : ℂ)‖ = 1) →
    (∀ σ a, ξ (relativeIdeleClassAut F E σ a) = ξ a) →
    ∃ χ : HeckeCharacter F, (∀ a, ‖(χ a : ℂ)‖ = 1) ∧ χ.normComp (L := E) = ξ

/-- Cyclic cohomology puts the norm kernel in the character kernel. Extend
from the open norm image and use the degree power to check unitarity. -/
theorem cyclicInvariantHeckeNormPullback : CyclicInvariantHeckeNormPullbackStatement.{u} := by
  intro F E _ _ _ _ _ _ _ ξ hunit hinv
  let N := ideleClassNorm (K := F) (L := E)
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  have hker : N.toMonoidHom.ker ≤ ξ.toMonoidHom.ker := by
    intro a ha
    change N a = 1 at ha
    obtain ⟨b, rfl⟩ := exists_cyclicCoboundary_of_ideleClassNorm_eq_one g hg a ha
    change ξ (relativeIdeleClassAut F E g b / b) = 1
    rw [map_div, hinv, div_self']
  have hN : IsOpenMap N := isOpenMap_ideleClassNorm (K := F) (L := E)
  have hext : ∃ χ : HeckeCharacter F, χ.comp N = ξ := by
    with_reducible_and_instances exact
      (@Langlands.Topology.exists_continuous_complex_character_of_open_map
        (IdeleClasses E) _ _ _ (IdeleClasses F) _ _ _ N hN ξ hker)
  obtain ⟨χ, hχ⟩ := hext
  refine ⟨χ, ?_, hχ⟩
  intro a
  let b := ideleClassInclusion (K := F) (L := E) a
  have hcomp : χ (N b) = ξ b := DFunLike.congr_fun hχ b
  have hpow : N b = a ^ Module.finrank F E := ideleClassNorm_inclusion_pow a
  rw [hpow, map_pow] at hcomp
  have hmod := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hcomp
  rw [Units.val_pow_eq_pow_val, norm_pow, hunit] at hmod
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Module.finrank_pos.ne')).mp hmod

end Langlands.Global.HeckeCharacter
