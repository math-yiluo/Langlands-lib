import Langlands.BushnellKutzko.BetaExtensionTwist.Intertwining
import Langlands.BushnellKutzko.RepresentationIntertwining
import Langlands.Representation.CuspidalSupport.NormKernelTwistAlgebra

/-! # Comparing extensions of an irreducible representation -/

noncomputable section

namespace Langlands.BushnellKutzko

universe uG uV uW

variable {G : Type uG} [Group G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

open Representation

/-- Two extensions of the same finite-dimensional irreducible complex representation
of a normal subgroup differ by a character trivial on that subgroup. -/
theorem exists_character_twist_of_equiv_restriction [FiniteDimensional ℂ V]
    (N : Subgroup G) [N.Normal] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (hρ : IsIrreducible (ρ.comp N.subtype))
    (e : Equiv (ρ.comp N.subtype) (σ.comp N.subtype)) :
    ∃ χ : G →* ℂˣ, N ≤ χ.ker ∧ Nonempty ((Langlands.twist χ ρ).Equiv σ) := by
  let := hρ
  let r : Representation ℂ N V := ρ.comp N.subtype
  let s : Representation ℂ N W := σ.comp N.subtype
  let post : r.IntertwiningMap r ≃ₗ[ℂ] r.IntertwiningMap s :=
    { toFun := fun f => e.toIntertwiningMap.comp f
      invFun := fun f => e.symm.toIntertwiningMap.comp f
      left_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun v => e.symm_apply_apply (f v))
      right_inv := fun f => IntertwiningMap.ext (LinearMap.ext fun v => e.apply_symm_apply (f v))
      map_add' := fun f g => IntertwiningMap.ext (LinearMap.ext fun v => map_add e (f v) (g v))
      map_smul' := fun c f => IntertwiningMap.ext (LinearMap.ext fun v => map_smul e c (f v)) }
  let I := (Representation.linHom ρ σ).toInvariants N
  let equiv : invariants ((Representation.linHom ρ σ).comp N.subtype) ≃ₗ[ℂ]
      r.IntertwiningMap s := invariantsEquivIntertwiningMap r s
  let e₀ := equiv.symm e.toIntertwiningMap
  have he₀ : e₀ ≠ 0 := by
    intro h
    have hz := congrArg (fun f => f.toLinearMap) (equiv.symm.map_eq_zero_iff.mp h)
    have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) r.asModule
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (e.injective (by simpa using LinearMap.congr_fun hz v))
  have hdim : Module.finrank ℂ (invariants ((Representation.linHom ρ σ).comp N.subtype)) = 1 :=
    (equiv.trans post.symm).finrank_eq.trans (IsIrreducible.finrank_intertwiningMap_self r)
  obtain ⟨χ, hχ⟩ := Langlands.EndomorphismBound.exists_character_of_forall_eigen I he₀
    (fun g => by
      obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim he₀ (I g e₀)
      exact ⟨c, hc.symm⟩)
  refine ⟨χ, ?_, ⟨Representation.Equiv.mk e.toLinearEquiv ?_⟩⟩
  · intro n hn
    change χ n = 1
    apply Units.ext
    change (χ n : ℂ) = 1
    apply smul_left_injective ℂ he₀
    calc
      (χ n : ℂ) • e₀ = I n e₀ := (hχ n).symm
      _ = e₀ := Langlands.CuspidalSupport.restrictedHomConjugation_trivial ρ σ N ⟨n, hn⟩ e₀
      _ = (1 : ℂ) • e₀ := (one_smul ℂ e₀).symm
  · exact (Langlands.CuspidalSupport.intertwinerOfConjugationEigenvector ρ σ
      e₀.val χ (fun g => congrArg Subtype.val (hχ g))).isIntertwining'

/-- A character twist on the original carrier is the tensor product with the
character line, via `v ⊗ z ↦ z • v`. -/
def tprodCharacterEquivTwist {K : Subgroup G} (ρ : Representation ℂ K V) (χ : K →* ℂˣ) :
    (ρ.tprod (characterRepresentation χ)).Equiv (Langlands.twist χ ρ) :=
  Representation.Equiv.mk (TensorProduct.rid ℂ V) fun g => by
    apply TensorProduct.ext'
    intro v z
    simp [Langlands.twist, smul_smul, mul_comm]

/-- Precomposing with a group homomorphism preserves an equivalence of representations. -/
def compRepresentationEquiv {H : Type*} [Group H]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Equiv ρ σ) (f : H →* G) : Equiv (ρ.comp f) (σ.comp f) :=
  Representation.Equiv.mk e.toLinearEquiv fun h => e.isIntertwining' (f h)

/-- Self-intertwining is invariant under an equivalence of representations. -/
theorem selfIntertwines_iff_of_equiv {K : Subgroup G}
    {ρ : Representation ℂ K V} {σ : Representation ℂ K W}
    (e : Equiv ρ σ) (y : G) : Intertwines ρ ρ y ↔ Intertwines σ σ y := by
  let C := intertwiningSpaceCongr e y
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨C f, fun hz => hf (C.map_eq_zero_iff.mp hz)⟩
  · rintro ⟨f, hf⟩
    exact ⟨C.symm f, fun hz => hf (C.symm.map_eq_zero_iff.mp hz)⟩

section Intertwining

variable {K N : Subgroup G} (ρ : Representation ℂ K V) (χ : K →* ℂˣ)

/-- A character that agrees with its conjugate on the whole intertwining
intersection preserves self-intertwining under twisting. -/
theorem intertwines_twist_of_character (y : G) (hρ : Intertwines ρ ρ y)
    (hχ : y ∈ characterSelfIntertwining χ) :
    Intertwines (Langlands.twist χ ρ) (Langlands.twist χ ρ) y := by
  obtain ⟨T, hT⟩ := hρ
  refine ⟨⟨T.toLinearMap, fun d => ?_⟩, ?_⟩
  · apply LinearMap.ext
    intro v
    let a := intertwiningDomainConj K K y d
    let b := intertwiningDomainIncl K K y d
    have hab : χ a = χ b := hχ b d.2.1
    change T.toLinearMap ((χ a : ℂ) • ρ a v) = (χ b : ℂ) • ρ b (T.toLinearMap v)
    rw [map_smul, hab]
    exact congrArg ((χ b : ℂ) • ·) (LinearMap.congr_fun (T.isIntertwining' d) v)
  · intro hz
    apply hT
    apply IntertwiningMap.ext
    exact congrArg (fun f : intertwiningSpace (Langlands.twist χ ρ)
      (Langlands.twist χ ρ) y => f.toLinearMap) hz

/-- If the intertwining space of the restriction is a line, two intertwined
extensions related by a character trivial on the restriction force the
character itself to intertwine. -/
theorem character_of_intertwines_twist (hNK : N ≤ K)
    (hχ : ∀ n : K, (n : G) ∈ N → χ n = 1) (y : G)
    (hρ : Intertwines ρ ρ y)
    (htwist : Intertwines (Langlands.twist χ ρ) (Langlands.twist χ ρ) y)
    (hdim : Module.finrank ℂ
      (intertwiningSpace (ρ.comp (Subgroup.inclusion hNK)) (ρ.comp (Subgroup.inclusion hNK)) y)
        = 1) :
    y ∈ characterSelfIntertwining χ := by
  obtain ⟨T, hT⟩ := hρ
  obtain ⟨S, hS⟩ := htwist
  let lift (d : intertwiningDomain N N y) : intertwiningDomain K K y :=
    ⟨d, hNK d.2.1, hNK d.2.2⟩
  let T₀ : intertwiningSpace (ρ.comp (Subgroup.inclusion hNK))
      (ρ.comp (Subgroup.inclusion hNK)) y :=
    ⟨T.toLinearMap, fun d => T.isIntertwining' (lift d)⟩
  let S₀ : intertwiningSpace (ρ.comp (Subgroup.inclusion hNK))
      (ρ.comp (Subgroup.inclusion hNK)) y :=
    ⟨S.toLinearMap, fun d => by
      let a := intertwiningDomainConj K K y (lift d)
      let b := intertwiningDomainIncl K K y (lift d)
      have ha : χ a = 1 := hχ a d.2.1
      have hb : χ b = 1 := hχ b d.2.2
      have h := S.isIntertwining' (lift d)
      change S.toLinearMap ∘ₗ ((χ a : ℂ) • ρ a) = ((χ b : ℂ) • ρ b) ∘ₗ S.toLinearMap at h
      rw [ha, hb, Units.val_one, one_smul, one_smul] at h
      exact h⟩
  have hT₀ : T₀ ≠ 0 := by
    intro hz
    apply hT
    apply IntertwiningMap.ext
    exact congrArg (fun f : intertwiningSpace (ρ.comp (Subgroup.inclusion hNK))
      (ρ.comp (Subgroup.inclusion hNK)) y => f.toLinearMap) hz
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hT₀ S₀
  have hlin : c • T.toLinearMap = S.toLinearMap := congrArg IntertwiningMap.toLinearMap hc
  have hSlin : S.toLinearMap ≠ 0 := fun h => hS (IntertwiningMap.ext h)
  obtain ⟨v, hv⟩ : ∃ v, S.toLinearMap v ≠ 0 := by
    by_contra! h
    exact hSlin (LinearMap.ext h)
  intro b hb
  let d : intertwiningDomain K K y := ⟨b, hb, b.2⟩
  let a := intertwiningDomainConj K K y d
  have hSv : S.toLinearMap (ρ a v) = ρ b (S.toLinearMap v) := by
    rw [← hlin]
    simp only [LinearMap.smul_apply, map_smul]
    exact congrArg (c • ·) (LinearMap.congr_fun (T.isIntertwining' d) v)
  have h := LinearMap.congr_fun (S.isIntertwining' d) v
  change S.toLinearMap ((χ a : ℂ) • ρ a v) = (χ b : ℂ) • ρ b (S.toLinearMap v) at h
  rw [map_smul, hSv] at h
  have hn : ρ b (S.toLinearMap v) ≠ 0 := by
    intro h
    apply hv
    simpa only [Representation.inv_self_apply, map_zero] using congrArg (ρ b⁻¹) h
  exact Units.ext (smul_left_injective ℂ hn h)

end Intertwining

end Langlands.BushnellKutzko
