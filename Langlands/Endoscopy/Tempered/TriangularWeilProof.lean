import Langlands.Endoscopy.Tempered.TriangularWeilStatement

/-!
# Reduction of the Weil index to the toral summand

This file proves `TriangularWeilStatement`: the two opposite summands of a triangular
decomposition contribute a sum of hyperbolic planes, which does not change the Weil index.
It also provides `Triangular.secondDegree`, the second-degree property of
`x ↦ ψ(b(x,x)/2)` for a nondegenerate symmetric form `b`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis Theta Theta.WeilIndex.Internal
namespace Triangular
variable {F T U W V : Type} [Field F]
  [AddCommGroup T] [Module F T] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]

private theorem expansion (β : LinearMap.BilinForm F V) (e : (T × U × W) ≃ₗ[F] V)
    (hs : β.IsSymm) (hu : ∀ u t y, β (e (0, u, 0)) (e (t, y, 0)) = 0)
    (hw : ∀ w t z, β (e (0, 0, w)) (e (t, 0, z)) = 0)
    (t s : T) (u y : U) (w z : W) :
    β (e (t,u,w)) (e (s,y,z)) = toralPart β e t s + crossPair β e u z + crossPair β e y w := by
  have split (a : T) (b : U) (c : W) : e (a,b,c) =
      e (a,0,0) + e (0,b,0) + e (0,0,c) := by
    rw [← map_add, ← map_add]
    simp
  have htu (a : T) (b : U) : β (e (a,0,0)) (e (0,b,0)) = 0 := (hs.eq _ _).trans (hu b a 0)
  have htw (a : T) (c : W) : β (e (a,0,0)) (e (0,0,c)) = 0 := (hs.eq _ _).trans (hw c a 0)
  rw [split t u w, split s y z]
  simp only [map_add, LinearMap.add_apply, htu, htw, hu, hw, zero_add, add_zero]
  rw [hs.eq (e (0,0,w)) (e (0,y,0))]
  exact add_right_comm _ _ _

private theorem restrictions [FiniteDimensional F U]
    (β : LinearMap.BilinForm F V) (e : (T × U × W) ≃ₗ[F] V)
    (hn : β.SeparatingLeft) (h : ∀ t s u y w z,
      β (e (t,u,w)) (e (s,y,z)) = toralPart β e t s + crossPair β e u z + crossPair β e y w) :
    (crossPair β e).IsPerfPair ∧ (toralPart β e).SeparatingLeft := by
  have aux (t : T) (u : U) (w : W) (ht : ∀ s, toralPart β e t s = 0)
      (hu : ∀ z, crossPair β e u z = 0) (hw : ∀ y, crossPair β e y w = 0) : (t,u,w) = 0 := by
    apply e.injective
    rw [map_zero]
    apply hn
    intro x
    obtain ⟨⟨s,y,z⟩,rfl⟩ := e.surjective x
    simp only [h, ht, hu, hw, add_zero]
  constructor
  · apply LinearMap.IsPerfPair.of_injective
    · rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot]
      intro u hu
      exact congrArg (fun x : T × U × W => x.2.1) (aux 0 u 0 (by simp) hu (by simp))
    · rw [← LinearMap.ker_eq_bot, ← LinearMap.separatingLeft_iff_ker_eq_bot]
      intro w hw
      exact congrArg (fun x : T × U × W => x.2.2) (aux 0 0 w (by simp) (by simp) hw)
  · intro t ht
    exact congrArg Prod.fst (aux t 0 0 ht (by simp) (by simp))

variable [CharZero F]

private def changePair (ι : Type) : ((ι → F) × (ι → F)) ≃ₗ[F] ((ι → F) × (ι → F)) where
  toFun x := (fun i => (x.1 i + x.2 i) / 2, fun i => (x.1 i - x.2 i) / 2)
  invFun x := (x.1 + x.2, x.1 - x.2)
  left_inv x := by ext i <;> simp <;> ring
  right_inv x := by ext i <;> simp
  map_add' x y := by ext i <;> simp <;> ring
  map_smul' r x := by ext i <;> simp <;> ring

private theorem hyperbolic [FiniteDimensional F W] (p : U →ₗ[F] W →ₗ[F] F) [p.IsPerfPair] :
    ∃ d : (U × W) ≃ₗ[F] ((Fin (Module.finrank F W) → F) × (Fin (Module.finrank F W) → F)),
      ∀ u w, p u w = (∑ i, (d (u,w)).1 i ^ 2) - ∑ i, (d (u,w)).2 i ^ 2 := by
  let b := Module.finBasis F W
  let a := (p.toPerfPair.trans b.toDualEquiv.symm).trans b.equivFun
  have ha (u : U) (i) : a u i = p u (b i) := by
    change b.equivFun (b.toDualEquiv.symm (p.toPerfPair u)) i = _
    rw [← b.toDual_eq_equivFun]
    exact DFunLike.congr_fun (b.toDualEquiv.apply_symm_apply (p.toPerfPair u)) (b i)
  refine ⟨(a.prodCongr b.equivFun).trans (changePair _), fun u w => ?_⟩
  conv_lhs => rw [← b.sum_equivFun w, map_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  change b.equivFun w i * p u (b i) = ((a u i + b.equivFun w i) / 2) ^ 2 -
    ((a u i - b.equivFun w i) / 2) ^ 2
  rw [ha]
  ring

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- For a symmetric bilinear form `b` with trivial left radical on a finite-dimensional
space over a nonarchimedean local field of characteristic zero, the function
`x ↦ ψ(b(x,x)/2)` is a character of second degree. -/
theorem secondDegree [FiniteDimensional F T] [TopologicalSpace T] [IsModuleTopology F T]
    (ψ : UnitaryAdditiveCharacter F) (b : LinearMap.BilinForm F T)
    (hs : b.IsSymm) (hn : b.SeparatingLeft) : IsCharacterOfSecondDegree (halfDiagonal ψ b) := by
  let q : QuadraticForm F T := LinearMap.BilinMap.toQuadraticMap ((2 : F)⁻¹ • b)
  have hq : q.polarBilin = b := by
    unfold q
    rw [LinearMap.BilinMap.polarBilin_toQuadraticMap]
    ext x y
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.flip_apply, smul_eq_mul]
    rw [hs.eq y x]
    ring
  have he : halfDiagonal ψ b = fun x => ψ.complex (q x) := by
    funext x
    simp [halfDiagonal, q, div_eq_mul_inv, mul_comm]
  rw [he]
  exact isCharacterOfSecondDegree_quadraticForm ψ.continuous_complex ψ.norm_complex
    ψ.complex_ne_one q (hq.symm ▸ hn)

end Triangular
open Triangular

/-- The opposite summands of a triangular decomposition are in perfect duality, the toral
restriction is nondegenerate, and the Weil index of the whole form equals the toral one
([AGIKMS, Appendix D.5, p. 190]). -/
theorem triangularWeil : TriangularWeilStatement := by
  intro F _ _ _ _ _ ψ T U W V _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ β e hs hn hu hw
  have h := expansion β e hs hu hw
  obtain ⟨hp, ht⟩ := restrictions β e hn h
  refine ⟨hp, ht, ?_⟩
  obtain ⟨d, hd⟩ := hyperbolic (crossPair β e)
  let X := Fin (Module.finrank F W) → F
  let f : X → ℂ := fun x => ψ.complex (∑ i, x i ^ 2)
  have hf : IsCharacterOfSecondDegree f := by
    simpa [f] using isCharacterOfSecondDegree_diagonal ψ (fun _ : Fin (Module.finrank F W) => (1 : Fˣ))
  have ht' := secondDegree ψ (toralPart β e) ⟨fun t s => hs.eq (e (t,0,0)) (e (s,0,0))⟩ ht
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  have := t2Space_of_finiteDimensional F V
  have := IsModuleTopology.isTopologicalAddGroup F T
  have := locallyCompactSpace_of_finiteDimensional F T
  have := secondCountableTopology_of_finiteDimensional F T
  have := compactOpenExhaustion_of_finiteDimensional F T
  have := t2Space_of_finiteDimensional F T
  have : CompactOpenExhaustion X := compactOpenExhaustion_of_finiteDimensional F X
  have : CompactOpenExhaustion (X × X) := CompactOpenExhaustion.prod
  have : CompactOpenExhaustion (T × X × X) := CompactOpenExhaustion.prod
  let E : V ≃ₜ+ T × X × X := linearEquivToContinuousAddEquiv
    (e.symm.trans ((LinearEquiv.refl F T).prodCongr d))
  have formula (t : T) (u : U) (w : W) :
      β (e (t,u,w)) (e (t,u,w)) / 2 = toralPart β e t t / 2 +
        ((∑ i, (d (u,w)).1 i ^ 2) + -(∑ i, (d (u,w)).2 i ^ 2)) := by
    rw [h, hd]
    ring
  rw [← mul_one (weilIndex (halfDiagonal ψ (toralPart β e))), ← weilIndex_prod_conj hf,
    ← weilIndex_prod ht' (hf.prod hf.conj), ← weilIndex_comp_addEquiv (ht'.prod (hf.prod hf.conj)) E]
  congr 1
  funext x
  obtain ⟨⟨t,u,w⟩,rfl⟩ := e.surjective x
  have he : E (e (t,u,w)) = (t,d (u,w)) := by
    simp [E, linearEquivToContinuousAddEquiv_apply]
  rw [he, halfDiagonal, formula, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  simp only [halfDiagonal, f, conj_complex]

end Langlands.Endoscopy.Tempered
