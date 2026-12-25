import Langlands.Endoscopy.Tempered.BlockPermutationStatement
import Langlands.Representation.Induction.OpenNormalRestrictionSemisimple

/-! # Normalized block maps from fixedness of an external tensor product

This module proves `BlockPermutationStatement`. Contracting an equivalence
`R ≃ R ∘ η` in all output slots but one gives nonzero intertwiners between the
permuted factors; multiplicity one of the character functionals normalizes them,
and their tensor product is the unique extension fixing the product functional. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open scoped TensorProduct
open FiniteTensor Whittaker

universe i g v w

namespace BlockPermutation

section Local
variable {G H : Type g} [Group G] [Group H] {V : Type v} {W : Type w}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {π : Representation ℂ G V} {τ : Representation ℂ G W}

private theorem determined [τ.IsIrreducible] (f g : π.IntertwiningMap τ)
    (μ : Module.Dual ℂ W) (hμ : μ ≠ 0) (h : ∀ x, μ (f x) = μ (g x)) : f = g := by
  apply sub_eq_zero.mp
  refine (Representation.IsIrreducible.surjective_or_eq_zero (f - g)).resolve_left ?_
  intro hs
  apply hμ
  ext y
  obtain ⟨x, rfl⟩ := hs y
  change μ (f x - g x) = 0
  rw [map_sub, h, sub_self]

private theorem spanLine {N : Subgroup G} {χ : N →* ℂˣ}
    (ℓ : functionals N χ π) (hd : Module.finrank ℂ (functionals N χ π) = 1)
    (hℓ : ℓ.val ≠ 0) (f : functionals N χ π) : ∃ c : ℂ, ∀ x, f.val x = c * ℓ.val x := by
  have hn : ℓ ≠ 0 := fun e => hℓ (congrArg Subtype.val e)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' ℓ hn).mp hd f
  refine ⟨c, fun x => ?_⟩
  rw [← hc]
  rfl

private theorem scalar [π.IsIrreducible] {N : Subgroup G} {χ : N →* ℂˣ}
    (ℓ : functionals N χ π) (hd : Module.finrank ℂ (functionals N χ π) = 1)
    (hℓ : ℓ.val ≠ 0) (f : π.IntertwiningMap π) :
    ∃ c : ℂ, f = c • Representation.IntertwiningMap.id π := by
  obtain ⟨c, hc⟩ := spanLine ℓ hd hℓ (functionalsComap f ℓ)
  refine ⟨c, determined _ _ ℓ.val hℓ (fun x => ?_)⟩
  change ℓ.val (f x) = ℓ.val (c • x)
  rw [map_smul, smul_eq_mul]
  exact hc x

private theorem normalize [π.IsIrreducible] {π' : Representation ℂ H W} [π'.IsIrreducible]
    {N : Subgroup G} {χ : N →* ℂˣ} {M : Subgroup H} {ψ : M →* ℂˣ}
    (ℓ : functionals N χ π) (μ : functionals M ψ π')
    (hd : Module.finrank ℂ (functionals N χ π) = 1) (hℓ : ℓ.val ≠ 0) (hμ : μ.val ≠ 0)
    (θ : G ≃* H) (hθ : ∀ u : N, ∃ w : M, w.val = θ u.val ∧ ψ w = χ u)
    (f : π.IntertwiningMap (π'.comp θ.toMonoidHom)) (hf : f ≠ 0) :
    ∃ T : π.Equiv (π'.comp θ.toMonoidHom), μ.val.comp T.toLinearMap = ℓ.val := by
  have : Representation.IsIrreducible (π'.comp θ.toMonoidHom) :=
    Induction.isIrreducible_comp_of_surjective π' θ.toMonoidHom θ.surjective inferInstance
  have hb := (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf
  have hm : μ.val.comp f.toLinearMap ∈ functionals N χ π := by
    intro u x
    obtain ⟨w, hw, he⟩ := hθ u
    change μ.val (f (π u.val x)) = (χ u : ℂ) * μ.val (f x)
    rw [Representation.IntertwiningMap.isIntertwining _ _ f, ← he]
    change μ.val (π' (θ u.val) (f x)) = _
    rw [← hw]
    exact μ.property w _
  obtain ⟨c, hc⟩ := spanLine ℓ hd hℓ ⟨_, hm⟩
  change ∀ x, μ.val (f x) = c * ℓ.val x at hc
  have hc0 : c ≠ 0 := by
    intro h0
    apply hμ
    ext y
    obtain ⟨x, rfl⟩ := hb.2 y
    rw [hc, h0, zero_mul]
    rfl
  have hne : c⁻¹ • f ≠ 0 := smul_ne_zero (inv_ne_zero hc0) hf
  refine ⟨(c⁻¹ • f).ofBijective
    ((Representation.IsIrreducible.bijective_or_eq_zero _).resolve_right hne), ?_⟩
  ext x
  change μ.val (c⁻¹ • f x) = ℓ.val x
  rw [map_smul, smul_eq_mul, hc, inv_mul_cancel_left₀ hc0]

private theorem contract_swap (μ : Module.Dual ℂ W) (T : Module.End ℂ V)
    (z : W ⊗[ℂ] V) :
    contractRight μ (TensorProduct.comm ℂ W V (LinearMap.lTensor W T z)) =
      T (contractRight μ (TensorProduct.comm ℂ W V z)) := by
  induction z using TensorProduct.inductionOn with
  | tmul x y => simp
  | add _ _ h k => simp only [map_add, h, k]

end Local

section Product
variable {I : Type i} [Fintype I] [DecidableEq I] {G : I → Type g} [∀ j, Group (G j)]
  {V : I → Type v} [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
  (ρ : ∀ j, Representation ℂ (G j) (V j))
  (η : (∀ j, G j) ≃* (∀ j, G j)) (σ : Equiv.Perm I) (θ : ∀ j, G (σ j) ≃* G j)

omit [Fintype I] in
private theorem onSlot (hη : ∀ g j, η g j = θ j (g (σ j))) (j : I) (g : G (σ j)) :
    η (Pi.mulSingle (σ j) g) = Pi.mulSingle j (θ j g) := by
  funext k
  rw [hη]
  by_cases h : k = j
  · subst k
    simp
  · rw [Pi.mulSingle_eq_of_ne (σ.injective.ne h), Pi.mulSingle_eq_of_ne h, map_one]

omit [Fintype I] in
private theorem sliceAction (j : I) (x : ∀ k, V k) (g : G j) (y : V j) :
    (PiTensorProduct.tprod ℂ).toLinearMap x j (ρ j g y) =
      external ρ (Pi.mulSingle j g) ((PiTensorProduct.tprod ℂ).toLinearMap x j y) := by
  rw [external_mulSingle]
  exact (map_slot_tprod_update j (ρ j g) x y).symm

omit [Fintype I] in
private theorem extract (hη : ∀ g j, η g j = θ j (g (σ j)))
    (A : Extension η (external ρ)) (x : ∀ k, V k) (hx : PiTensorProduct.tprod ℂ x ≠ 0)
    (j : I) : ∃ f : (ρ (σ j)).IntertwiningMap ((ρ j).comp (θ j).toMonoidHom), f ≠ 0 := by
  let e := (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V j).trans
    (TensorProduct.comm ℂ _ _)
  have hn : e (A (PiTensorProduct.tprod ℂ x)) ≠ 0 := by
    exact fun h => hx (A.toLinearEquiv.map_eq_zero_iff.mp (e.map_eq_zero_iff.mp h))
  obtain ⟨μ, hμ⟩ := not_forall.mp (mt (eq_zero_of_contractRight _) hn)
  let d := (PiTensorProduct.tprod ℂ).toLinearMap x (σ j)
  let f := (contractRight μ).comp (e.toLinearMap.comp (A.toLinearMap.comp d))
  have hf (g : G (σ j)) : f.comp (ρ (σ j) g) = (ρ j (θ j g)).comp f := by
    ext y
    change contractRight μ (e (A (d (ρ (σ j) g y)))) =
      ρ j (θ j g) (contractRight μ (e (A (d y))))
    have he : A (d (ρ (σ j) g y)) = external ρ (Pi.mulSingle j (θ j g)) (A (d y)) := by
      dsimp only [d]
      rw [sliceAction]
      refine (Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap _ _).trans ?_
      change external ρ (η (Pi.mulSingle (σ j) g)) _ = _
      rw [onSlot η σ θ hη]
      rfl
    rw [he, external_mulSingle]
    dsimp only [e, LinearEquiv.trans_apply]
    rw [split_map_slot, contract_swap]
  refine ⟨⟨f, hf⟩, fun h => hμ ?_⟩
  have he := congrArg (fun u : (ρ (σ j)).IntertwiningMap ((ρ j).comp (θ j).toMonoidHom) =>
    u (x (σ j))) h
  change contractRight μ (e (A (PiTensorProduct.tprod ℂ (Function.update x (σ j) (x (σ j)))))) = 0 at he
  rwa [Function.update_eq_self] at he

omit [Fintype I] [DecidableEq I] in
private theorem assemble (hη : ∀ g j, η g j = θ j (g (σ j)))
    (T : ∀ j, (ρ (σ j)).Equiv ((ρ j).comp (θ j).toMonoidHom)) :
    ∃ A : Extension η (external ρ), ∀ x : ∀ j, V j,
      A (⨂ₜ[ℂ] j, x j) = ⨂ₜ[ℂ] j, T j (x (σ j)) := by
  let a := (PiTensorProduct.reindex ℂ V σ.symm).trans
    (PiTensorProduct.congr fun j => (T j).toLinearEquiv)
  have ha (x : ∀ j, V j) : a (⨂ₜ[ℂ] j, x j) = ⨂ₜ[ℂ] j, T j (x (σ j)) := by
    simp only [a, LinearEquiv.trans_apply, PiTensorProduct.reindex_tprod,
      PiTensorProduct.congr_tprod, Equiv.symm_symm]
    rfl
  refine ⟨Representation.Equiv.mk a ?_, ha⟩
  intro g
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  change a (external ρ g (PiTensorProduct.tprod ℂ x)) =
    external ρ (η g) (a (PiTensorProduct.tprod ℂ x))
  rw [external_tprod, ha, ha, external_tprod]
  congr 1
  funext j
  rw [hη]
  exact Representation.IntertwiningMap.isIntertwining _ _ (T j).toIntertwiningMap _ _

variable {N : ∀ j, Subgroup (G j)} {χ : ∀ j, N j →* ℂˣ}
  (ℓ : ∀ j, functionals (N j) (χ j) (ρ j))

private theorem factor (hd : ∀ j, Module.finrank ℂ (functionals (N j) (χ j) (ρ j)) = 1)
    (hℓ : ∀ j, (ℓ j).val ≠ 0) (x : ∀ j, V j) (hx : ∀ j, (ℓ j).val (x j) = 1)
    (F : Module.Dual ℂ (⨂[ℂ] j, V j))
    (hF : ∀ j (n : N j) z, F (external ρ (Pi.mulSingle j n.val) z) = (χ j n : ℂ) * F z)
    (y : ∀ j, V j) : F (PiTensorProduct.tprod ℂ y) =
      (∏ j, (ℓ j).val (y j)) * F (PiTensorProduct.tprod ℂ x) := by
  have hs (a : ∀ j, V j) (j : I) (b : V j) :
      F (PiTensorProduct.tprod ℂ (Function.update a j b)) =
        (ℓ j).val b * F (PiTensorProduct.tprod ℂ (Function.update a j (x j))) := by
    let f := F.comp ((PiTensorProduct.tprod ℂ).toLinearMap a j)
    have hf : f ∈ functionals (N j) (χ j) (ρ j) := by
      intro n z
      dsimp only [f, LinearMap.comp_apply]
      rw [sliceAction, hF]
    obtain ⟨c, hc⟩ := spanLine (ℓ j) (hd j) (hℓ j) ⟨_, hf⟩
    change ∀ z, f z = c * (ℓ j).val z at hc
    change f b = (ℓ j).val b * f (x j)
    rw [hc, hc, hx, mul_one, mul_comm]
  have h (S : Finset I) : F (PiTensorProduct.tprod ℂ (S.piecewise y x)) =
      (∏ j ∈ S, (ℓ j).val (y j)) * F (PiTensorProduct.tprod ℂ x) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert j S hj ih =>
      rw [Finset.piecewise_insert, hs, Function.update_eq_self_iff.mpr
        (S.piecewise_eq_of_notMem y x hj).symm, ih, Finset.prod_insert hj, mul_assoc]
  simpa using h Finset.univ

end Product

section Uniqueness
variable {G : Type g} [Group G] {V : Type v} [AddCommGroup V] [Module ℂ V]
  {R : Representation ℂ G V} [R.IsIrreducible] {η δ : G ≃* G} {Ω : Module.Dual ℂ V}

private theorem unique (hΩ : Ω ≠ 0) (A C : Extension η R)
    (hA : Ω.comp A.toLinearMap = Ω) (hC : Ω.comp C.toLinearMap = Ω) : C = A := by
  have : Representation.IsIrreducible (R.comp η.toMonoidHom) :=
    Induction.isIrreducible_comp_of_surjective R η.toMonoidHom η.surjective inferInstance
  have he := determined C.toIntertwiningMap A.toIntertwiningMap Ω hΩ
    (fun z => LinearMap.congr_fun (hC.trans hA.symm) z)
  exact Representation.Equiv.ext (congrArg
    (fun f : R.IntertwiningMap (R.comp η.toMonoidHom) => ⇑f) he)

private theorem compose (hΩ : Ω ≠ 0) (A : Extension η R) (B : Extension δ R)
    (C : Extension (η.trans δ) R) (hA : Ω.comp A.toLinearMap = Ω)
    (hB : Ω.comp B.toLinearMap = Ω) (hC : Ω.comp C.toLinearMap = Ω) : ∀ z, C z = B (A z) := by
  have h (g : G) : (A.toLinearEquiv.trans B.toLinearEquiv).toLinearMap.comp (R g) =
      (R (δ (η g))).comp (A.toLinearEquiv.trans B.toLinearEquiv).toLinearMap := by
    ext z
    have ha : A (R g z) = R (η g) (A z) :=
      Representation.IntertwiningMap.isIntertwining _ _ A.toIntertwiningMap g z
    change B (A (R g z)) = R (δ (η g)) (B (A z))
    rw [ha]
    exact Representation.IntertwiningMap.isIntertwining _ _ B.toIntertwiningMap _ _
  let D : Extension (η.trans δ) R := Representation.Equiv.mk
    (A.toLinearEquiv.trans B.toLinearEquiv) h
  have hd : Ω.comp D.toLinearMap = Ω := by
    ext z
    exact (LinearMap.congr_fun hB (A z)).trans (LinearMap.congr_fun hA z)
  rw [unique hΩ D C hd hC]
  exact fun _ => rfl

end Uniqueness
end BlockPermutation

open BlockPermutation in
theorem blockPermutation : BlockPermutationStatement.{i,g,v} := by
  classical
  intro I _ _ G _ V _ _ ρ N χ ℓ hir hd hℓ
  have hp (j : I) : ∃ x : V j, (ℓ j).val x = 1 := by
    obtain ⟨y, hy⟩ : ∃ y : V j, (ℓ j).val y ≠ 0 := by
      by_contra! h
      exact hℓ j (LinearMap.ext h)
    exact ⟨((ℓ j).val y)⁻¹ • y, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hy]⟩
  choose x hx using hp
  let Ω := productFunctional (fun j => (ℓ j).val)
  have hr := isIrreducible_external ρ (fun j => scalar (ℓ j) (hd j) (hℓ j))
  have hone : Ω (PiTensorProduct.tprod ℂ x) = 1 := by simp [Ω, hx]
  have hn : Ω ≠ 0 := fun h => one_ne_zero (by rw [← hone, h]; rfl)
  have hx0 : PiTensorProduct.tprod ℂ x ≠ 0 := fun h => one_ne_zero (by rw [← hone, h, map_zero])
  refine ⟨hr, hn, ?_⟩
  rintro η σ θ hη hθ ⟨A₀⟩
  have slotMap (j : I) : ∃ T : (ρ (σ j)).Equiv ((ρ j).comp (θ j).toMonoidHom),
      (ℓ j).val.comp T.toLinearMap = (ℓ (σ j)).val := by
    obtain ⟨f, hf⟩ := extract ρ η σ θ hη A₀ x hx0 j
    exact normalize (ℓ (σ j)) (ℓ j) (hd (σ j)) (hℓ (σ j)) (hℓ j) (θ j) (hθ j) f hf
  choose T hT using slotMap
  obtain ⟨A, ha⟩ := assemble ρ η σ θ hη T
  have hprod (y : ∀ j, V j) : (∏ j, (ℓ j).val (T j (y (σ j)))) = ∏ j, (ℓ j).val (y j) := by
    apply Fintype.prod_equiv σ
    intro j
    exact LinearMap.congr_fun (hT j) _
  have he : Ω.comp A.toLinearMap = Ω := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro y
    change Ω (A (PiTensorProduct.tprod ℂ y)) = Ω (PiTensorProduct.tprod ℂ y)
    rw [ha, productFunctional_tprod, productFunctional_tprod, hprod]
  refine ⟨A, he, fun C => unique hn A C he, ?_, ⟨T, hT, ha⟩, fun _ B C => compose hn A B C he⟩
  intro F hF
  have fac := factor ρ ℓ hd hℓ x hx F hF
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro y
  change F (A (PiTensorProduct.tprod ℂ y)) = F (PiTensorProduct.tprod ℂ y)
  rw [ha, fac, fac y, hprod]

end Langlands.Endoscopy.Tempered
