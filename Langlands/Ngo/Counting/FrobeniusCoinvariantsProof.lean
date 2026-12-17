import Langlands.Ngo.Counting.FrobeniusCoinvariants
import Langlands.Ngo.Counting.LoopNormProof
import Langlands.GroupTheory.CoinvariantExtension
import Langlands.Cohomology.Profinite.Dimension.Procyclic

/-! # Passing from inertia and Frobenius to the full group -/

namespace Langlands.Ngo.Counting

open GroupTheory Representation Multiplicative

universe u v w

private theorem invariant_of_dense_powers {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    {I : Subgroup Γ} {F : Γ} (hF : IsFrobeniusLift I F)
    {M : Type v} [AddCommGroup M] (ρ : Representation ℤ Γ M)
    (hc : ∀ m, IsLocallyConstant (fun g => ρ g m)) {D : Type w} (f : M → D)
    (hi : ∀ (i : I) m, f (ρ i.val m) = f m) (hf : ∀ m, f (ρ F m) = f m)
    (g : Γ) (m : M) : f (ρ g m) = f m := by
  have hp (n : ℕ) (x : M) : f (ρ (F ^ n) x) = f x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', map_mul, Module.End.mul_apply, hf, ih]
  have he : (fun k => f (ρ k m)) = (fun _ : Γ => f m) := by
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense ((hc m).comp f)
      (IsLocallyConstant.const _) hF.1
    rintro _ ⟨n, i, rfl⟩
    change f (ρ (F ^ n * i.val) m) = f m
    rw [map_mul, Module.End.mul_apply, hp, hi]
  exact congrFun he g

private theorem passing_to_torsion {D : Type u} [CommGroup D] {M : Type v} [AddCommGroup M]
    (e : D ≃* Multiplicative M) :
    ∃ et : CommGroup.torsion D ≃* Multiplicative ↥(Submodule.torsion ℤ M),
      ∀ x, ofAdd (et x).toAdd.val = e x.val := by
  have ht (d : D) : (e d).toAdd ∈ Submodule.torsion ℤ M ↔ d ∈ CommGroup.torsion D := by
    change (e d).toAdd ∈ (Submodule.torsion ℤ M).toAddSubgroup ↔ _
    rw [Submodule.torsion_int, ← e.comap_torsion]
    rfl
  let f : CommGroup.torsion D →* Multiplicative ↥(Submodule.torsion ℤ M) :=
    MonoidHom.mk' (fun d => ofAdd ⟨(e d.val).toAdd, (ht d.val).2 d.property⟩)
      (fun x y => congrArg ofAdd (Subtype.ext (congrArg toAdd (e.map_mul x.val y.val))))
  have hb : Function.Bijective f := by
    constructor
    · intro x y h
      exact Subtype.ext (e.injective (congrArg (fun z => ofAdd z.toAdd.val) h))
    · intro z
      obtain ⟨d, hd⟩ := e.surjective (ofAdd z.toAdd.val)
      refine ⟨⟨d, (ht d).1 (by rw [hd]; exact z.toAdd.property)⟩, ?_⟩
      exact congrArg ofAdd (Subtype.ext (congrArg toAdd hd))
  exact ⟨MulEquiv.ofBijective f hb, fun _ => rfl⟩

/-- Compare the classes of lifts in the two quotients by constructing inverse
maps using the universal properties of the coinvariants. -/
theorem frobeniusCoinvariants : FrobeniusCoinvariantsStatement.{u,v,w} := by
  intro Γ _ _ I F hF M _ ρ hc C _ sC hC P _ s q hq he hl
  let β : Representation ℤ I M := ρ.comp I.subtype
  let a := Coinvariants.mk β
  let b := Coinvariants.mk ρ
  have hI (i : I) : b ∘ₗ β i = b :=
    LinearMap.ext fun m => Coinvariants.mk_self_apply ρ i.val m
  let d : C →* Multiplicative ρ.Coinvariants :=
    AddMonoidHom.toMultiplicative (Coinvariants.lift β b hI).toAddMonoidHom
  have hd (m) : d (ofAdd (a m)) = ofAdd (b m) := rfl
  have hker : (twistChange sC).range ≤ d.ker := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨m, hm⟩ := Coinvariants.mk_surjective β c.toAdd
    have hm' : c = ofAdd (a m) := congrArg ofAdd hm.symm
    change d (c * (sC c)⁻¹) = 1
    rw [map_mul, map_inv, hm', hC, hd, hd, Coinvariants.mk_self_apply, mul_inv_cancel]
  let f := QuotientGroup.lift (twistChange sC).range d hker
  have hf (m) : f (twistClass sC (ofAdd (a m))) = ofAdd (b m) := rfl
  let g : M →ₗ[ℤ] Additive (TwistCoinvariants sC) :=
    (MonoidHom.toAdditiveRight (twistClass sC)).toIntLinearMap.comp a
  have hg (k : Γ) : g ∘ₗ ρ k = g := by
    apply LinearMap.ext
    apply invariant_of_dense_powers hF ρ hc g _ _ k
    · intro i m
      change Additive.ofMul (twistClass sC (ofAdd (Coinvariants.mk β (β i m)))) = _
      rw [Coinvariants.mk_self_apply]
      rfl
    · intro m
      change Additive.ofMul (twistClass sC (ofAdd (Coinvariants.mk β (ρ F m)))) = _
      rw [← hC, twistClass_apply]
      rfl
  let r : Multiplicative ρ.Coinvariants →* TwistCoinvariants sC :=
    MonoidHom.toAdditiveRight.symm (Coinvariants.lift ρ g hg).toAddMonoidHom
  have hr (m) : r (ofAdd (b m)) = twistClass sC (ofAdd (a m)) := rfl
  have hbij : Function.Bijective f := by
    constructor
    · apply Function.LeftInverse.injective (g := r)
      intro x
      obtain ⟨c, rfl⟩ := QuotientGroup.mk'_surjective (twistChange sC).range x
      obtain ⟨m, hm⟩ := Coinvariants.mk_surjective β c.toAdd
      have hm' : c = ofAdd (a m) := congrArg ofAdd hm.symm
      rw [hm']
      exact hr m
    · intro x
      obtain ⟨m, hm⟩ := Coinvariants.mk_surjective ρ x.toAdd
      exact ⟨twistClass sC (ofAdd (a m)), (hf m).trans (congrArg ofAdd hm)⟩
  obtain ⟨e, heq⟩ := (coinvariantExtension.{w,v,0} P C s sC q hq he hl).1
  let E := e.trans (MulEquiv.ofBijective f hbij)
  have hE (p m) (h : q p = ofAdd (a m)) : E (twistClass s p) = ofAdd (b m) := by
    change f (e (twistClass s p)) = _
    rw [heq, h, hf]
  refine ⟨E, ⟨hE, passing_to_torsion E⟩, ?_⟩
  intro e' he'
  apply MulEquiv.ext
  intro x
  obtain ⟨p, rfl⟩ := QuotientGroup.mk'_surjective (twistChange s).range x
  obtain ⟨m, hm⟩ := Coinvariants.mk_surjective β (q p).toAdd
  have h : q p = ofAdd (a m) := congrArg ofAdd hm.symm
  exact (he'.1 p m h).trans (hE p m h).symm

end Langlands.Ngo.Counting
