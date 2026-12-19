import Langlands.Ngo.Local.PicardComponentAction

/-! # Extending the Frobenius formulas by density -/

namespace Langlands.Ngo.Local

open Multiplicative

universe u v w r t

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {I : Subgroup Γ} {F : Γ}
  {M : Type v} [AddCommGroup M] {X : Type w} [CommGroup X]

private theorem dense_orbits {D : Type*}
    (hF : Dense {γ : Γ | ∃ (n : ℕ) (i : I), γ = F ^ n * i.val})
    (f g : Γ → D) (hf : IsLocallyConstant f) (hg : IsLocallyConstant g)
    (hi : ∀ i : I, f i.val = g i.val) (b : D → D)
    (h₁ : ∀ γ, f (F * γ) = b (f γ)) (h₂ : ∀ γ, g (F * γ) = b (g γ)) :
    f = g := by
  let _ : TopologicalSpace D := ⊥
  let _ : DiscreteTopology D := ⟨rfl⟩
  apply Continuous.ext_on hF hf.continuous hg.continuous
  rintro _ ⟨n, i, rfl⟩
  induction n with
  | zero => simpa using hi i
  | succ n ih => rw [pow_succ', mul_assoc, h₁, h₂, ih]

private theorem descend_orbit [I.Normal]
    (hF : Dense {γ : Γ | ∃ (n : ℕ) (i : I), γ = F ^ n * i.val})
    (ρ : Representation ℤ Γ M) (hc : ∀ m, IsLocallyConstant (fun γ => ρ γ m))
    (d : Multiplicative M →* X) (hd : Function.Surjective d)
    (hi : ∀ (i : I) m, d (ofAdd (ρ i.val m)) = d (ofAdd m))
    (U : MulAut X) (hu : ∀ m, U (d (ofAdd m)) = d (ofAdd (ρ F m))) :
    let q := QuotientGroup.mk' I
    ∃ A : (Γ ⧸ I) →* MulAut X,
      (∀ γ m, A (q γ) (d (ofAdd m)) = d (ofAdd (ρ γ m))) ∧
      (∀ x, IsLocallyConstant (fun σ => A σ x)) ∧ A (q F) = U ∧
      (∀ B : (Γ ⧸ I) →* MulAut X, (∀ γ m, B (q γ) (d (ofAdd m)) =
        d (ofAdd (ρ γ m))) → B = A) ∧
      ∀ {T : Type t} [CommGroup T] (χ : X →* T), (∀ x, χ (U x) = χ x) ↔
        ∀ γ m, χ (d (ofAdd (ρ γ m))) = χ (d (ofAdd m)) := by
  let p := fun m : M => d (ofAdd m)
  have hp : Function.Surjective p := fun x => by
    obtain ⟨m, rfl⟩ := hd x
    exact ⟨m.toAdd, rfl⟩
  have hmul (m n : M) : p (m + n) = p m * p n := d.map_mul (ofAdd m) (ofAdd n)
  have step (m : M) (γ : Γ) : p (ρ (F * γ) m) = U (p (ρ γ m)) := by
    rw [map_mul, Module.End.mul_apply]
    exact (hu _).symm
  have stable (γ : Γ) (m n : M) (h : p m = p n) : p (ρ γ m) = p (ρ γ n) := by
    apply congrFun (dense_orbits hF _ _ ((hc m).comp p) ((hc n).comp p) _ U (step m) (step n)) γ
    intro i
    exact (hi i m).trans (h.trans (hi i n).symm)
  let a := fun (γ : Γ) (x : X) => p (ρ γ (Function.surjInv hp x))
  have ha (γ : Γ) (m : M) : a γ (p m) = p (ρ γ m) :=
    stable γ _ _ (Function.surjInv_eq hp _)
  have one (x : X) : a 1 x = x := by
    obtain ⟨m, rfl⟩ := hp x
    rw [ha, map_one, Module.End.one_apply]
  have mul (γ δ : Γ) (x : X) : a (γ * δ) x = a γ (a δ x) := by
    obtain ⟨m, rfl⟩ := hp x
    rw [ha (γ * δ) m, ha δ m, ha γ (ρ δ m), map_mul, Module.End.mul_apply]
  let e (γ : Γ) : MulAut X :=
    { toFun := a γ
      invFun := a γ⁻¹
      left_inv := fun x => by rw [← mul, inv_mul_cancel, one]
      right_inv := fun x => by rw [← mul, mul_inv_cancel, one]
      map_mul' := fun x y => by
        obtain ⟨m, rfl⟩ := hp x
        obtain ⟨n, rfl⟩ := hp y
        rw [← hmul, ha, ha, ha, map_add, hmul] }
  let E : Γ →* MulAut X := MonoidHom.mk' e (fun γ δ => MulEquiv.ext (mul γ δ))
  have hI : I ≤ E.ker := by
    intro i hi'
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := hp x
    exact (ha i m).trans (hi ⟨i, hi'⟩ m)
  let A := QuotientGroup.lift I E hI
  let q := QuotientGroup.mk' I
  have hA (γ : Γ) (m : M) : A (q γ) (p m) = p (ρ γ m) := ha γ m
  refine ⟨A, hA, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨m, rfl⟩ := hp x
    have h : IsLocallyConstant (fun γ => A (q γ) (p m)) := by
      simp only [hA]
      exact (hc m).comp p
    exact fun s => (QuotientGroup.isQuotientMap_mk I).isOpen_preimage.mp (h s)
  · apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := hp x
    exact (hA F m).trans (hu m).symm
  · intro B hB
    apply MonoidHom.ext
    intro σ
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective I σ
    apply MulEquiv.ext
    intro x
    obtain ⟨m, rfl⟩ := hp x
    exact (hB γ m).trans (hA γ m).symm
  · intro T _ χ
    constructor
    · intro hχ γ m
      have hstep (δ : Γ) : χ (p (ρ (F * δ) m)) = χ (p (ρ δ m)) := by
        rw [step, hχ]
      exact congrFun (dense_orbits hF _ _ ((hc m).comp (χ ∘ p))
        (IsLocallyConstant.const (χ (p m))) (fun i => congrArg χ (hi i m))
        id hstep (fun _ => rfl)) γ
    · intro hχ x
      obtain ⟨m, rfl⟩ := hp x
      exact (congrArg χ (hu m)).trans (hχ F m)

theorem picardComponentAction : PicardComponentActionStatement.{u,v,w,r,t} := by
  intro Γ _ _ I _ F hF M _ ρ hc X Y _ _ d g hd hg hi U V hu hv
  obtain ⟨A, hA, hcA, hU, ha, hχ⟩ := descend_orbit.{u,v,w,t} hF ρ hc d hd hi U hu
  obtain ⟨B, hB, hcB, hV, hb, hψ⟩ := descend_orbit.{u,v,r,t} hF ρ hc (g.comp d)
    (hg.comp hd) (fun i m => congrArg g (hi i m)) V
    (fun m => (hv _).trans (congrArg g (hu m)))
  refine ⟨(A, B), ⟨hA, hB, hcA, hcB, hU, hV, ?_, fun {_} _ => ⟨hχ, hψ⟩⟩, ?_⟩
  · intro σ x
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk'_surjective I σ
    obtain ⟨m, rfl⟩ := hd x
    exact (hB γ m.toAdd).trans (congrArg g (hA γ m.toAdd).symm)
  · intro c h
    exact Prod.ext (ha c.1 h.1) (hb c.2 h.2.1)

end Langlands.Ngo.Local
