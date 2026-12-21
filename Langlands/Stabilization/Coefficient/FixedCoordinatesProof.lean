import Langlands.Stabilization.Coefficient.FixedCoordinates
import Langlands.Endoscopy.LocalDuality.ComponentsProof

/-! # Matrix evaluation and the components of fixed centres -/

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Data Endoscopy.Parameter Endoscopy.LocalDuality Multiplicative Representation

universe u

variable {W : Type u} [Group W] {F : Type} [Field F]

section Coordinates

variable {n : ℕ} {p : W →* Gal(AlgebraicClosure F/F)} {B : Subgroup (ComplexGL n × W)}
  {Z : Subgroup (ComplexGL n)} (C : CentreModel p B Z)

/-- A description by pullback of characters along a surjection gives a topological
isomorphism. For continuity of the inverse to pullback, lift one coordinate at a time. -/
private theorem coordinatesOfSurjective {X Γ : Type} [AddCommGroup X] [Group Γ]
    (ρ : Representation ℤ Γ X) (q : C.M →ₗ[ℤ] X) (hq : Function.Surjective q)
    (U : Subgroup (ComplexGL n)) (hle : U ≤ Z)
    (hU : ∀ z : Z, z.val ∈ U ↔ ∃ χ : fixedDual ρ,
      χ.val.comp q.toAddMonoidHom.toMultiplicative = C.eval z) :
    ∃ e : U ≃ₜ* fixedDual ρ, ∀ z,
      (C.eval.symm ((e z).val.comp q.toAddMonoidHom.toMultiplicative)).val = z.val := by
  let g : fixedDual ρ →* Z := C.eval.symm.toMonoidHom.comp
    { toFun := fun χ => χ.val.comp q.toAddMonoidHom.toMultiplicative
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hg (χ : fixedDual ρ) : C.eval (g χ) = χ.val.comp q.toAddMonoidHom.toMultiplicative :=
    C.eval.apply_symm_apply _
  let f := (Z.subtype.comp g).codRestrict U fun χ => (hU (g χ)).mpr ⟨χ, (hg χ).symm⟩
  have hf : Function.Bijective f := by
    constructor
    · intro χ ψ he
      have h : g χ = g ψ := Subtype.ext (congrArg (fun u : U => u.val) he)
      have hc := congrArg C.eval h
      rw [hg, hg] at hc
      refine Subtype.ext (MonoidHom.ext fun x => ?_)
      obtain ⟨m, hm⟩ := hq x.toAdd
      change χ.val (ofAdd x.toAdd) = ψ.val (ofAdd x.toAdd)
      rw [← hm]
      exact DFunLike.congr_fun hc (ofAdd m)
    · intro z
      let z' : Z := ⟨z.val, hle z.property⟩
      obtain ⟨χ, hχ⟩ := (hU z').mp z.property
      exact ⟨χ, Subtype.ext (congrArg (fun u : Z => u.val) (C.eval.injective ((hg χ).trans hχ)))⟩
  let e := MulEquiv.ofBijective f hf
  have hc : Continuous g := by
    apply C.inducing.continuous_iff.mpr
    refine continuous_pi fun m => ?_
    change Continuous (fun χ => C.eval (g χ) (ofAdd m))
    simp only [hg]
    exact (continuous_apply (q m)).comp (show Continuous (coordinates ρ) from continuous_induced_dom)
  have hi : Continuous e.symm := by
    apply (continuous_induced_rng (f := coordinates ρ)).mpr
    refine continuous_pi fun x => ?_
    obtain ⟨m, rfl⟩ := hq x
    let i : U → Z := fun z => ⟨z.val, hle z.property⟩
    have hgi (z : U) : g (e.symm z) = i z :=
      Subtype.ext (congrArg (fun u : U => u.val) (e.apply_symm_apply z))
    have hval (z : U) : coordinates ρ (e.symm z) (q m) = C.eval (i z) (ofAdd m) := by
      rw [← hgi, hg]
      rfl
    change Continuous (fun z => coordinates ρ (e.symm z) (q m))
    simp only [hval]
    have hcont : Continuous i := continuous_subtype_val.subtype_mk _
    exact (continuous_apply m).comp (C.inducing.continuous.comp hcont)
  have he : Continuous e := (continuous_subtype_val.comp hc).subtype_mk _
  exact ⟨{ e.symm with continuous_toFun := hi, continuous_invFun := he },
    fun z => congrArg (fun u : U => u.val) (e.apply_symm_apply z)⟩

/-- Each action on the character module occurs already on a lift. -/
private theorem actionLift (hd : DenseRange p) (hl : ∀ w, ∃ b ∈ B, b.2 = w)
    (σ : Gal(AlgebraicClosure F/F)) : ∃ b ∈ B, C.ρ (p b.2) = C.ρ σ := by
  have ho := C.smooth.preimage (show Continuous (fun τ => σ⁻¹ * τ) from
    continuous_const.mul continuous_id)
  obtain ⟨w, hw⟩ := hd.exists_mem_open ho ⟨σ, by
    change σ⁻¹ * σ ∈ C.ρ.ker
    rw [inv_mul_cancel]
    exact C.ρ.ker.one_mem⟩
  obtain ⟨b, hb, hbw⟩ := hl w
  exact ⟨b, hb, hbw.symm ▸ (MonoidHom.eq_iff C.ρ).mpr hw⟩

private theorem centralizes_iff (hd : DenseRange p) (hl : ∀ w, ∃ b ∈ B, b.2 = w) (z : Z) :
    MonoidHom.inl (ComplexGL n) W z.val ∈ Subgroup.centralizer (B : Set _) ↔
      C.eval z ∈ fixedDual C.ρ := by
  constructor
  · intro hz σ m
    obtain ⟨b, hb, he⟩ := actionLift C hd hl σ
    obtain ⟨y, hy, h⟩ := C.action b hb z
    have hc : b.1 * z.val = z.val * b.1 := congrArg Prod.fst
      (Subgroup.mem_centralizer_iff.mp hz b hb)
    have : y = z := Subtype.ext (by rw [hy, hc, mul_inv_cancel_right])
    subst y
    rw [← he]
    exact h m
  · intro hz
    refine Subgroup.mem_centralizer_iff.mpr fun b hb => ?_
    obtain ⟨y, hy, h⟩ := C.action b hb z
    have he : y = z := by
      apply C.eval.injective
      refine MonoidHom.ext fun x => ?_
      let σ := p b.2
      have hm : C.ρ σ (C.ρ σ⁻¹ x.toAdd) = x.toAdd := by
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
      have heval := (h (C.ρ σ⁻¹ x.toAdd)).trans (hz σ (C.ρ σ⁻¹ x.toAdd)).symm
      change C.eval y (ofAdd (C.ρ σ (C.ρ σ⁻¹ x.toAdd))) =
        C.eval z (ofAdd (C.ρ σ (C.ρ σ⁻¹ x.toAdd))) at heval
      rw [hm] at heval
      exact heval
    subst y
    refine Prod.ext (mul_inv_eq_iff_eq_mul.mp hy.symm) ?_
    change b.2 * 1 = 1 * b.2
    rw [mul_one, one_mul]

/-- Both fixed centres arise by taking the kernel of projection to `W` and
centralizing the full subgroup. -/
private theorem fixedCentreCoordinates (hd : DenseRange p) (hl : ∀ w, ∃ b ∈ B, b.2 = w)
    (Y : Subgroup (ComplexGL n)) (hin : ∀ y ∈ Y, MonoidHom.inl (ComplexGL n) W y ∈ B)
    (E : CentreModel p B (Y ⊓ Subgroup.centralizer (Y : Set _))) :
    let U := Y ⊓ (Subgroup.centralizer (B : Set _)).comap (MonoidHom.inl _ W)
    ∃ e : U ≃ₜ* fixedDual E.ρ, ∀ z, (E.eval.symm (e z).val).val = z.val := by
  intro U
  have hle : U ≤ Y ⊓ Subgroup.centralizer (Y : Set _) := by
    intro z hz
    refine ⟨hz.1, Subgroup.mem_centralizer_iff.mpr fun y hy => ?_⟩
    exact congrArg Prod.fst (Subgroup.mem_centralizer_iff.mp hz.2 _ (hin y hy))
  apply coordinatesOfSurjective E E.ρ LinearMap.id Function.surjective_id U hle
  intro z
  constructor
  · intro hz
    exact ⟨⟨E.eval z, (centralizes_iff E hd hl z).mp hz.2⟩, rfl⟩
  · rintro ⟨χ, hχ⟩
    refine ⟨z.property.1, (centralizes_iff E hd hl z).mpr ?_⟩
    rw [← hχ]
    exact χ.property

private theorem splitMap_surjective : Function.Surjective C.splitMap :=
  (Submodule.torsion ℤ (Coinvariants C.ρ)).mkQ_surjective.comp (Coinvariants.mk_surjective C.ρ)

/-- Restriction to torsion detects the component, so the identity component
consists of precisely the characters of the quotient by torsion. -/
private theorem connected_iff_factor (κ : fixedDual C.ρ) :
    κ ∈ Subgroup.connectedComponentOfOne (fixedDual C.ρ) ↔
    ∃ χ : Multiplicative C.splitLattice →* ℂˣ,
      χ.comp C.splitMap.toAddMonoidHom.toMultiplicative = κ.val := by
  obtain ⟨_, _, d, hd⟩ := componentDuality C.ρ
  have hcomp : κ ∈ Subgroup.connectedComponentOfOne (fixedDual C.ρ) ↔
      torsionRestriction C.ρ κ = 1 := by
    rw [← hd, ← map_one d, d.injective.eq_iff]
    exact (QuotientGroup.eq_one_iff κ).symm
  rw [hcomp]
  let T := Submodule.torsion ℤ (Coinvariants C.ρ)
  constructor
  · intro h
    let g := (onCoinvariants C.ρ κ).toAdditiveRight.toIntLinearMap
    have hg : T ≤ LinearMap.ker g := by
      intro x hx
      exact congrArg Additive.ofMul (DFunLike.congr_fun h (ofAdd ⟨x, hx⟩))
    exact ⟨(T.liftQ g hg).toAddMonoidHom.toMultiplicativeLeft, rfl⟩
  · rintro ⟨χ, hχ⟩
    refine MonoidHom.ext fun t => ?_
    obtain ⟨m, hm⟩ := Coinvariants.mk_surjective C.ρ t.toAdd.val
    have hzero : C.splitMap m = 0 := by
      change T.mkQ (Coinvariants.mk C.ρ m) = 0
      rw [hm, T.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero T).mpr t.toAdd.property
    change onCoinvariants C.ρ κ (ofAdd t.toAdd.val) = 1
    rw [← hm]
    change κ.val (ofAdd m) = 1
    rw [← hχ]
    change χ (ofAdd (C.splitMap m)) = 1
    rw [hzero, ofAdd_zero, map_one]

end Coordinates

section Transport

variable {U V : Type} [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
  [Group V] [TopologicalSpace V] [IsTopologicalGroup V]

private theorem map_connected (e : U ≃ₜ* V) :
    (Subgroup.connectedComponentOfOne U).map (e.toMulEquiv : U →* V) =
      Subgroup.connectedComponentOfOne V := by
  have hf := (show Continuous e from e.continuous).mapsTo_connectedComponent 1
  have hb := (show Continuous e.symm from e.symm.continuous).mapsTo_connectedComponent 1
  rw [map_one] at hf hb
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hf hx
  · intro y hy
    exact ⟨e.symm y, hb hy, e.apply_symm_apply y⟩

private theorem orders {Γ M : Type} [Group Γ] [AddCommGroup M] [Module.Finite ℤ M]
    {ρ : Representation ℤ Γ M} (e : U ≃ₜ* fixedDual ρ) :
    componentOrder U = Nat.card (Components ρ) ∧ 0 < componentOrder U := by
  have h : componentOrder U = Nat.card (Components ρ) := by
    rw [componentOrder, ← Subgroup.index_map_equiv _ e.toMulEquiv, map_connected e,
      Subgroup.index_eq_card]
  have : Finite (Components ρ) := (componentDuality ρ).2.1
  exact ⟨h, h.symm ▸ Nat.card_pos⟩

end Transport

section Twist

variable [TopologicalSpace W] [NumberField F] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (A : GlobalData F D)

/-- Express the neutral subgroup in the ambient matrix centre by lifting
characters through the torsion-free coinvariants. -/
private theorem neutral_iff (e : fixedG L ≃ₜ* fixedDual A.G.ρ)
    (he : ∀ z, (A.G.eval.symm (e z).val).val = z.val) (z : center L.toMatrixLGroup) :
    z.val ∈ neutral (fixedG L) ↔ ∃ χ : Multiplicative A.G.splitLattice →* ℂˣ,
      χ.comp A.G.splitMap.toAddMonoidHom.toMultiplicative = A.G.eval z := by
  constructor
  · rintro ⟨u, hu, huz⟩
    have hm : e u ∈ Subgroup.connectedComponentOfOne (fixedDual A.G.ρ) := by
      rw [← map_connected e]
      exact ⟨u, hu, rfl⟩
    obtain ⟨χ, hχ⟩ := (connected_iff_factor A.G (e u)).mp hm
    have hz : A.G.eval.symm (e u).val = z := Subtype.ext ((he u).trans huz)
    exact ⟨χ, hχ.trans (A.G.eval.symm_apply_eq.mp hz)⟩
  · rintro ⟨χ, hχ⟩
    have hf : A.G.eval z ∈ fixedDual A.G.ρ := by
      rw [← hχ]
      intro σ m
      exact congrArg (fun x => χ (ofAdd ((Submodule.torsion ℤ (Coinvariants A.G.ρ)).mkQ x)))
        (Coinvariants.mk_self_apply A.G.ρ σ m)
    let κ : fixedDual A.G.ρ := ⟨A.G.eval z, hf⟩
    have hm := (connected_iff_factor A.G κ).mpr ⟨χ, hχ⟩
    rw [← map_connected e] at hm
    obtain ⟨u, hu, hκ⟩ := hm
    have heu : (e u).val = A.G.eval z := congrArg (fun t : fixedDual A.G.ρ => t.val) hκ
    refine ⟨u, hu, ?_⟩
    change u.val = z.val
    rw [← he u, heu, A.G.eval.symm_apply_apply]

private theorem mem_kappa_iff {X : Type} [AddCommGroup X] (θ : X ≃ₗ[ℤ] X)
    (χ : Multiplicative X →* ℂˣ) :
    χ ∈ Kappa θ ↔ ∀ x, χ (ofAdd (θ x)) = χ (ofAdd x) := by
  constructor
  · intro h x
    have he := h (ofAdd (1 : ℤ)) x
    rw [twistPowers_one] at he
    exact he
  · intro h n x
    change χ (ofAdd ((θ ^ n.toAdd) x)) = χ (ofAdd x)
    refine zpow_induction_left (g := θ) (P := fun a => χ (ofAdd (a x)) = χ (ofAdd x))
      rfl (fun a ha => (h (a x)).trans ha) (fun a ha => ?_) n.toAdd
    have hi := h (θ.symm (a x))
    rw [θ.apply_symm_apply] at hi
    exact hi.symm.trans ha

/-- The twist acts by pullback on the character of the neutral group. -/
private theorem twist_iff (z : center L.toMatrixLGroup)
    (χ : Multiplicative A.G.splitLattice →* ℂˣ)
    (hχ : χ.comp A.G.splitMap.toAddMonoidHom.toMultiplicative = A.G.eval z) :
    z.val ∈ Subgroup.centralizer {L.twist} ↔ χ ∈ Kappa A.θ := by
  obtain ⟨y, hy, hev⟩ := A.twist z
  have he (m : A.G.M) : A.G.eval y (ofAdd m) = χ (ofAdd (A.θ (A.G.splitMap m))) := by
    rw [hev, A.descends, ← hχ]
    rfl
  rw [Subgroup.mem_centralizer_singleton_iff, mem_kappa_iff]
  constructor
  · intro hc x
    obtain ⟨m, rfl⟩ := splitMap_surjective A.G x
    have hyz : y = z := Subtype.ext (hy.trans (mul_inv_eq_iff_eq_mul.mpr hc.symm))
    rw [← he, hyz, ← hχ]
    rfl
  · intro h
    have hyz : y = z := by
      apply A.G.eval.injective
      refine MonoidHom.ext fun x => ?_
      change A.G.eval y (ofAdd x.toAdd) = A.G.eval z (ofAdd x.toAdd)
      rw [he, h, ← hχ]
      rfl
    subst y
    exact (mul_inv_eq_iff_eq_mul.mp hy.symm).symm

private theorem kappaCoordinates (e : fixedG L ≃ₜ* fixedDual A.G.ρ)
    (he : ∀ z, (A.G.eval.symm (e z).val).val = z.val) :
    ∃ f : kappaG L ≃ₜ* Kappa A.θ, ∀ z,
      (A.G.eval.symm ((f z).val.comp A.G.splitMap.toAddMonoidHom.toMultiplicative)).val = z.val := by
  have hle : kappaG L ≤ center L.toMatrixLGroup := by
    intro z hz
    obtain ⟨u, _, rfl⟩ := hz.1
    change u.val ∈ center L.toMatrixLGroup
    rw [← he u]
    exact (A.G.eval.symm (e u).val).property
  apply coordinatesOfSurjective A.G (twistPowers A.θ) A.G.splitMap (splitMap_surjective A.G)
    (kappaG L) hle
  intro z
  constructor
  · rintro ⟨hz, hc⟩
    obtain ⟨χ, hχ⟩ := (neutral_iff A e he z).mp hz
    exact ⟨⟨χ, (twist_iff A z χ hχ).mp hc⟩, hχ⟩
  · rintro ⟨χ, hχ⟩
    exact ⟨(neutral_iff A e he z).mpr ⟨χ.val, hχ⟩, (twist_iff A z χ.val hχ).mpr χ.property⟩

end Twist

/-- Evaluation identifies the two fixed matrix centres and the twist-fixed
subgroup of the neutral ambient centre, including their component orders. -/
theorem fixedCoordinates : FixedCoordinatesStatement.{u} := by
  intro W _ _ F _ _ L a D A
  obtain ⟨s, _, hs⟩ := D.split
  have hlH : ∀ w, ∃ b ∈ D.group, b.2 = w := fun w => ⟨s w, hs w⟩
  have hlG : ∀ w, ∃ b ∈ L.group, b.2 = w := fun w => ⟨s w, D.le (hs w).1, (hs w).2⟩
  obtain ⟨eG, hG⟩ := fixedCentreCoordinates A.dense hlG L.dual (fun _ h => h) A.G
  obtain ⟨eH, hH⟩ := fixedCentreCoordinates A.dense hlH D.dual (fun _ h => h) A.H
  obtain ⟨eK, hK⟩ := kappaCoordinates A eG hG
  have : Module.Finite ℤ (Coinvariants A.G.ρ) := Coinvariants.instFinite A.G.ρ
  obtain ⟨cG, pG⟩ := orders eG
  obtain ⟨cH, pH⟩ := orders eH
  obtain ⟨cK, pK⟩ := orders eK
  exact ⟨⟨eG, hG⟩, ⟨eH, hH⟩, ⟨eK, hK⟩, cG, cH, cK, pG, pH, pK⟩

end Langlands.Stabilization.Coefficient
