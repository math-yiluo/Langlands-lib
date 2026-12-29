import Langlands.Endoscopy.Cover.RealRho
import Langlands.Endoscopy.Cover.RealKernelProof
import Langlands.Endoscopy.Cover.RealPushoutProof
import Langlands.Endoscopy.Cover.FinitePushoutProof

/-! # Identifying the Cartan ρ-cover by its period character -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open Langlands.RealReductive Representation GroupTheory

universe u v w r s t

section Logarithms

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra} {P : Finset (𝔥 →ₗ[ℝ] ℂ)}
  {Γ M : Type w} [Group Γ] [AddCommGroup M] {c : RealConjugation Γ} {ρ : Representation ℤ Γ M}
  {A : Type r} [Group A] [TopologicalSpace A]
  {D : GroupExtension (RealKernel ρ) A (R.cartanSubgroup 𝔥)}
  {Y : Type s} [Group Y] [TopologicalSpace Y] (L : CartanLogarithms R 𝔥 P c ρ D Y)

private lemma exp_half_sq (a : P) (y : Y) :
    Complex.exp (L.log a y / 2) ^ 2 = (R.cartanRootCharacter 𝔥 a.val (D.rightHom (L.proj y)) : ℂ) := by
  rw [sq, ← Complex.exp_add, add_halves, L.root]

private lemma period_product (m : M) :
    (∏ a : P, Complex.exp (L.log a (L.period (ρ c.σ m)) / 2)) =
      ∏ a : P, Complex.exp (L.log a (L.period m) / 2) := by
  refine Fintype.prod_equiv L.perm _ _ fun a => ?_
  rcases L.conjugation a m with h | h
  · rw [h]
  · rw [h, neg_div, Complex.exp_neg]
    apply inv_eq_of_mul_eq_one_right
    rw [← sq, exp_half_sq, L.period_proj, D.rightHom_inl, map_one, Units.val_one]

private theorem descend_half_sum :
    ∃ b : A →ₜ* ℂˣ,
      (∀ y, (b (L.proj y) : ℂ) = ∏ a : P, Complex.exp (L.log a y / 2)) ∧
      ∀ x, b x ^ 2 = R.rhoSquareCharacter 𝔥 P (D.rightHom x) := by
  let f : Y →* ℂˣ :=
    { toFun := fun y => Units.mk0 (∏ a : P, Complex.exp (L.log a y / 2))
        (Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _)
      map_one' := by
        apply Units.ext
        apply Finset.prod_eq_one
        intro a _
        have h := L.add a 1 1
        rw [one_mul, left_eq_add] at h
        simp [h]
      map_mul' := by
        intro x y
        apply Units.ext
        change (∏ a : P, Complex.exp (L.log a (x * y) / 2)) =
          (∏ a : P, Complex.exp (L.log a x / 2)) * ∏ a : P, Complex.exp (L.log a y / 2)
        simp only [L.add, add_div, Complex.exp_add, Finset.prod_mul_distrib] }
  have hf : Continuous f := by
    apply Units.isEmbedding_val₀.continuous_iff.mpr
    exact continuous_finsetProd _ fun a _ => Complex.continuous_exp.comp ((L.continuous a).div_const _)
  have hk : L.proj.toMonoidHom.ker ≤ f.ker := by
    intro y hy
    obtain ⟨m,rfl⟩ := L.relation y hy
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext (period_product L m)
  let b := L.proj.toMonoidHom.liftOfSurjective L.quotient.surjective ⟨f,hk⟩
  have hb (y) : b (L.proj y) = f y := by
    change b (L.proj.toMonoidHom y) = _
    simp only [b, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  have hcont : Continuous b := L.quotient.isQuotientMap.continuous_iff.mpr (by
    rw [show b ∘ L.proj = f from funext hb]; exact hf)
  refine ⟨⟨b,hcont⟩,fun y => congrArg Units.val (hb y),?_⟩
  intro x
  obtain ⟨y,rfl⟩ := L.quotient.surjective x
  change (b (L.proj y)) ^ 2 = _
  rw [hb]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  change (∏ a : P, Complex.exp (L.log a y / 2)) ^ 2 = _
  rw [← Finset.prod_pow]
  simp only [exp_half_sq, RealReductiveGroup.rhoSquareCharacter,
    MonoidHom.finsetProd_apply, Units.coe_prod]
  exact Finset.prod_coe_sort P (fun a => (R.cartanRootCharacter 𝔥 a (D.rightHom (L.proj y)) : ℂ))

end Logarithms

private theorem square_on_pushout {K A H X : Type*} [CommGroup K] [Group A] [Group H] [Group X]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace X]
    (D : GroupExtension K A H) (hc : D.inl.range ≤ Subgroup.center A)
    (p : K →ₜ* rootsOfUnity 2 ℂ) (S : GroupExtension (rootsOfUnity 2 ℂ) X H)
    (v : A →* X) (he : IsKernelPushout D hc p S v)
    (b : A →ₜ* ℂˣ) (hb : ∀ k, b (D.inl k) = (p k).val)
    (ξ : H →* ℂˣ) (hsq : ∀ a, b a ^ 2 = ξ (D.rightHom a)) :
    ∃ θ : X →ₜ* ℂˣ, (∀ k, θ (S.inl k) = k.val) ∧ (∀ a, θ (v a) = b a) ∧
      ∀ x, θ x ^ 2 = ξ (S.rightHom x) := by
  obtain ⟨e,hi,hv,hr⟩ := he
  let N := centralPushoutRelation D hc (kernelToCenter p)
  let f := centralPushoutLift D hc (kernelToCenter p) (rootsOfUnity 2 ℂ).subtype
    b.toMonoidHom (fun _ _ => Commute.all _ _) (MonoidHom.ext fun k => (hb k).symm)
  have hf : Continuous f := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    change Continuous (fun z : rootsOfUnity 2 ℂ × A => (z.1 : ℂˣ) * b z.2)
    exact (continuous_subtype_val.comp continuous_fst).mul (b.continuous.comp continuous_snd)
  let θ : X →ₜ* ℂˣ := ⟨f.comp e.symm.toMonoidHom,hf.comp e.symm.continuous⟩
  have hθ (y) : θ (e y) = f y := by
    change f (e.symm (e y)) = _
    rw [e.symm_apply_apply]
  refine ⟨θ,?_,?_,?_⟩
  · intro k
    rw [← hi, hθ]
    change k.val * b 1 = _
    rw [map_one, mul_one]
  · intro a
    rw [← hv, hθ]
    exact one_mul _
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [hθ,hr]
  obtain ⟨⟨k,a⟩,rfl⟩ := QuotientGroup.mk'_surjective N y
  change (k.val * b a) ^ 2 = ξ (D.rightHom a)
  rw [mul_pow, (mem_rootsOfUnity 2 k.val).mp k.property, one_mul, hsq]

private theorem square_coordinates {𝔸 G X : Type*}
    [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (P : Finset (𝔥 →ₗ[ℝ] ℂ))
    [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    (S : GroupExtension (rootsOfUnity 2 ℂ) X (R.cartanSubgroup 𝔥))
    (hs : TopologicalGroup.IsSES S.inl S.rightHom)
    (θ : X →ₜ* ℂˣ) (hi : ∀ k, θ (S.inl k) = k.val)
    (hsq : ∀ x, θ x ^ 2 = R.rhoSquareCharacter 𝔥 P (S.rightHom x)) :
    ∃ e : X ≃ₜ* R.rhoCover 𝔥 P, ∀ x, (e x).val = (S.rightHom x, θ x) := by
  let g : X →* R.rhoCover 𝔥 P := (S.rightHom.prod θ.toMonoidHom).codRestrict _ hsq
  have hg : Continuous g := (hs.isOpenQuotientMap.continuous.prodMk θ.continuous).subtype_mk _
  have hbij : Function.Bijective g := by
    constructor
    · apply (injective_iff_map_eq_one g).mpr
      intro x hx
      have hp : S.rightHom x = 1 := congrArg (fun y : R.rhoCover 𝔥 P => y.val.1) hx
      obtain ⟨k,rfl⟩ := (hs.mulExact x).mp hp
      have ht : θ (S.inl k) = 1 := congrArg (fun y : R.rhoCover 𝔥 P => y.val.2) hx
      rw [hi] at ht
      rw [show k = 1 from Subtype.ext ht, map_one]
    intro y
    obtain ⟨x,hx⟩ := S.rightHom_surjective y.val.1
    have hy : y.val.2 ^ 2 = R.rhoSquareCharacter 𝔥 P y.val.1 := y.property
    let k : rootsOfUnity 2 ℂ := ⟨y.val.2 / θ x,(mem_rootsOfUnity 2 _).mpr (by
      rw [div_pow,hsq,hx,hy,div_eq_one])⟩
    refine ⟨S.inl k * x,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change S.rightHom (S.inl k * x) = _
      rw [map_mul,S.rightHom_inl,one_mul,hx]
    · change θ (S.inl k * x) = _
      rw [map_mul,hi]
      exact div_mul_cancel _ _
  have hp : IsProperMap g := isProperMap_of_comp_of_t2 hg
    (continuous_fst.comp continuous_subtype_val) (compactKernel_proper S hs)
  let e := MulEquiv.ofBijective g hbij
  let h := e.toEquiv.toHomeomorphOfContinuousClosed hg hp.isClosedMap
  exact ⟨{e with continuous_toFun := hg, continuous_invFun := h.symm.continuous},fun _ => rfl⟩

/-- Restricting the half-sum to periods determines the unique compact-kernel
character. Its finite pushout is the square-root cover of the Cartan. -/
theorem realRho : RealRhoStatement.{u,v,w,r,s,t} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ R 𝔥 P Γ M _ _ _ _ c ρ _ _
    A _ _ _ _ D hD hd Y _ _ L E _ _ _ _ _ S hc hs z hz hz'
  obtain ⟨b,hb,hsq⟩ := descend_half_sum L
  let ε : RealKernel ρ →* rootsOfUnity 2 ℂ :=
    (b.toMonoidHom.comp D.inl).codRestrict _ (fun k => (mem_rootsOfUnity 2 _).mpr (by
      change b (D.inl k) ^ 2 = 1
      rw [hsq,D.rightHom_inl,map_one]))
  have hbij := ((realKernel c ρ).2.2.2 2).1
  obtain ⟨χ,hχ⟩ := hbij.2 ε
  have hper (m) : ((realRestriction c ρ 2 χ (.ofAdd (Coinvariants.mk ρ m)) : ℂˣ) : ℂ) =
      ∏ a : P, Complex.exp (L.log a (L.period m) / 2) := by
    rw [hχ,← hb,L.period_proj]
    rfl
  refine ⟨χ,⟨hper,?_⟩,?_⟩
  · have hr := realPushout D hD S hc hd hs (realKernelMap c ρ) z
      (realKernel c ρ).2.1 hz hz'
    have hsign (k) : b (D.inl k) = ((χ.comp (realKernelMap c ρ)) k).val := by
      change (ε k).val = (realRestriction c ρ 2 χ k).val
      rw [hχ]
    obtain ⟨θ,hi,hv,hθ⟩ := square_on_pushout D hD (χ.comp (realKernelMap c ρ))
      (finiteExtension S hc χ) _ (hr.2.2.2.2 2 χ) b hsign _ hsq
    obtain ⟨ht,_,_,_,he,_⟩ := finitePushout _ _ _ S hc hs 2 χ
    obtain ⟨e,heq⟩ := square_coordinates R 𝔥 P (finiteExtension S hc χ) he θ hi hθ
    refine ⟨e, fun x => congrArg Prod.fst (heq x),?_,?_⟩
    · intro k
      rw [heq,hi]
    intro y
    rw [heq]
    exact (congrArg Units.val (hv (L.proj y))).trans (hb y)
  · rintro ψ ⟨hψ,_⟩
    apply hbij.1
    apply MonoidHom.ext
    intro k
    apply Subtype.ext
    apply Units.ext
    obtain ⟨m,hm⟩ := Coinvariants.mk_surjective ρ k.toAdd
    rw [← show Multiplicative.ofAdd (Coinvariants.mk ρ m) = k from congrArg Multiplicative.ofAdd hm]
    exact (hψ m).trans (hper m).symm

end Langlands.Endoscopy.Cover
