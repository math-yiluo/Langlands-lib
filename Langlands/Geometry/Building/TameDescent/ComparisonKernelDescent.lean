import Langlands.Geometry.Building.TameDescent.ComparisonDescent

/-! # Descent of quotient equivariance through a kernel reflection -/

universe u v

namespace Langlands.Geometry.Building

variable {Γ Γ₁ : Type u} [Group Γ] [Group Γ₁]
  {V V₁ : Type v} [AddCommGroup V] [AddCommGroup V₁]
  {J J' : Subgroup Γ} {J₁ J₁' : Subgroup Γ₁}
  {P Q P' Q' : AddSubgroup V} {P₁ Q₁ P₁' Q₁' : AddSubgroup V₁}
  {φ : MoyPrasadHom J P Q} {φ' : MoyPrasadHom J' P' Q'}
  {ψ : MoyPrasadHom J₁ P₁ Q₁} {ψ' : MoyPrasadHom J₁' P₁' Q₁'}
  {ι : Γ →* Γ₁} {ιL : V →+ V₁}
  {f : Γ →* Γ} {f₁ : Γ₁ →* Γ₁} {d : V →+ V} {d₁ : V₁ →+ V₁}

/-- In a square of filtered groups, equivariance of the lifted quotient
comparison descends when the numerator groups and Lie lattices map into the
upper ones, the target comparison `φ'` is surjective, and every element of its
domain whose image is killed by the upper comparison `ψ'` is killed by `φ'`. -/
theorem MoyPrasadHom.Commutes.of_lifted_square_of_kernel
    (hf : ∀ g, ι (f g) = f₁ (ι g)) (hd : ∀ X, ιL (d X) = d₁ (ιL X))
    (hJ : J ≤ J₁.comap ι) (hJ' : J' ≤ J₁'.comap ι)
    (hP : P ≤ P₁.comap ιL) (hP' : P' ≤ P₁'.comap ιL)
    (hsurj : Function.Surjective φ')
    (hker : ∀ (h : J') (h₁ : J₁'), (h₁ : Γ₁) = ι h → ψ' h₁ = 1 → φ' h = 1)
    (hφ : MoyPrasadHom.Commutes ι ιL φ ψ)
    (hφ' : MoyPrasadHom.Commutes ι ιL φ' ψ')
    (hψ : MoyPrasadHom.Commutes f₁ d₁ ψ ψ') :
    MoyPrasadHom.Commutes f d φ φ' := by
  intro g g' hg X Y hY hX
  let g₁ : J₁ := ⟨ι g, hJ g.property⟩
  let g₁' : J₁' := ⟨ι g', hJ' g'.property⟩
  let X₁ : P₁ := ⟨ιL X, hP X.property⟩
  let Y₁ : P₁' := ⟨ιL Y, hP' Y.property⟩
  have hg₁ : (g₁' : Γ₁) = f₁ g₁ := (congrArg ι hg).trans (hf g)
  have hY₁ : (Y₁ : V₁) = d₁ X₁ := (congrArg ιL hY).trans (hd X)
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ' g'))
  let Z₁ : P₁' := ⟨ιL Z, hP' Z.property⟩
  have hXY := hψ g₁ g₁' hg₁ X₁ Y₁ hY₁ (hφ g g₁ rfl X X₁ rfl hX)
  have hZ₁ := hφ' g' g₁' rfl Z Z₁ rfl (Multiplicative.toAdd.injective hZ.symm)
  have hquot : (QuotientAddGroup.mk Z₁ : P₁' ⧸ Q₁'.addSubgroupOf P₁') =
      QuotientAddGroup.mk Y₁ :=
    congrArg Multiplicative.toAdd (hZ₁.symm.trans hXY)
  have hsub := (QuotientAddGroup.eq_iff_sub_mem (N := Q₁'.addSubgroupOf P₁')).mp hquot
  obtain ⟨h, hh⟩ := hsurj (Multiplicative.ofAdd (QuotientAddGroup.mk (Z - Y)))
  let h₁ : J₁' := ⟨ι h, hJ' h.property⟩
  have hW := hφ' h h₁ rfl (Z - Y) (Z₁ - Y₁) (by simp [Z₁, Y₁]) hh
  have h₁one : ψ' h₁ = 1 := by
    rw [hW]
    have hzero : (QuotientAddGroup.mk (Z₁ - Y₁) : P₁' ⧸ Q₁'.addSubgroupOf P₁') = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hsub
    rw [hzero]
    rfl
  have hone := hker h h₁ rfl h₁one
  rw [hh] at hone
  have hzero : (QuotientAddGroup.mk (Z - Y) : P' ⧸ Q'.addSubgroupOf P') = 0 :=
    congrArg Multiplicative.toAdd hone
  apply Multiplicative.toAdd.injective
  rw [← hZ]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr ((QuotientAddGroup.eq_zero_iff _).mp hzero)

/-- Descent of quotient-comparison squares through a compatible square of group
homomorphisms, using surjectivity of the target comparison and a reflection of its
kernel from the upper comparison. -/
def LiftedSquareKernelDescentStatement : Prop :=
  ∀ {Γ Γ₁ : Type u} [Group Γ] [Group Γ₁] {V V₁ : Type v} [AddCommGroup V] [AddCommGroup V₁]
    {J J' : Subgroup Γ} {J₁ J₁' : Subgroup Γ₁}
    {P Q P' Q' : AddSubgroup V} {P₁ Q₁ P₁' Q₁' : AddSubgroup V₁}
    (φ : MoyPrasadHom J P Q) (φ' : MoyPrasadHom J' P' Q')
    (ψ : MoyPrasadHom J₁ P₁ Q₁) (ψ' : MoyPrasadHom J₁' P₁' Q₁')
    (ι : Γ →* Γ₁) (ιL : V →+ V₁) (f : Γ →* Γ) (f₁ : Γ₁ →* Γ₁) (d : V →+ V) (d₁ : V₁ →+ V₁),
    (∀ g, ι (f g) = f₁ (ι g)) → (∀ X, ιL (d X) = d₁ (ιL X)) →
    J ≤ J₁.comap ι → J' ≤ J₁'.comap ι → P ≤ P₁.comap ιL → P' ≤ P₁'.comap ιL →
    Function.Surjective φ' →
    (∀ (h : J') (h₁ : J₁'), (h₁ : Γ₁) = ι h → ψ' h₁ = 1 → φ' h = 1) →
    MoyPrasadHom.Commutes ι ιL φ ψ → MoyPrasadHom.Commutes ι ιL φ' ψ' →
    MoyPrasadHom.Commutes f₁ d₁ ψ ψ' → MoyPrasadHom.Commutes f d φ φ'

theorem liftedSquareKernelDescent : LiftedSquareKernelDescentStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ hf hd hJ hJ' hP hP' hsurj hker hφ hφ' hψ =>
    MoyPrasadHom.Commutes.of_lifted_square_of_kernel hf hd hJ hJ' hP hP' hsurj hker hφ hφ' hψ

end Langlands.Geometry.Building
