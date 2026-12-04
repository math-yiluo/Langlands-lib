import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom

/-! # Descent of quotient equivariance through scalar extension -/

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
comparison descends when the numerator groups and Lie lattices map into
the upper ones and the target denominator Lie lattice is reflected. -/
theorem MoyPrasadHom.Commutes.of_lifted_square
    (hf : ∀ g, ι (f g) = f₁ (ι g)) (hd : ∀ X, ιL (d X) = d₁ (ιL X))
    (hJ : J ≤ J₁.comap ι) (hJ' : J' ≤ J₁'.comap ι)
    (hP : P ≤ P₁.comap ιL) (hP' : P' ≤ P₁'.comap ιL)
    (hQ' : Q₁'.comap ιL ≤ Q')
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
  change ιL (Z : V) - ιL (Y : V) ∈ Q₁' at hsub
  rw [← map_sub] at hsub
  apply Multiplicative.toAdd.injective
  rw [← hZ]
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hQ' hsub)

/-- Exact subgroup transport descends from the upper field when both depth
subgroups are the respective preimages. -/
@[to_additive AddSubgroup.map_eq_of_lifted_square
  /-- Exact additive subgroup transport descends through a compatible square when
  both subgroups are preimages. -/]
theorem _root_.Subgroup.map_eq_of_lifted_square
    (hf : ∀ g, ι (f g) = f₁ (ι g)) (hsurj : Function.Surjective f)
    (hinj : Function.Injective f₁)
    (hJ : J₁.comap ι = J) (hJ' : J₁'.comap ι = J')
    (hJK : J₁.map f₁ = J₁') : J.map f = J' := by
  ext g'
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← hJ'] at ⊢
    rw [← hJ] at hg
    change ι (f g) ∈ J₁'
    rw [hf, ← hJK]
    exact ⟨ι g, hg, rfl⟩
  · intro hg'
    obtain ⟨g, rfl⟩ := hsurj g'
    rw [← hJ', Subgroup.mem_comap, hf, ← hJK] at hg'
    obtain ⟨x, hx, heq⟩ := hg'
    have he := hinj heq
    refine ⟨g, ?_, rfl⟩
    rw [← hJ]
    change ι g ∈ J₁
    rwa [← he]

/-- Descent of quotient-comparison squares and of exact subgroup transport through a
compatible square of group homomorphisms. -/
def LiftedSquareDescentStatement : Prop :=
  (∀ {Γ Γ₁ : Type u} [Group Γ] [Group Γ₁] {V V₁ : Type v} [AddCommGroup V] [AddCommGroup V₁]
    {J J' : Subgroup Γ} {J₁ J₁' : Subgroup Γ₁}
    {P Q P' Q' : AddSubgroup V} {P₁ Q₁ P₁' Q₁' : AddSubgroup V₁}
    (φ : MoyPrasadHom J P Q) (φ' : MoyPrasadHom J' P' Q')
    (ψ : MoyPrasadHom J₁ P₁ Q₁) (ψ' : MoyPrasadHom J₁' P₁' Q₁')
    (ι : Γ →* Γ₁) (ιL : V →+ V₁) (f : Γ →* Γ) (f₁ : Γ₁ →* Γ₁) (d : V →+ V) (d₁ : V₁ →+ V₁),
    (∀ g, ι (f g) = f₁ (ι g)) → (∀ X, ιL (d X) = d₁ (ιL X)) →
    J ≤ J₁.comap ι → J' ≤ J₁'.comap ι → P ≤ P₁.comap ιL → P' ≤ P₁'.comap ιL →
    Q₁'.comap ιL ≤ Q' →
    MoyPrasadHom.Commutes ι ιL φ ψ → MoyPrasadHom.Commutes ι ιL φ' ψ' →
    MoyPrasadHom.Commutes f₁ d₁ ψ ψ' → MoyPrasadHom.Commutes f d φ φ') ∧
  (∀ {Γ Γ₁ : Type u} [Group Γ] [Group Γ₁] (J J' : Subgroup Γ) (J₁ J₁' : Subgroup Γ₁)
    (ι : Γ →* Γ₁) (f : Γ →* Γ) (f₁ : Γ₁ →* Γ₁),
    (∀ g, ι (f g) = f₁ (ι g)) → Function.Surjective f → Function.Injective f₁ →
    J₁.comap ι = J → J₁'.comap ι = J' → J₁.map f₁ = J₁' → J.map f = J')

theorem liftedSquareDescent : LiftedSquareDescentStatement.{u, v} :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ hf hd hJ hJ' hP hP' hQ' hφ hφ' hψ =>
    MoyPrasadHom.Commutes.of_lifted_square hf hd hJ hJ' hP hP' hQ' hφ hφ' hψ,
   fun _ _ _ _ _ _ _ hf hsurj hinj hJ hJ' hJK =>
    Subgroup.map_eq_of_lifted_square hf hsurj hinj hJ hJ' hJK⟩

end Langlands.Geometry.Building
