import Langlands.Geometry.Building.UnramifiedDepth.Finite.QuotientComposition

/-! # Descent of a Moy–Prasad homomorphism along an injective quotient map -/

noncomputable section

namespace Langlands.Geometry.Building.MoyPrasadHom

universe u v

variable {Γ Γ' : Type u} {V V' : Type v} [Group Γ] [Group Γ'] [AddCommGroup V] [AddCommGroup V']
  {J Js : Subgroup Γ} {J' Js' : Subgroup Γ'} {Lr Ls : AddSubgroup V}
  {Lr' Ls' : AddSubgroup V'} {f : Γ →* Γ'} {d : V →+ V'}

/-- If the values on extended points are exactly the extended Lie classes, the upper
homomorphism descends. Reflection of the deeper point group identifies its kernel. -/
theorem exists_commutes_of_representatives
    (hJ : ∀ g ∈ J, f g ∈ J') (hr : ∀ X ∈ Lr, d X ∈ Lr') (hs : ∀ X ∈ Ls, d X ∈ Ls')
    (hReflect : ∀ X ∈ Lr, d X ∈ Ls' → X ∈ Ls)
    (hReflectPoints : ∀ g ∈ J, f g ∈ Js' ↔ g ∈ Js)
    (φ' : MoyPrasadHom J' Lr' Ls') (hker : φ'.ker = Js'.subgroupOf J')
    (hlift : ∀ g : J, ∃ X : Lr, φ' ⟨f g, hJ g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d X, hr X X.2⟩))
    (hvalues : ∀ X : Lr, ∃ g : J, φ' ⟨f g, hJ g g.2⟩ =
      Multiplicative.ofAdd (QuotientAddGroup.mk ⟨d X, hr X X.2⟩)) :
    ∃ φ : MoyPrasadHom J Lr Ls,
      Function.Surjective φ ∧ φ.ker = Js.subgroupOf J ∧ Commutes f d φ φ' := by
  let q := (mapLieQuotient (Lr := Lr) (Ls := Ls) (Lr' := Lr') (Ls' := Ls')
    (d := d) hr hs).toMultiplicative
  let v := φ'.comp (mapPoints (f := f) hJ)
  have hRange : v.range = q.range := by
    ext z
    constructor
    · rintro ⟨g, rfl⟩
      obtain ⟨X, hX⟩ := hlift g
      exact ⟨Multiplicative.ofAdd (QuotientAddGroup.mk X), hX.symm⟩
    · rintro ⟨Y, rfl⟩
      obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (s := Ls.addSubgroupOf Lr)
        (Multiplicative.toAdd Y)
      have he : Y = Multiplicative.ofAdd (QuotientAddGroup.mk X) := hX.symm
      rw [he]
      exact hvalues X
  have hq : Function.Injective q := mapLieQuotient_injective_of_reflection hr hs hReflect
  let e : Multiplicative (Lr ⧸ Ls.addSubgroupOf Lr) ≃* q.range :=
    MulEquiv.ofBijective q.rangeRestrict
    ⟨fun _ _ h => hq (congrArg Subtype.val h),
      q.rangeRestrict_surjective⟩
  let j := v.codRestrict q.range (fun g => hRange ▸ (show v g ∈ v.range from ⟨g, rfl⟩))
  let φ := e.symm.toMonoidHom.comp j
  have hφ (g : J) : q (φ g) = v g := by
    change (e (e.symm (j g))).val = v g
    rw [MulEquiv.apply_symm_apply]
    rfl
  refine ⟨φ, ?_, ?_, (commutes_iff_comp_eq hJ hr hs).mpr (MonoidHom.ext fun g => (hφ g).symm)⟩
  · intro Y
    obtain ⟨g, hg⟩ : q Y ∈ v.range := hRange.symm ▸ (show q Y ∈ q.range from ⟨Y, rfl⟩)
    exact ⟨g, hq ((hφ g).trans hg)⟩
  · ext g
    rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    rw [← hq.eq_iff, map_one, hφ]
    change mapPoints hJ g ∈ φ'.ker ↔ (g : Γ) ∈ Js
    rw [hker, Subgroup.mem_subgroupOf]
    exact hReflectPoints g g.2

end Langlands.Geometry.Building.MoyPrasadHom
