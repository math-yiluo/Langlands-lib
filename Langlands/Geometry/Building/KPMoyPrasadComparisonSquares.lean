import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom

/-! # Representative squares for the depth group and Lie quotient -/

noncomputable section

universe u v

namespace Langlands.Geometry.Building.MoyPrasadHom

variable {Γ Γ' : Type u} [Group Γ] [Group Γ']
  {V V' : Type v} [AddCommGroup V] [AddCommGroup V']
  {J : Subgroup Γ} {J' : Subgroup Γ'}
  {Lr Ls : AddSubgroup V} {Lr' Ls' : AddSubgroup V'}
  {f : Γ →* Γ'} {d : V →+ V'}

/-- Restriction of the point map to the depth subgroups. -/
def mapPoints (hJ : ∀ g ∈ J, f g ∈ J') : J →* J' :=
  (f.comp J.subtype).codRestrict J' (fun g => hJ g g.2)

/-- The map of Lie quotients obtained by preserving the lattices at both depths. -/
def mapLieQuotient (hr : ∀ X ∈ Lr, d X ∈ Lr') (hs : ∀ X ∈ Ls, d X ∈ Ls') :
    (Lr ⧸ Ls.addSubgroupOf Lr) →+ (Lr' ⧸ Ls'.addSubgroupOf Lr') :=
  QuotientAddGroup.map _ _ ((d.comp Lr.subtype).codRestrict Lr' (fun X => hr X X.2))
    (fun X hX => hs X hX)

theorem mapLieQuotient_mk (hr : ∀ X ∈ Lr, d X ∈ Lr') (hs : ∀ X ∈ Ls, d X ∈ Ls')
    (X : Lr) :
    mapLieQuotient hr hs (QuotientAddGroup.mk X) = QuotientAddGroup.mk ⟨d X, hr X X.2⟩ :=
  rfl

/-- With the depth memberships given, the representative square is equality of two
homomorphisms from the depth group to the target quotient. -/
theorem commutes_iff_comp_eq (hJ : ∀ g ∈ J, f g ∈ J')
    (hr : ∀ X ∈ Lr, d X ∈ Lr') (hs : ∀ X ∈ Ls, d X ∈ Ls')
    {φ : MoyPrasadHom J Lr Ls} {φ' : MoyPrasadHom J' Lr' Ls'} :
    Commutes f d φ φ' ↔
      φ'.comp (mapPoints hJ) = (mapLieQuotient hr hs).toMultiplicative.comp φ := by
  constructor
  · intro h
    apply MonoidHom.ext
    intro g
    obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (φ g))
    have hX' : φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) := hX.symm
    change φ' (mapPoints hJ g) = (mapLieQuotient hr hs).toMultiplicative (φ g)
    rw [hX', h g (mapPoints hJ g) rfl X ⟨d X, hr X X.2⟩ rfl hX']
    rfl
  · intro h g g' hg X Y hY hX
    have hg' : g' = mapPoints hJ g := Subtype.ext hg
    have hY' : Y = ⟨d X, hr X X.2⟩ := Subtype.ext hY
    rw [hg', hY']
    change (φ'.comp (mapPoints hJ)) g = _
    rw [h, MonoidHom.comp_apply, hX]
    rfl

end Langlands.Geometry.Building.MoyPrasadHom
