import Langlands.Geometry.Building.UnramifiedDepth.Finite.QuotientTransport
import Langlands.Geometry.Building.UnramifiedDepth.Finite.TowerTriangle

/-! # Descent of a square of Moy–Prasad homomorphisms from upper comparisons -/

noncomputable section

open scoped NNReal

namespace Langlands.Geometry.Building.MoyPrasadHom

universe u v

variable {G H G' H' : Type u} [Group G] [Group H] [Group G'] [Group H']
  {V W V' W' : Type v} [AddCommGroup V] [AddCommGroup W] [AddCommGroup V'] [AddCommGroup W']
  {J : Subgroup G} {K : Subgroup H} {J' : Subgroup G'} {K' : Subgroup H'}
  {R S : AddSubgroup V} {T U : AddSubgroup W}
  {R' S' : AddSubgroup V'} {T' U' : AddSubgroup W'}
  {φ : MoyPrasadHom J R S} {ψ : MoyPrasadHom K T U}
  {φ' : MoyPrasadHom J' R' S'} {ψ' : MoyPrasadHom K' T' U'}
  {f : G →* H} {f' : G' →* H'} {a : G →* G'} {b : H →* H'}
  {d : V →+ W} {d' : V' →+ W'} {c : V →+ V'} {e : W →+ W'}

/-- Agreement of the two restrictions with a common upper square gives the
lower square when the deeper target lattice is reflected. -/
theorem commutes_of_lifted_square
    (hJ : ∀ g ∈ J, a g ∈ J') (hR : ∀ X ∈ R, c X ∈ R')
    (hK : ∀ g ∈ K, b g ∈ K') (hT : ∀ Y ∈ T, e Y ∈ T')
    (hU : ∀ Y ∈ T, e Y ∈ U' → Y ∈ U)
    (hp : ∀ g, b (f g) = f' (a g)) (hl : ∀ X, e (d X) = d' (c X))
    (hφ : Commutes a c φ φ') (hψ : Commutes b e ψ ψ')
    (hUp : Commutes f' d' φ' ψ') :
    Commutes f d φ ψ := by
  intro g g' hg X Y hY hX
  obtain ⟨Z, hZ⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd (ψ g'))
  have hZ' : ψ g' = Multiplicative.ofAdd (QuotientAddGroup.mk Z) := hZ.symm
  let gUp : J' := ⟨a g, hJ g g.2⟩
  let gUp' : K' := ⟨b g', hK g' g'.2⟩
  let XUp : R' := ⟨c X, hR X X.2⟩
  let YUp : T' := ⟨e Y, hT Y Y.2⟩
  let ZUp : T' := ⟨e Z, hT Z Z.2⟩
  have hgUp : (gUp' : H') = f' gUp := (congrArg b hg).trans (hp g)
  have hYUp : (YUp : W') = d' XUp := (congrArg e hY).trans (hl X)
  have hXUp := hφ g gUp rfl X XUp rfl hX
  have hval := hUp gUp gUp' hgUp XUp YUp hYUp hXUp
  have hval' := hψ g' gUp' rfl Z ZUp rfl hZ'
  have hclasses : QuotientAddGroup.mk ZUp = (QuotientAddGroup.mk YUp : T' ⧸ U'.addSubgroupOf T') :=
    congrArg Multiplicative.toAdd (hval'.symm.trans hval)
  have hsub : e ((Z : W) - Y) ∈ U' := by
    rw [map_sub]
    have h := QuotientAddGroup.eq_iff_sub_mem.mp hclasses
    rwa [AddSubgroup.mem_addSubgroupOf, AddSubgroup.coe_sub] at h
  rw [hZ']
  apply congrArg Multiplicative.ofAdd
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (hU _ (T.sub_mem Z.2 Y.2) hsub)

/-- Take the same comparison at the top of both scalar extension maps. -/
theorem commutes_of_common_upper
    {b : H →* G'} {e : W →+ V'}
    (hJ : ∀ g ∈ J, a g ∈ J') (hR : ∀ X ∈ R, c X ∈ R')
    (hK : ∀ g ∈ K, b g ∈ J') (hT : ∀ Y ∈ T, e Y ∈ R')
    (hU : ∀ Y ∈ T, e Y ∈ S' → Y ∈ U)
    (hp : ∀ g, b (f g) = a g) (hl : ∀ X, e (d X) = c X)
    (hφ : Commutes a c φ φ') (hψ : Commutes b e ψ φ') :
    Commutes f d φ ψ := by
  refine commutes_of_lifted_square (f' := MonoidHom.id G') (d' := AddMonoidHom.id V')
    hJ hR hK hT hU hp hl hφ hψ ?_
  intro g g' hg X Y hY hX
  rw [show g' = g from Subtype.ext hg, show Y = X from Subtype.ext hY]
  exact hX

/-- A point map and a Lie map preserve and reflect the two filtrations at every depth. -/
def IdentifiesDepthMembership (f : G →* H) (d : V →+ W)
    (J : ℝ≥0 → Subgroup G) (K : ℝ≥0 → Subgroup H)
    (R : ℝ≥0 → AddSubgroup V) (T : ℝ≥0 → AddSubgroup W) : Prop :=
  (∀ t g, f g ∈ K t ↔ g ∈ J t) ∧ (∀ t X, d X ∈ T t ↔ X ∈ R t)

/-- An injective point map which sends one depth subgroup onto the other
preserves and reflects membership in those subgroups. -/
theorem IdentifiesDepthMembership.of_map_eq
    {J : ℝ≥0 → Subgroup G} {K : ℝ≥0 → Subgroup H}
    {R : ℝ≥0 → AddSubgroup V} {T : ℝ≥0 → AddSubgroup W}
    (hf : Function.Injective f) (h : ∀ v, (J v).map f = K v ∧ ∀ X, d X ∈ T v ↔ X ∈ R v) :
    IdentifiesDepthMembership f d J K R T := by
  refine ⟨?_, fun v => (h v).2⟩
  intro v g
  rw [← (h v).1]
  constructor
  · rintro ⟨g', hg', hfg⟩
    exact hf hfg ▸ hg'
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- Composing comparison maps preserves and reflects depth membership. -/
theorem IdentifiesDepthMembership.comp
    {J : ℝ≥0 → Subgroup G} {K : ℝ≥0 → Subgroup H} {J' : ℝ≥0 → Subgroup G'}
    {R : ℝ≥0 → AddSubgroup V} {T : ℝ≥0 → AddSubgroup W} {R' : ℝ≥0 → AddSubgroup V'}
    {b : H →* G'} {e : W →+ V'}
    (h₁ : IdentifiesDepthMembership f d J K R T)
    (h₂ : IdentifiesDepthMembership b e K J' T R') :
    IdentifiesDepthMembership (b.comp f) (e.comp d) J J' R R' :=
  ⟨fun v g => (h₂.1 v (f g)).trans (h₁.1 v g),
    fun v X => (h₂.2 v (d X)).trans (h₁.2 v X)⟩

/-- Common upper maps reflecting both filtrations give the depth memberships
and square over the lower fields, with the finite-field maps in translated
coordinates. -/
theorem comparison_of_common_upper
    {J : ℝ≥0 → Subgroup G} {K : ℝ≥0 → Subgroup H} {J' : ℝ≥0 → Subgroup G'}
    {R : ℝ≥0 → AddSubgroup V} {T : ℝ≥0 → AddSubgroup W} {R' : ℝ≥0 → AddSubgroup V'}
    {b : H' →* G'} {e : W' →+ V'} {g : H →* H'} {k : W →+ W'}
    {r s : ℝ≥0} {R₀ : Type v} [Semiring R₀] [Module R₀ W]
    {φ : MoyPrasadHom (J r) (R r) (R s)} {ψ : MoyPrasadHom (K r) (T r) (T s)}
    {φ' : MoyPrasadHom (J' r) (R' r) (R' s)}
    (t : H ≃* H) (z : W →ₗ[R₀] W)
    {fLower : G →* H} {dLower : V →+ W}
    (ht : t.toMonoidHom.comp f = fLower) (hz : z.toAddMonoidHom.comp d = dLower)
    (hF : IdentifiesDepthMembership a c J J' R R')
    (hL : IdentifiesDepthMembership (b.comp g) (e.comp k) K J' T R')
    (hp : TowerTriangle f t g b a) (hl : TowerTriangle d z k e c)
    (hφ : Commutes a c φ φ') (hψ : Commutes (b.comp g) (e.comp k) ψ φ') :
    IdentifiesDepthMembership fLower dLower J K R T ∧ Commutes fLower dLower φ ψ := by
  subst fLower dLower
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro v x
    exact (hL.1 v (t (f x))).symm.trans ((hp x).symm ▸ hF.1 v x)
  · intro v X
    exact (hL.2 v (z (d X))).symm.trans ((hl X).symm ▸ hF.2 v X)
  · exact commutes_of_common_upper
      (fun g => (hF.1 r g).2) (fun X => (hF.2 r X).2)
      (fun g => (hL.1 r g).2) (fun X => (hL.2 r X).2) (fun X _ => (hL.2 s X).1)
      hp hl hφ hψ

end Langlands.Geometry.Building.MoyPrasadHom
