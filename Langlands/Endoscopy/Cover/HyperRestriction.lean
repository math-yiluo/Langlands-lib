import Langlands.Endoscopy.Cover.HyperEvaluation
import Langlands.Endoscopy.Cover.CharacterPower

/-! # Character-preserving lifts from a second maximal torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.Endoscopy.Cover

universe u v r s w

/-- Restriction of a genuine character along a Cartesian map of torus covers. -/
def RestrictsWithParameter {Γ B : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup B]
    {β : Representation ℤ Γ B} {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {S G : Type r} [CommGroup S] [Group G] [TopologicalSpace S]
    {Y : Type w} [Group Y] [TopologicalSpace Y] {n : ℕ}
    (C : GroupExtension (rootsOfUnity n ℂ) Y G) (d : S →* G) (I : TorusInput β q S)
    (y : PontryaginDual (TwoCocycle β) →ₜ* rootsOfUnity n ℂ)
    (j : FinitePushout I.row I.central y →ₜ* Y) (ψ : GenuineCharacter C.inl)
    {s : TwoCocycle β} (a : ParameterCochain s q) : Prop :=
  let X := finiteExtension I.row I.central y
  CartesianCover C X d j.toMonoidHom ∧
  ∃ χ : GenuineCharacter X.inl, χ.val = ψ.val.comp j ∧
    HasFiniteParameter X (toFinitePushout I.row I.central y) a χ

/-- Matching powers in the two tori give a unique lift. The same lift works
when both parameters are changed by one ordinary central cocycle. -/
def HyperRestrictionStatement : Prop :=
  ∀ {Γ M N A B Z : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup A] [AddCommGroup B] [AddCommGroup Z]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    {α : Representation ℤ Γ A} {β : Representation ℤ Γ B} {π : Representation ℤ Γ Z}
    {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
    {T U R S G : Type r} {H : Type s} [CommGroup T] [CommGroup U] [CommGroup R] [CommGroup S]
    [Group G] [Group H] [TopologicalSpace T] [TopologicalSpace U] [TopologicalSpace R]
    [TopologicalSpace S] [TopologicalSpace H] [TopologicalSpace G] [T2Space S] [T2Space G]
    (P : TorusPresentation U H G T) (d : S →ₜ* G) (f : τ.IntertwiningMap ρ)
    (c : ρ.IntertwiningMap π) (h : β.IntertwiningMap π) (L : TorusInput ρ q T) (J : TorusInput τ q U)
    (V : TorusInput α q R) (I : TorusInput β q S),
    PreimageTorus P d.toMonoidHom f c h L J V I → TorusCoverAt β q I.llc I.ordinary I.lifting →
    ∀ {Y : Type w} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y] [T2Space Y]
      {n : ℕ} [NeZero n] (C : GroupExtension (rootsOfUnity n ℂ) Y G),
      TopologicalGroup.IsSES C.inl C.rightHom →
      ∀ (i : P.torus.ker →* Y) (j : L.Total →* Y),
        (∀ g, C.rightHom (i g) = P.row.rightHom g.val) →
        (∀ x, C.rightHom (j x) = P.row.rightHom (P.sectionHom (L.row.rightHom x))) →
        ∀ (p : HyperCocycle f), p ^ n = 1 →
        ∀ (v : HyperParameter p q) (ψ : GenuineCharacter C.inl), HasHyperParameter C i L j v ψ →
        ∀ (z : ordinaryCocycles π q), (∀ w, analyticPull c (z.val w) = v.val.val w ^ n) →
        ∀ (y : PontryaginDual (TwoCocycle β) →ₜ* rootsOfUnity n ℂ) (s : TwoCocycle β),
          Represents β y s → ∀ (a : ParameterCochain s q),
          (∀ w, analyticPull h (z.val w) = a.val w ^ n) →
          (∃! k, RestrictsWithParameter C d.toMonoidHom I y k ψ a) ∧
          ∀ k, RestrictsWithParameter C d.toMonoidHom I y k ψ a →
            ∀ (b : ordinaryCocycles π q) (v' : HyperParameter p q) (ψ' : GenuineCharacter C.inl),
              HasHyperParameter C i L j v' ψ' →
              (∀ w, v'.val.val w = v.val.val w * analyticPull c (b.val w)) →
              (∀ x, ψ'.val (k x) = ψ.val (k x) * I.llc (ordinaryPull h q b)
                ((finiteExtension I.row I.central y).rightHom x)) ∧
              ∀ (a' : ParameterCochain s q), (∀ w, a'.val w = a.val w * analyticPull h (b.val w)) →
                RestrictsWithParameter C d.toMonoidHom I y k ψ' a'

end Langlands.Endoscopy.Cover
