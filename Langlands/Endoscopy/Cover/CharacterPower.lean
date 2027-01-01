import Langlands.Endoscopy.Cover.RelativeCharacter
import Langlands.Endoscopy.Cover.CoverSquare

/-! # Character powers and torus restrictions of finite covers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Cover

universe u v w r s

/-- Given the ordinary cocycle of `n`th powers, compute the character power.
Matching this power on the fibres of a second cover is equivalent to the
existence of a unique continuous Cartesian lift preserving the character. -/
def CharacterPowerStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {W : Type v} [Group W] [TopologicalSpace W] (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
    {S : Type w} [CommGroup S] [TopologicalSpace S] [T2Space S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q), TorusCoverAt ρ q L hL hd →
    ∀ (n : ℕ) [NeZero n] (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
      (t : TwoCocycle ρ), Represents ρ x t →
      let U := universalTorusExtension ρ q L hL hd
      let c := universalTorusCentral ρ q L hL hd
      let R := torusExtension ρ q L hL hd x
      let i := toFinitePushout U c x
      ∀ (a : ParameterCochain t q),
        (∃! χ, HasFiniteParameter R i a χ) ∧
        ∀ (z : ordinaryCocycles ρ q), (∀ w, z.val w = a.val w ^ n) →
          ∀ χ, HasFiniteParameter R i a χ →
          (∀ b, χ.val b ^ n = L z (R.rightHom b)) ∧
          ∀ {G : Type r} {Y : Type s} [Group G] [Group Y] [TopologicalSpace G]
            [TopologicalSpace Y] [T2Space G] [T2Space Y] [IsTopologicalGroup Y]
            (C : GroupExtension (rootsOfUnity n ℂ) Y G), TopologicalGroup.IsSES C.inl C.rightHom →
            ∀ (ψ : GenuineCharacter C.inl) (d : S →ₜ* G),
              (∀ b y, C.rightHom y = d b → ψ.val y ^ n = L z b) ↔
              ∃! j : FinitePushout U c x →ₜ* Y,
                CartesianCover C R d.toMonoidHom j.toMonoidHom ∧ χ.val = ψ.val.comp j

end Langlands.Endoscopy.Cover
