import Langlands.Endoscopy.Weighted.PlacedFixedCenter
import Langlands.Endoscopy.Weighted.StandardCorootPair

/-! # The two coroot systems on the dual tori of descent -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard FixedCenterCharacters

variable {D Dbar E L H A B : BasedDatum.{0,0,0}}
    {Γ : Type*} [Group Γ] [Finite Γ] {ψ : Isogeny A B} {ρ : CommonAction ψ Γ}

/-- Integral coordinates for the two coroot systems and their comparison
on the rational cocharacters of the simply connected covers. -/
structure DescentCorootData (iE : DualTorusPlacement D E) (iL : DualTorusPlacement D L)
    (iH : DualPlacement Dbar H)
    (sE : Γ →* basedAutomorphisms E.datum E.base)
    (sL : Γ →* basedAutomorphisms L.datum L.base)
    (sH : Γ →* basedAutomorphisms H.datum H.base)
    (f : Dbar.Y →+ D.Y) (M : LeviPair ρ) where
  u : L.Y ≃+ E.Y
  v : H.Y ≃+ Dbar.Y
  e₁ : A.Y →+ E.Y
  e₂ : B.Y →+ Dbar.Y
  common : ∀ y, u (iL.characters y) = iE.characters y
  barred : ∀ y, v (iH.characters y) = y
  inj₁ : Function.Injective e₁
  inj₂ : Function.Injective e₂
  actionL : ∀ γ y, u ((sL γ).val.coweightEquiv.symm y) =
    (sE γ).val.coweightEquiv.symm (u y)
  actionH : ∀ γ y, iE.characters (f (v ((sH γ).val.coweightEquiv.symm y))) =
    (sE γ).val.coweightEquiv.symm (iE.characters (f (v y)))
  action₁ : ∀ γ y, e₁ ((ρ.first γ).coweightEquiv.symm y) =
    (sE γ).val.coweightEquiv.symm (e₁ y)
  levi : e₁ '' (A.datum.coroot '' M.first) = Set.range E.datum.coroot
  coroots₁ : u '' Set.range L.datum.coroot = e₁ '' Set.range A.datum.coroot
  coroots₂ : v '' Set.range H.datum.coroot = e₂ '' Set.range B.datum.coroot
  pullback : ∀ y, e₁.toIntLinearMap.baseChange ℚ (ψ.push.symm (ratMap B.Y y)) =
    ratMap E.Y (iE.characters (f (e₂ y)))
  standard : StandardCorootPair M

variable {iE : DualTorusPlacement D E} {iL : DualTorusPlacement D L} {iH : DualPlacement Dbar H}
    {sE : Γ →* basedAutomorphisms E.datum E.base}
    {sL : Γ →* basedAutomorphisms L.datum L.base}
    {sH : Γ →* basedAutomorphisms H.datum H.base}
    {f : Dbar.Y →+ D.Y} {M : LeviPair ρ} (C : DescentCorootData iE iL iH sE sL sH f M)

namespace DescentCorootData

/-- Restrict the coroot lattice of the first group. -/
def S₁ := image E ((basedAutomorphisms E.datum E.base).subtype.comp sE) A C.e₁

/-- Pull the second coroot lattice back along the barred projection and restrict it. -/
def S₂ := image E ((basedAutomorphisms E.datum E.base).subtype.comp sE) B
  (iE.characters.comp (f.comp C.e₂))

end DescentCorootData

/-- The two intersections in (20) as annihilators on the connected fixed centre. -/
def DescentCorootAnnihilatorsStatement
    (c : DescentCorootData iE iL iH sE sL sH f M) : Prop :=
  let T₀ := dualNeutral D (iE.fixedCenter sE)
  let ev := iE.fixedEvaluation sE
  Function.Injective ev ∧ ev.range = T₀ ∧
    (latticeAnnihilator c.S₁).map ev = iL.fixedCenter sL ⊓ T₀ ∧
    (latticeAnnihilator c.S₂).map ev = (iH.fixedCenter sH).comap (dualProjection f) ⊓ T₀

end Langlands.Endoscopy.Weighted
