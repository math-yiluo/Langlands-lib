import Langlands.Endoscopy.Weighted.DiagramReferencePeriods
import Langlands.Endoscopy.Weighted.LeviWallReduction

/-! # Matching logarithm coordinates for the reference pairs on a Levi -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup
open Principal
open scoped Classical
set_option maxHeartbeats 1800000

variable {Γ Δ N : Type} [Group Γ] [Group Δ] [CommGroup N]
  [MulDistribMulAction Γ N] [MulDistribMulAction Δ N]
  {U V A B R S : Type*}
  [CommGroup U] [CommGroup V] [CommGroup A] [CommGroup B] [CommGroup R] [CommGroup S]
  {X : TorusComplex Γ U V} {L : TorusComplex Γ A B} {Y : TorusComplex Γ R S} {p : L.Map Y}
  {E : TorusLogCup X p N}
  {I M T I' M' T' : Type} [AddCommGroup M] [AddCommGroup T] [AddCommGroup M'] [AddCommGroup T']
  {Q : RootDatum I M T} {Q' : RootDatum I' M' T'}
  {F K H : Type} [CommGroup F] [CommGroup K] [CommGroup H] {w : F →* K} {χ : w.ker →* H →* N}
  {F' : Type} [CommGroup F'] {w' : F' →* K} {χ' : w'.ker →* H →* N}

namespace AbsoluteTorus
variable (D : AbsoluteTorus Q X F) (e : F' ≃* F)

/-- Change the scalar parameter of the absolute torus, leaving the points fixed. -/
def parameter : AbsoluteTorus Q X F' where
  co := D.co.comp e.toMonoidHom
  ad := D.ad.trans e.symm.monoidHomCongrRight
  τ := D.τ
  diff i k t := by
    refine (congrArg e.symm (D.diff i k (e t))).trans ?_
    rw [map_div,map_zpow,map_zpow,MulEquiv.symm_apply_apply]

theorem parameter_root (i : I) (v : V) : (D.parameter e).root i v = e.symm (D.root i v) := rfl

theorem parameter_coroot (i : I) (t : F') : (D.parameter e).coroot i t = D.coroot i (e t) := rfl

variable {D}
def Cover.parameter (q : D.Cover) : (D.parameter e).Cover where
  π := q.π
  cartan i k t := by
    rw [parameter_root,parameter_coroot,q.cartan,map_zpow,MulEquiv.symm_apply_apply]
  generate u := by
    obtain ⟨s,t,h⟩ := q.generate u
    exact ⟨s,e.symm ∘ t,by simpa only [parameter_coroot,Function.comp_apply,MulEquiv.apply_symm_apply] using h⟩

def Weights.parameter {b : Q.flip.Base} (d : D.Weights b) : (D.parameter e).Weights b where
  weight i := e.symm.toMonoidHom.comp (d.weight i)
  pair i j t := by
    rw [MonoidHom.comp_apply,parameter_coroot,d.pair]
    split <;> simp
end AbsoluteTorus

namespace PeriodChart
variable (P : PeriodChart Q E χ) (e : F' ≃* F) (hw : ∀ t, w (e t) = w' t)

include hw in
theorem parameter_exp : (P.logs.parameter e).ScalarMap P.dual p w' where
  coroot i t := by rw [AbsoluteTorus.parameter_coroot,P.ex.coroot,hw]
  root i v := by rw [AbsoluteTorus.parameter_root,← hw,MulEquiv.apply_symm_apply,P.ex.root]

/-- The scalar exponential and the character on its kernel must correspond. -/
def parameter (hc : ∀ (t : w'.ker) (u : w.ker), e t.val = u.val → χ' t = χ u) :
    PeriodChart Q E χ' where
  geo := P.geo
  logs := P.logs.parameter e
  dual := P.dual
  g := P.g
  l := P.l.parameter e
  ex := P.parameter_exp e hw
  ev := by
    constructor
    · intro i v t
      rw [P.ev.left,hc _ (P.ex.rootPeriod i v) (e.apply_symm_apply _)]
    · intro i t v
      let u : w.ker := ⟨e t.val,by rw [MonoidHom.mem_ker,hw]; exact t.property⟩
      rw [hc t u rfl]
      exact P.ev.right i u v
end PeriodChart
end Langlands.Endoscopy.Weighted.WeylCup

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory groupCohomology
open WeylCup RootSigns DiagramTransferRoots DiagramTransferRoots.Placement

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] [Fintype R.D.I] [Fintype R.G.I]
  (E : MatchedPinning R) {M₂ : Type} [CommGroup M₂] [MulDistribMulAction E.W M₂]
  (ι₂ : H2 (Rep.ofMulDistribMulAction E.W M₂) →+ Additive ℂˣ)


local notation "Ω" => SeparableClosure F
namespace WallPinning
variable {E ι₂} (D : E.WallPinning ι₂)

attribute [local instance] WallPinning.grp WallPinning.gM WallPinning.gN WallPinning.gM'
  WallPinning.gN' WallPinning.gA WallPinning.gB WallPinning.gF WallPinning.coeff

/-- The absolute coordinates for exactly the reference cup in `pair`. -/
def periods : PeriodChart R.D.datum D.pair.E D.tori.χ₀ := by
  let C : PeriodChart R.D.datum D.E₂ D.tori.χ₀ := {
    geo := D.tori.geo, logs := D.tori.logs, dual := D.tori.duals
    g := D.tori.g, l := D.tori.l, ex := D.tori.ex, ev := D.tori.ev }
  exact C.restrictTo D.L.j D.base

def dualCover : D.periods.dual.Cover := D.tori.u.restrictTo D.L.j

variable {R₀ : MatchedRoots F} [Normal F R₀.K] [Algebra R₀.K (SeparableClosure F)]
  [IsScalarTower F R₀.K (SeparableClosure F)] [Fintype R₀.D.I] [Fintype R₀.G.I]
  {E₀ : MatchedPinning R₀} [MulDistribMulAction E₀.W M₂]
  {ι₀ : H2 (Rep.ofMulDistribMulAction E₀.W M₂) →+ Additive ℂˣ}
  (D₀ : E₀.WallPinning ι₀)
  (e : D.F₂ ≃* D₀.F₂) (hw : ∀ t, D₀.w₂ (e t) = D.w₂ t)
  (hc : ∀ (t : D.w₂.ker) (u : D₀.w₂.ker), e t.val = u.val → D.tori.χ₀ t = D₀.tori.χ₀ u)

/-- Work with the logarithm parameter of the first pinning on both sides. -/
def commonPeriods : PeriodChart R₀.D.datum D₀.pair.E D.tori.χ₀ := D₀.periods.parameter e hw hc

variable (C : WordPair.RootComparison D.periods (D.commonPeriods D₀ e hw hc))
include C in
theorem normalized_of_roots (d : E₀.UnramifiedData) : E.relative = 1 :=
  D.normalized D₀ C.comparison d

end WallPinning
end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
