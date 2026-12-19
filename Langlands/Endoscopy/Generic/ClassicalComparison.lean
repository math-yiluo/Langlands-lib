import Langlands.Endoscopy.Generic.ClassicalPacket
import Langlands.Endoscopy.Generic.OuterExpansion

/-! # Connected comparison by averaging the tests of the factors -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis MeasureTheory Packet ECR
universe u v w i g r o j b h z e a m p k l

namespace ClassicalPacket

/-- Act separately on the two components of a product. -/
def productAut {G H : Type h} [Group G] [Group H] [TopologicalSpace G]
    [TopologicalSpace H] (c : G ≃ₜ* G) (d : H ≃ₜ* H) : (G × H) ≃ₜ* (G × H) where
  toMulEquiv := MulEquiv.prodCongr c.toMulEquiv d.toMulEquiv
  continuous_toFun := (c.continuous.comp continuous_fst).prodMk
    (d.continuous.comp continuous_snd)
  continuous_invFun := (c.symm.continuous.comp continuous_fst).prodMk
    (d.symm.continuous.comp continuous_snd)

variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C} {s : A P.I}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P)
    (w' : WhittakerDatum F X.G)

/-- Coordinates on the identity component. The fiber trace is required
only on averaged tests. The automorphism may be the identity. -/
structure Coordinates where
  β : X.G ≃ {y : S.Point P.group // S.inIdentity P.group y}
  lift : SchwartzBruhat X.G → S.ConnectedTest P.group
  eval : ∀ f y, (lift f).val.val (β y).val = f y
  c : X.G ≃ₜ* X.G
  involutive : Function.Involutive c
  reads : ∀ f, (X.labels w').Reads (lift (outerAverage c f)) (X.θ (outerAverage c f))

variable {X w'} (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)
    (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀)
    (W : Coordinates D.neg D.neg.w₀)

/-- Extend the product test by zero off the two identity components. -/
def productTest (f : SchwartzBruhat (D.pos.G × D.neg.G)) :
    S.Point D.split.pos.param.group × S.Point D.split.neg.param.group → ℂ :=
  fun y =>
    if hp : S.inIdentity _ y.1 then
      if hn : S.inIdentity _ y.2 then f (V.β.symm ⟨y.1,hp⟩, W.β.symm ⟨y.2,hn⟩)
      else 0
    else 0

/-- Independent averages, one in each variable. -/
def productAverage (f : SchwartzBruhat (D.pos.G × D.neg.G)) :=
  outerAverage (productAut (.refl _) W.c)
    (outerAverage (productAut V.c (.refl _)) f)

/-- Matching for the chosen embedding of the split, using the three
averages followed by zero extension. -/
def averagedMatching (f : SchwartzBruhat X.G)
    (f' : SchwartzBruhat (D.pos.G × D.neg.G)) : Prop :=
  D.transfer.matching _ _ _ D.xi (U.lift (outerAverage U.c f)).val
    (productTest D V W (productAverage D V W f'))

end ClassicalPacket

open ClassicalPacket

/-- Construction of external product data and of the connected comparison
from regular transfer in compatible coordinates. -/
def ClassicalComparisonStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C}
    {P : ECR.Parameter.{u,v,w,i} C}
    (X : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P),
    (∀ {P' : ECR.Parameter.{u,v,w,i} C}
      (Y : ClassicalPacket.{u,v,w,i,g,r,o,j,b,h,z,e} F S P'),
        Nonempty (ProductData X Y)) ∧
    ∀ (w' : WhittakerDatum F X.G) {s : A P.I}
      (D : Factors.{u,v,w,i,g,r,o,j,b,h,z,e,a} F S (P := P) s)
      (U : Coordinates X w') (V : Coordinates D.pos D.pos.w₀)
      (W : Coordinates D.neg D.neg.w₀)
      {R : Type p} [Fintype R] (plus : R → WhittakerDatum F D.pos.G)
      (minus : R → WhittakerDatum F D.neg.G)
      (T : RegularTest.{h,h,j,j,z,z,m,p,k,l} X.μ (D.pos.μ.prod D.neg.μ)
        X.Q.characters (D.tensor.characters D.pos D.neg) (averagedMatching D U V W)
        w'.U w'.χ (fun r => (plus r).U.prod (minus r).U)
        (fun r => prodCharacter (plus r).χ (minus r).χ))
      (ι : T.F ≃+* F), Continuous ι → Continuous ι.symm →
      ∀ (τ : SchwartzBruhat T.Y →ₗ[ℂ] SchwartzBruhat T.Y)
        (σ ρ : SchwartzBruhat T.Z →ₗ[ℂ] SchwartzBruhat T.Z),
        OuterCompatible T.A U.c τ →
        OuterCompatible T.B (productAut V.c (.refl _)) σ →
        OuterCompatible T.B (productAut (.refl _) W.c) ρ →
        Nonempty (Comparison.{u,v,w,i,g,r,o,j,b,h,z,e,a,m,p,k,l} X w' D)

end Langlands.Endoscopy.Generic
