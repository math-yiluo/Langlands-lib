import Langlands.Endoscopy.Weighted.DiagramDualTransport
import Langlands.Endoscopy.Weighted.DiagramWeilCochains
import Langlands.Endoscopy.Weighted.WeilNormalizers

/-! # The dual boundary equations for transported Weil lifts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots
variable (q : DiagramTransferRoots R)

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type} {U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p}
  {H₀ H₁ : Type*} [Group H₀] [Group H₁] [MulDistribMulAction W H₀] [MulDistribMulAction W H₁]
  {ρ : H₀ →* H₁} {A₀ : WeilTorus Y ρ}
  (b : R.CorootSystem hp reg Q q.s A₀.representative)

variable (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y A₀.representative) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  (ε : rationalPoints S.toGrp)
  {J₀ J₁ : Type*} [Group J₀] [Group J₁] [MulDistribMulAction Λ J₀]
  (π : J₀ →* J₁) (x : L.Input c'.coordinates)

/-- Point and normalizer formulas on the common dual group. -/
structure DualInput where
  j : M' →* J₀
  ad : N' →* J₁
  θ : MulAut J₁
  n : Λ → J₀
  m : Λ → J₀
  g : J₀
  s₀ : J₁
  data : a.Pos → PinnedArgument.Row
  point : ad x.point = π g * s₀ * (θ (π g))⁻¹
  word : ∀ h, j (x.x h / c'.coordinates.inversion h (dualArguments c' data x.point)) =
    normalizerRatio h (n h) (m h) g

variable {π x} (I : DualInput π x) (a₀ : A₀.Words)

/-- Transport of both words and their conjugator from the common pinning. -/
structure WeilTransport where
  t : U'
  φ : J₀ →* H₀
  ψ : J₁ →* H₁
  equiv : ∀ w g, φ (Dg.i w • g) = w • φ g
  projection : ∀ g, ψ (π g) = ρ (φ g)
  twist : ∀ y, ψ (I.θ y) = A₀.θ (ψ y)
  torus : ∀ v, φ (I.j v) = A₀.sc (Dg.f.f₀ v)
  adjoint : ∀ v, ψ (I.ad v) = A₀.ad (Dg.f.f₁ v)
  comm : ∀ v y, A₀.ad (Dg.f.f₁ v) * ρ (A₀.sc y) = ρ (A₀.sc y) * A₀.ad (Dg.f.f₁ v)
  ambient : ∀ w, φ (I.n (Dg.i w)) = a₀.n w
  endoscopic : ∀ w, φ (I.m (Dg.i w)) = a₀.m w
  conjugator : a₀.g = A₀.sc t * φ I.g
  origin : ψ I.s₀ = a₀.s₀
  rows : Dg.rows ε = I.data

namespace WeilTransport
variable {Dg ε I a₀} (f : Dg.WeilTransport ε I a₀)

def shift : U' := f.t * q.weilShift b u

theorem point : A₀.s = Dg.f.f₁ x.point * Y.d f.t := by
  refine a₀.point_change (f.φ I.g) f.t _ f.conjugator ?_ (f.comm x.point f.t)
  rw [← f.adjoint, I.point, map_mul, map_mul, map_inv, f.projection, f.twist, f.projection, f.origin]

theorem dual₁ : A₀.s = Dg.f.f₁ x.point * Y.d f.shift := by
  rw [shift,map_mul,q.weilShift_killed b u,mul_one,f.point]

theorem word (w : W) :
    A₀.sc (Dg.f.f₀ (x.x (Dg.i w)) /
      Dg.f.f₀ (c'.coordinates.inversion (Dg.i w) (dualArguments c' (Dg.rows ε) x.point))) =
      normalizerRatio w (a₀.n w) (a₀.m w) (f.φ I.g) := by
  rw [← map_div, ← f.torus, f.rows, I.word]
  simp only [normalizerRatio,map_mul,map_inv,f.ambient,f.endoscopic,f.equiv]

end WeilTransport

variable [IsTopologicalGroup W] (d : q.WeilLift p (q.gauges b))

/-- Character parameters for all rows, restricting to the induced Weil
parameters on the support. Both lifts use the same parameters. -/
structure WeilExpansion where
  values : W → ∀ i : R.Index, RootParameter p (R.rootField i)
  agrees : ∀ w, (fun i : q.support => values w i.val) = d.parameter w
  ambient : ∀ w, a₀.left w = q.weilCochain b u (ambientPower R) (values w) (p w)
  endoscopic : ∀ w, a₀.right w = q.weilCochain b u q.endoscopicPower (values w) (p w)

namespace WeilTransport
variable {Dg ε I a₀ d} (f : Dg.WeilTransport ε I a₀)

theorem dual₀ (e : WeilExpansion (b := b) (u := u) a₀ d) (w : W) :
    A₀.t w / q.rootProduct b (q.supportedDual u) (d.parameter w) *
      q.dualCorrection b R.powers u (b.inversions (p w)) =
    Dg.f.f₀ (x.x (Dg.i w)) * (f.shift⁻¹ * Y.act₀ w f.shift) := by
  refine a₀.corrected w _ f.t _ _ _ _ _ _ f.conjugator (f.word w) ?_
    (Dg.map_weil_product ε A₀.cycle x.point f.t f.point w)
  rw [e.ambient, e.endoscopic, q.weil_quotient b u (e.values w) A₀.cycle, e.agrees]

end WeilTransport
end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
