import Langlands.Endoscopy.Weighted.DiagramInversionTransport
import Langlands.Endoscopy.Weighted.DiagramWeilProduct

/-! # The Weil cochain in common root coordinates -/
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
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

variable (n : R.Index → ℤ) (r : NormRoots X R)

open WeylCup
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z) [Normal F K]
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry C Λ}
  {M N M' N' : Type*} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut Ωˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction W a.orientation.signs}
namespace Placement
variable {q b r u} (Dg : q.Placement b R.powers r u (L := L) (c := c) (c' := c'))
  (ε : rationalPoints S.toGrp)

/-- Apply the signed scalar to the common dual root. -/
def dualArguments (c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z')
    (e : a.Pos → PinnedArgument.Row) (v : N') (j : a.Pos) :=
  WeilInversion.argument (e j).multiple (c'.coordinates.root j v)

theorem dual_value (hz : Y.IsCycle z) (v : N') (t : U') (hv : z.2 = Dg.f.f₁ v * Y.d t)
    (i : q.Selected b) :
    c'.coordinates.root (Dg.idx i) v = q.onCopy b (q.allPlace b i.val)
      ((((R.orbit (q.allPlace b i.val).1).dualNorm q.s) ^ R.powers (q.allPlace b i.val).1)⁻¹) := by
  have he : c'.coordinates.root (Dg.idx i) v =
      (q.allDual b R.powers u).root (Dg.idx.symm (Dg.idx i)).val (Dg.f.f₁ v) :=
    Dg.backward.root (Dg.idx i) v
  have ht := q.rawDual_value b u hz (q.allPlace b i.val)
  rw [hv,map_mul,q.rawDual_kills,mul_one] at ht
  rw [he,Equiv.symm_apply_apply,q.dual_root_apply,ht]

theorem dual_term (hz : Y.IsCycle z) (v : N') (t : U') (hv : z.2 = Dg.f.f₁ v * Y.d t)
    (i : q.Selected b) :
    Dg.f.f₀ (c'.coordinates.coroot (Dg.idx i) (dualArguments c' (Dg.rows ε) v (Dg.idx i))) =
      u.eval (q.allPlace b i.val) (q.weilCommon b (q.allPlace b i.val)) := by
  have he (x : ℂˣ) : Dg.f.f₀ (c'.coordinates.coroot (Dg.idx i) x) =
      (q.allDual b R.powers u).coroot (Dg.idx.symm (Dg.idx i)).val x :=
    Dg.backward.coroot (Dg.idx i) x
  rw [he,Equiv.symm_apply_apply,q.dual_coroot_apply,dualArguments,Dg.dual_value hz v t hv,
    rows,Equiv.symm_apply_apply]
  cases h : q.copy b (q.allPlace b i.val) <;>
    simp [onCopy, h, weilCommon, WeilInversion.common, numericalRow, DiagramRootChart.powers]

theorem map_weilCommon (hz : Y.IsCycle z) (v : N') (t : U') (hv : z.2 = Dg.f.f₁ v * Y.d t)
    (w : W) :
    Dg.f.f₀ (c'.coordinates.inversion (Dg.i w) (dualArguments c' (Dg.rows ε) v)) =
      q.weilProduct b u (q.weilCommon b) (p w) := by
  let f := dualArguments c' (Dg.rows ε) v
  change Dg.f.f₀ (∏ j : a.Pos, if a.orientation.signs.neg (Dg.i w) j then
    c'.coordinates.coroot j (f j) else 1) = _
  rw [map_prod, ← Equiv.prod_comp Dg.idx, weilProduct, q.product_selected b Dg.hi]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [show a.orientation.signs.neg (Dg.i w) (Dg.idx i) = true ↔ _ from
    q.rootIndex_neg b a Dg.ha Dg.hb _ _ (Dg.act w) i]
  split
  · exact Dg.dual_term ε hz v t hv i
  · exact map_one _

theorem map_weil_product (hz : Y.IsCycle z) (v : N') (t : U') (hv : z.2 = Dg.f.f₁ v * Y.d t)
    (w : W) :
    q.asymmetricSign b u (ambientPower R) (p w) / q.asymmetricSign b u q.endoscopicPower (p w) *
      q.dualCorrection b R.powers u (b.inversions (p w)) =
    Dg.f.f₀ (c'.coordinates.inversion (Dg.i w) (dualArguments c' (Dg.rows ε) v)) *
      ((q.weilShift b u)⁻¹ * Y.act₀ w (q.weilShift b u)) := by
  rw [Dg.map_weilCommon ε hz v t hv, q.weil_product b u hz]

end Placement
end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
