import Langlands.Endoscopy.Weighted.DiagramCorootPullback
import Langlands.Endoscopy.Weighted.DiagramInducedPairing
import Langlands.Endoscopy.Weighted.ParameterSequences

/-! # The induced parameter and the defect of the dual section -/
noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical ValuativeRel Topology
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)
  {Ω : Type} [Field Ω] [Algebra F Ω] {U V : Type*} [CommGroup U] [CommGroup V]
  {W : Type*} [Group W] (p : W →* Gal(Ω/F))

abbrev SignedParameters := ∀ i : q.support, RootParameter.normOne (q.reversal i) p
abbrev PairParameters := ∀ i : q.support, RootParameter.pairs (q.reversal i) p

variable {q} (g : ∀ i : q.support, Gauge (q.reversal i) Ω)

def parameterNorms : TorusSequence W (q.SignedParameters p) (q.Parameters p) (q.PairParameters p) :=
  TorusSequence.pi fun i : q.support =>
    RootParameter.normSequence (q.reversal i) (q.symm_of_support i).involutive (g i) p

def parameterQuotients : TorusSequence W (q.PairParameters p) (q.Parameters p) (q.SignedParameters p) :=
  TorusSequence.pi fun i : q.support =>
    RootParameter.quotientSequence (q.reversal i) (q.symm_of_support i).involutive (g i) p

theorem parameter_retract (x : q.Parameters p) (i : q.support) (j : R.rootField i.val →ₐ[F] Ω)
    (hj : j ∈ (g i).pos) :
    RootParameter.axis ((parameterNorms p g).retract x i).val j = RootParameter.axis (x i) j := by
  have he : (parameterNorms p g).retract x i =
      (RootParameter.normSequence (q.reversal i) (q.symm_of_support i).involutive (g i) p).retract (x i) :=
    TorusSequence.pi_coordinate _ (x := x) rfl i
  rw [he]
  exact RootParameter.norm_retract (q.reversal i) (q.symm_of_support i).involutive (g i) (x i) j hj

variable (q) {p} {X : TorusComplex Gal(Ω/F) U V}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {U' V' : Type*} [TopologicalSpace W] [CommGroup U'] [CommGroup V']
  {Y : TorusComplex W U' V'}
  {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ)

abbrev rowDual (i : q.support) : DualCoroot (q.reversal i) p Y :=
  (b.symmetric i.val (q.symm_of_support i)).d

/-- The signed evaluation on degree one dual to the coroot product. -/
def pullDual : V' →* q.SignedParameters p where
  toFun v i := ⟨RootParameter.axis.symm fun j => (q.rowDual b i).eval j v ^ n i.val, by
    apply RootParameter.ext
    intro j
    change (q.rowDual b i).eval (j.comp (q.reversal i).toAlgHom) v ^ n i.val *
      (q.rowDual b i).eval j v ^ n i.val = 1
    rw [(q.rowDual b i).neg, inv_zpow, inv_mul_cancel]⟩
  map_one' := by
    funext i
    apply Subtype.ext
    apply RootParameter.ext
    intro j
    change (q.rowDual b i).eval j 1 ^ n i.val = 1
    rw [map_one, one_zpow]
  map_mul' x y := by
    funext i
    apply Subtype.ext
    apply RootParameter.ext
    intro j
    change (q.rowDual b i).eval j (x * y) ^ n i.val =
      (q.rowDual b i).eval j x ^ n i.val * (q.rowDual b i).eval j y ^ n i.val
    rw [map_mul, mul_zpow]

theorem pullDual_eq (w : W) (v : V') : q.pullDual b n (Y.act₁ w v) = w • q.pullDual b n v := by
  funext i
  apply Subtype.ext
  apply RootParameter.ext
  intro j
  exact congrArg (· ^ n i.val) ((q.rowDual b i).equivariant w j v)

theorem pullDual_kills (x : U') : q.pullDual b n (Y.d x) = 1 := by
  funext i
  apply Subtype.ext
  apply RootParameter.ext
  intro j
  exact (congrArg (· ^ n i.val) ((q.rowDual b i).killed j x)).trans (one_zpow _)

theorem pullDual_sign (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))
    (i : q.support) (j : R.rootField i.val →ₐ[F] Ω) :
    RootParameter.axis (q.pullDual b n z.2 i).val j = -1 := by
  change (b.symmetric i.val (q.symm_of_support i)).d.eval j z.2 ^ n i.val = -1
  rw [(b.symmetric i.val (q.symm_of_support i)).eval_eq hz j (base F (R.rootField i.val) Ω),
    b.dual, q.dual_neg b hz i.val i.property, (hn i.val i.property).neg_one_zpow]

theorem parameter_defect [IsTopologicalGroup W] (hz : Y.IsCycle z) (hn : ∀ i ∈ q.support, Odd (n i))
    (d : q.WeilLift p (q.gauges b)) (w : W) :
    ((parameterNorms p (q.gauges b)).proj (d.parameter w))⁻¹ =
      (parameterQuotients p (q.gauges b)).defect w (q.pullDual b n z.2) := by
  funext i
  apply RootParameter.pairs_ext _ (q.gauges b i)
  intro j hj
  unfold parameterQuotients
  rw [TorusSequence.pi_defect]
  refine Eq.trans ?_ (RootParameter.quotient_defect (q.reversal i)
    (q.symm_of_support i).involutive (q.gauges b i) w (q.pullDual b n z.2 i) j hj).symm
  change (RootParameter.axis (d.parameter w i) j *
    RootParameter.axis (d.parameter w i) (j.comp (q.reversal i).toAlgHom))⁻¹ = _
  rw [d.parameter_sign w i j hj, q.pullDual_sign b n hz hn]
  split <;> simp

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
