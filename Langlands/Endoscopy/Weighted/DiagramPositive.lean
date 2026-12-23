import Langlands.Endoscopy.Weighted.OrbitQuotientDefect
import Langlands.Endoscopy.Weighted.PositiveCoordinates
import Langlands.Endoscopy.Weighted.DiagramFullParameter

/-! # Positive coordinates in the two diagram enlargements -/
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

/-- The positive embeddings on the support of the induced parameters. -/
abbrev Inside (g : ∀ i : q.support, Gauge (q.reversal i) Ω) := Σ i : q.support, (g i).pos

variable {q} (g : ∀ i : q.support, Gauge (q.reversal i) Ω)

def insideBack (σ : Gal(Ω/F)) (k : q.Inside g) : q.Inside g :=
  ⟨k.1, (g k.1).representative (σ.symm.toAlgHom.comp k.2.val)⟩

def insideNeg (σ : Gal(Ω/F)) (k : q.Inside g) : Bool :=
  decide (σ.symm.toAlgHom.comp k.2.val ∉ (g k.1).pos)

private def flatten {M : q.support → Type*} [∀ i, CommGroup (M i)] {N : Type*} [CommGroup N]
    (e : ∀ i, M i ≃* ((g i).pos → N)) : (∀ i, M i) ≃* (q.Inside g → N) where
  toFun x k := e k.1 (x k.1) k.2
  invFun f i := (e i).symm fun j => f ⟨i,j⟩
  left_inv x := funext fun i => (e i).symm_apply_apply (x i)
  right_inv f := funext fun k => congrFun ((e k.1).apply_symm_apply fun j => f ⟨k.1,j⟩) k.2
  map_mul' x y := funext fun k => congrFun (map_mul (e k.1) (x k.1) (y k.1)) k.2

def unorderedEquiv : q.Unordered Ω ≃* (q.Inside g → Ωˣ) :=
  flatten g (fun i => pairEquiv (q.reversal i) (q.symm_of_support i).involutive (g i))

def parametersEquiv {W : Type*} [Group W] (p : W →* Gal(Ω/F)) :
    q.PairParameters p ≃* (q.Inside g → ℂˣ) :=
  flatten g (fun i => RootParameter.pairEquiv (q.reversal i) (q.symm_of_support i).involutive (g i) p)

private theorem pos_prod {M N : Type*} [Fintype M] [CommGroup N] (s : Set M) (f : M → N) :
    (∏ j, if j ∈ s then f j else 1) = ∏ j : s, f j.val := by
  rw [← Finset.prod_filter]
  exact Finset.prod_subtype _ (fun j => by simp) f

variable (q) {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ) (r : NormRoots X R)

theorem inside_inverts (σ : Gal(Ω/F)) (k : q.Inside (q.gauges b)) :
    insideNeg (q.gauges b) σ k = true ↔ b.Inverts σ ⟨k.1.val,k.2.val⟩ := by
  simp only [insideNeg, decide_eq_true_eq, DiagramRootChart.CorootSystem.Inverts,
    dite_eq_left (q.symm_of_support k.1)]
  exact (and_iff_right k.2.property).symm

/-- Both off-diagonal terms in the geometric action use inverse evaluations. -/
def geomPositive : (q.coordinates b n (q.onSupport r)).enlarge.Positive (Outside.units F Ω)
    (q.Inside (q.gauges b)) where
  equiv := unorderedEquiv (q.gauges b)
  back := insideBack (q.gauges b)
  neg := insideNeg (q.gauges b)
  coroot k := (q.rowCoroot b k.1).eval k.2.val ^ n k.1.val
  root k := r.eval ⟨k.1.val,k.2.val⟩
  act σ x k := pairEquiv_smul _ (q.symm_of_support k.1).involutive (q.gauges b k.1) σ (x k.1) k.2
  left σ x := by
    let d := (norms (q.gauges b)).defect σ x
    change (∏ i : q.support, (q.rowCoroot b i).product (q.gauges b i) (d i) ^ n i.val) = _
    rw [Fintype.prod_sigma, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Coroot.product, MonoidHom.coe_mk, OneHom.coe_mk, pos_prod, ← Finset.prod_zpow,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hd : coord (d i).val j.val = if σ.symm.toAlgHom.comp j.val ∈ (q.gauges b i).pos
        then 1 else (coord (σ • (x i).val) j.val)⁻¹ := by
      unfold d norms
      rw [TorusSequence.pi_defect]
      exact norm_defect _ (q.symm_of_support i).involutive _ σ _ _ j.property
    rw [hd]
    by_cases h : σ.symm.toAlgHom.comp j.val ∈ (q.gauges b i).pos
    · simp [insideNeg, h]
    · simp only [insideNeg, h, not_false_eq_true, decide_true, ite_true, ite_false,
        MonoidHom.zpow_apply, map_inv, inv_zpow]
      rfl
  right σ v k := by
    let t := (q.onSupport r).root v
    change coord (((quotients (q.gauges b)).defect σ t) k.1).val k.2.val = _
    unfold quotients
    erw [TorusSequence.pi_defect, quotient_defect _ (q.symm_of_support k.1).involutive
      _ σ (t k.1) _ k.2.property]
    have ht : σ • t = (q.onSupport r).root (X.act₁ σ v) := ((q.onSupport r).equivariant σ v).symm
    change (if σ.symm.toAlgHom.comp k.2.val ∈ (q.gauges b k.1).pos then (1 : Ωˣ)
      else (coord ((σ • t) k.1).val k.2.val)⁻¹) = _
    rw [ht]
    by_cases h : σ.symm.toAlgHom.comp k.2.val ∈ (q.gauges b k.1).pos
    · simp [insideNeg, h]
    · simp only [insideNeg, h, not_false_eq_true, decide_true, ite_true, ite_false]
      rfl

variable [TopologicalSpace U'] (u : q.DualNormRoots p Y z)

/-- On the dual side the two inverse signs are absorbed in the evaluations. -/
def dualPositive : (q.dualCoordinates b n (q.supportedDual u)).enlarge.Positive
    (1 : W →* MulAut ℂˣ) (q.Inside (q.gauges b)) where
  equiv := parametersEquiv (q.gauges b) p
  back w := insideBack (q.gauges b) (p w)
  neg w := insideNeg (q.gauges b) (p w)
  coroot k := (u.eval ⟨k.1.val,k.2.val⟩).toMonoidHom⁻¹
  root k := ((q.rowDual b k.1).eval k.2.val ^ n k.1.val)⁻¹
  act w x k := RootParameter.pairEquiv_smul _ (q.symm_of_support k.1).involutive
    (q.gauges b k.1) p w (x k.1) k.2
  left w x := by
    let d := (parameterNorms p (q.gauges b)).defect w x
    change (∏ i : q.support, (q.supportedDual u i).product (q.gauges b i) (d i).val) = _
    rw [Fintype.prod_sigma, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [RootParameter.DualRoot.product, MonoidHom.coe_mk, OneHom.coe_mk, pos_prod,
      ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hd : RootParameter.axis (d i).val j.val =
        if (p w).symm.toAlgHom.comp j.val ∈ (q.gauges b i).pos
        then 1 else RootParameter.axis (w • (x i).val) j.val := by
      unfold d parameterNorms
      rw [TorusSequence.pi_defect]
      exact RootParameter.norm_defect _ (q.symm_of_support i).involutive _ w _ _ j.property
    rw [hd]
    by_cases h : (p w).symm.toAlgHom.comp j.val ∈ (q.gauges b i).pos
    · simp [insideNeg, h]
    · simp only [insideNeg, h, not_false_eq_true, decide_true, ite_true, ite_false,
        MonoidHom.inv_apply, inv_inv]
      rfl
  right w v k := by
    let t := q.pullDual b n v
    change RootParameter.axis (((parameterQuotients p (q.gauges b)).defect w t) k.1).val k.2.val = _
    unfold parameterQuotients
    erw [TorusSequence.pi_defect, RootParameter.quotient_defect _ (q.symm_of_support k.1).involutive
      _ w (t k.1) _ k.2.property]
    have ht : w • t = q.pullDual b n (Y.act₁ w v) := (q.pullDual_eq b n w v).symm
    change (if (p w).symm.toAlgHom.comp k.2.val ∈ (q.gauges b k.1).pos then (1 : ℂˣ)
      else RootParameter.axis ((w • t) k.1).val k.2.val) = _
    rw [ht]
    by_cases h : (p w).symm.toAlgHom.comp k.2.val ∈ (q.gauges b k.1).pos
    · simp [insideNeg, h]
    · simp only [insideNeg, h, not_false_eq_true, decide_true, ite_true, ite_false,
        MonoidHom.inv_apply, inv_inv, MonoidHom.zpow_apply]
      rfl

/-- One representative for each pair, on and off the support. -/
abbrev AllPositive := q.Inside (q.gauges b) ⊕ (q.orientation b).pos

def allGeom := (q.geomPositive b n r).sum (TorusEnlargement.ofSigns
  (q.evaluation b n r).coordinates IsLocallyConstant (IsLocallyConstant.const 1))

def allDual := (q.dualPositive b n u).sum (TorusEnlargement.ofSigns
  (q.dualEvaluation b n u).coordinates Continuous continuous_const)

abbrev allPlace (k : q.AllPositive b) : R.Place Ω :=
  Sum.elim (fun i => ⟨i.1.val,i.2.val⟩) (fun i => Outside.place i.val) k

omit [TopologicalSpace U'] in
theorem allGeom_neg (σ : Gal(Ω/F)) (k : q.AllPositive b) :
    (q.allGeom b n r).neg σ k = true ↔ b.Inverts σ (q.allPlace b k) := by
  cases k with
  | inl i => exact q.inside_inverts b σ i
  | inr i => exact q.outside_inverts b σ i

theorem allDual_neg (w : W) (k : q.AllPositive b) :
    (q.allDual b n u).neg w k = true ↔ b.Inverts (p w) (q.allPlace b k) := by
  cases k with
  | inl i => exact q.inside_inverts b (p w) i
  | inr i => exact q.weil_inverts b w i

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
