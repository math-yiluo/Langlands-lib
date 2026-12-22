import Langlands.Endoscopy.Weighted.RootParameterSign
import Langlands.Endoscopy.Weighted.DiagramPullback

/-! # The explicit diagram root product as an induced-torus pairing -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits

section Product
open Principal.TorusComplex
variable {Γ W I : Type*} [Group Γ] [TopologicalSpace Γ] [Group W] [TopologicalSpace W]
  {A B : I → Type*} [∀ i, CommGroup (A i)] [∀ i, CommGroup (B i)] [∀ i, TopologicalSpace (B i)]
  [∀ i, MulDistribMulAction Γ (A i)] [∀ i, MulDistribMulAction W (B i)]

abbrev inducedPoints (Γ A : Type*) [Group Γ] [TopologicalSpace Γ] [CommGroup A]
    [MulDistribMulAction Γ A] := points (MulDistribMulAction.toMulAut Γ A)

abbrev inducedParameters (W B : Type*) [Group W] [TopologicalSpace W] [CommGroup B]
    [TopologicalSpace B] [MulDistribMulAction W B] := parameters (MulDistribMulAction.toMulAut W B)

private theorem points_row {x : (Γ → PUnit.{1}) × (∀ i, A i)}
    (hx : (inducedPoints Γ (∀ i, A i)).IsCycle x) (i : I) :
    (inducedPoints Γ (A i)).IsCycle (x.1, x.2 i) :=
  ⟨hx.1, hx.2.1, fun σ => congrFun (hx.2.2 σ) i⟩

private theorem parameters_row {y : (W → ∀ i, B i) × PUnit.{1}}
    (hy : (inducedParameters W (∀ i, B i)).IsCycle y) (i : I) :
    (inducedParameters W (B i)).IsCycle (fun w => y.1 w i, y.2) :=
  ⟨(continuous_apply i).comp (show Continuous y.1 from hy.1),
    fun v w => congrFun (hy.2.1 v w) i, fun _ => Subsingleton.elim _ _⟩

/-- Ordinary pairing of a finite product, evaluated on matching coordinates. -/
def inducedPairing [Fintype I] (P : ∀ i, Pairing (inducedPoints Γ (A i)) (inducedParameters W (B i))) :
    Pairing (inducedPoints Γ (∀ i, A i)) (inducedParameters W (∀ i, B i)) where
  pair x y := ∏ i, (P i).pair (x.1, x.2 i) (fun w => y.1 w i, y.2)
  mul_left _ _ _ hx hx' hm hy := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (P i).mul_left _ _ _ (points_row hx i) (points_row hx' i)
      (points_row hm i) (parameters_row hy i)
  mul_right _ _ _ hx hy hy' hm := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (P i).mul_right _ _ _ (points_row hx i) (parameters_row hy i)
      (parameters_row hy' i) (parameters_row hm i)
  change_left _ _ u hx hy hm := Finset.prod_congr rfl fun i _ =>
    (P i).change_left _ _ u (points_row hx i) (parameters_row hy i) (points_row hm i)
  change_right _ _ u hx hy hm := Finset.prod_congr rfl fun i _ =>
    (P i).change_right _ _ (u i) (points_row hx i) (parameters_row hy i) (parameters_row hm i)

end Product

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramTransferRoots

variable (q : DiagramTransferRoots R)
  {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (p : W →* Gal(Ω/F)) (g : ∀ i : q.support, Gauge (q.reversal i) Ω)

abbrev Parameters := ∀ i : q.support, RootParameter p (R.rootField i.val)

/-- Choice of the signed Weil representatives, compatible reciprocity, and
the continuous character on each root field. -/
structure WeilLift where
  trans : ∀ i : q.support, RootParameter.Signed p (base F (R.rootField i.val) Ω) (g i)
  reciprocity : ∀ i, (trans i).Quadratic (q.symm_of_support i).involutive
  character : ∀ i : q.support, (R.rootField i.val)ˣ →ₜ* ℂˣ
  agrees : ∀ (i : q.support) (x : (R.rootField i.val)ˣ), q.χ i.val x = (character i x : ℂ)
  kernel : ∀ i (a : fixedUnits (q.symm_of_support i).signAut), character i a.val = 1 ↔
    a ∈ (relativeNorm (q.symm_of_support i).signAut (q.symm_of_support i).involutive).range

namespace WeilLift
variable {q p g} (d : q.WeilLift p g)

def parameter (w : W) : q.Parameters p :=
  fun i => (d.trans i).cochain ((d.reciprocity i).character (d.character i)) w

theorem parameter_sign (w : W) (i : q.support) (j : R.rootField i.val →ₐ[F] Ω) (hj : j ∈ (g i).pos) :
    RootParameter.axis (d.parameter w i) j *
      RootParameter.axis (d.parameter w i) (j.comp (q.reversal i).toAlgHom) =
        if RootParameter.back p w j ∈ (g i).pos then 1 else -1 :=
  (d.reciprocity i).opposite_product (d.character i) (d.kernel i) w j hj

variable [FiniteDimensional F K] (hc : Continuous p)

include hc in
theorem cycle : (inducedParameters W (q.Parameters p)).IsCycle (d.parameter, 1) := by
  have he (i : q.support) := (d.trans i).cycle ((d.reciprocity i).character (d.character i)) hc
  exact ⟨continuous_pi fun i => (he i).1, fun v w => funext fun i => (he i).2.1 v w,
    fun _ => Subsingleton.elim _ _⟩

variable [IsSepClosure F Ω]
private local instance rootGalois (i : R.Index) : IsGalois (R.rootField i) Ω :=
  IsGalois.tower_top_of_isGalois F (R.rootField i) Ω

def pairing : TorusComplex.Pairing (inducedPoints Gal(Ω/F) (q.Induced Ω))
    (inducedParameters W (q.Parameters p)) :=
  inducedPairing (A := fun i : q.support => RootOrbitUnits F (R.rootField i.val) Ω)
    (B := fun i : q.support => RootParameter p (R.rootField i.val)) fun i =>
    RootParameter.pairing (base F (R.rootField i.val) Ω) (d.reciprocity i).artin.toMulEquiv.toMonoidHom

include hc in
theorem pair_row (i : q.support) (x : (R.rootField i.val)ˣ) :
    (RootParameter.pairing (base F (R.rootField i.val) Ω) (d.reciprocity i).artin.toMulEquiv.toMonoidHom).pair
      (1, diagonal F Ω x) (fun w => d.parameter w i, 1) = d.character i x := by
  rw [RootParameter.pair_diagonal]
  exact ((d.trans i).value_cochain ((d.reciprocity i).character (d.character i)) hc
    (d.reciprocity i).artin.toMulEquiv.toMonoidHom x).trans ((d.reciprocity i).eval_artin (d.character i) x)

variable [CharZero K] (ε : rationalPoints S.toGrp)

include hc in
theorem pair_lift (ha : ∀ i, ¬R.Symmetric i → ∀ x, x ≠ 0 → q.χ i x = 1) :
    (d.pairing.pair (1, q.diagonalLift ε Ω) (d.parameter, 1) : ℂ) =
      (q.leading ε : ℂ) * typeThreeCorrection q.factor := by
  rw [q.leading_lift ε ha, ← Finset.prod_coe_sort, pairing, inducedPairing, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (congrArg Units.val (d.pair_row hc i (q.lift ε i.val))).trans (d.agrees i _).symm

end WeilLift
end DiagramTransferRoots
namespace DiagramRootChart.NormCharacters
variable (N : NormCharacters R) (e : ∀ i, N.Extension i)
  (s : D.Y →+ Additive ℂˣ) (a b : ∀ i, (R.rootField i)ˣ)
  {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W] {p : W →* Gal(Ω/F)}

/-- Supply the character and norm condition from the same extensions as the diagram product. -/
def weilLift {g : ∀ i : (N.roots e s a b).support, Gauge ((N.roots e s a b).reversal i) Ω}
    (t : ∀ i : (N.roots e s a b).support, RootParameter.Signed p (base F (R.rootField i.val) Ω) (g i))
    (l : ∀ i, (t i).Quadratic ((N.roots e s a b).symm_of_support i).involutive) : (N.roots e s a b).WeilLift p g where
  trans := t
  reciprocity := l
  character i := ⟨(e i.val).χ, (e i.val).continuous⟩
  agrees i x := atZero_apply _ _
  kernel i x := by
    change (e i.val).χ x.val = 1 ↔ _
    rw [(e i.val).restrict ((N.roots e s a b).symm_of_support i) x]
    exact N.kernel _ _ _

end DiagramRootChart.NormCharacters
end Langlands.Endoscopy.Weighted
