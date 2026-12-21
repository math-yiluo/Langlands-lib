import Langlands.Endoscopy.Weighted.DiagramInversions
import Langlands.Endoscopy.Weighted.DiagramPullback

/-! # Signed coroot products in the enlarged torus complex -/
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
  (X : TorusComplex Gal(Ω/F) U V)

/-- The norm characters on degree one, with trivial restriction to the differential. -/
structure RootMap where
  root : V →* q.Signed Ω
  equivariant : ∀ σ v, root (X.act₁ σ v) = σ • root v
  kills : ∀ u, root (X.d u) = 1

variable {X} [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U'] [CommGroup V']
  {Y : TorusComplex W U' V'} {p : W →* Gal(Ω/F)}
  {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (n : R.Index → ℤ) (r : q.RootMap X)

abbrev gauges (i : q.support) : Gauge (q.reversal i) Ω :=
  (b.symmetric i.val (q.symm_of_support i)).g

abbrev rowCoroot (i : q.support) : Coroot (q.reversal i) X :=
  (b.symmetric i.val (q.symm_of_support i)).r

/-- Each signed coroot occurs with the specified integral multiplicity. -/
def pushCoroot : q.Signed Ω →* U where
  toFun t := ∏ i : q.support, (q.rowCoroot b i).product (q.gauges b i) (t i) ^ n i.val
  map_one' := by simp
  map_mul' x y := by simp only [Pi.mul_apply, map_mul, mul_zpow, Finset.prod_mul_distrib]

def coordinates : (norms (q.gauges b)).Coordinates (quotients (q.gauges b)) X where
  coroot := q.pushCoroot b n
  root := r.root
  coroot_eq σ t := by
    simp only [pushCoroot, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact congrArg (· ^ n i.val) (Coroot.product_smul (q.symm_of_support i).involutive
      (q.gauges b i) (q.rowCoroot b i) σ (t i))
  root_eq := r.equivariant
  killed t := by
    simp only [pushCoroot, MonoidHom.coe_mk, OneHom.coe_mk, map_prod, map_zpow]
    refine Finset.prod_eq_one fun i _ => ?_
    have he := (Coroot.kernelMap (q.symm_of_support i).involutive (q.gauges b i)
      (q.rowCoroot b i) reg).killed (t i)
    exact (congrArg (· ^ n i.val) he).trans (one_zpow _)
  kills := r.kills
  regular f := X.regular (fun σ => (f σ).1) ∧ IsLocallyConstant (fun σ => (f σ).2)
  reg _ h := ⟨h, IsLocallyConstant.const 1⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra K Ω] [IsScalarTower F K Ω] in
private theorem unordered_lc (a : q.Unordered Ω) : IsLocallyConstant (fun σ : Gal(Ω/F) => σ • a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have he : ∀ᶠ τ in 𝓝 σ, ∀ i : q.support, τ • (a i).val = σ • (a i).val :=
    eventually_all.mpr fun i => (action_lc (a i).val).eventually_eq σ
  exact he.mono fun _ h => funext fun i => Subtype.ext (h i)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra K Ω] [IsScalarTower F K Ω] in
private theorem induced_lc (a : q.Induced Ω) : IsLocallyConstant (fun σ : Gal(Ω/F) => σ • a) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have he : ∀ᶠ τ in 𝓝 σ, ∀ i : q.support, τ • a i = σ • a i :=
    eventually_all.mpr fun i => (action_lc (a i)).eventually_eq σ
  exact he.mono fun _ h => funext h

theorem reduce_regular (y : (Gal(Ω/F) → U) × V) (hy : IsLocallyConstant y.1)
    (a : q.Unordered Ω) :
    (q.coordinates b n r).enlarge.regular ((q.coordinates b n r).enlarge.reduce y a).1 := by
  have ha := q.unordered_lc a
  let S₀ := norms (q.gauges b)
  have hd : IsLocallyConstant (fun σ => S₀.defect σ a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
    filter_upwards [(q.induced_lc (S₀.lift a)).eventually_eq σ, ha.eventually_eq σ] with τ ht he
    apply S₀.inj
    rw [S₀.inc_defect, S₀.inc_defect, ht, he]
  exact ⟨reg _ (hy.div (hd.comp (q.pushCoroot b n))), (IsLocallyConstant.const a).div ha⟩

variable [CharZero K] (ε : rationalPoints S.toGrp)

/-- The lifted root values in the inversion product, extended by one off the support. -/
def liftData (k : R.Place Ω) : Ωˣ :=
  if k.1 ∈ q.support then (Units.map k.2.toMonoidHom (q.lift ε k.1)) ^ n k.1 else 1

theorem left_eq {t : q.Signed Ω}
    (h : (quotients (q.gauges b)).proj (q.diagonalLift ε Ω) = t) (σ : Gal(Ω/F)) :
    (q.coordinates b n r).enlarge.left σ ((quotients (q.gauges b)).coordinate h) =
      (b.product (q.liftData n ε) σ)⁻¹ := by
  let a := (quotients (q.gauges b)).coordinate h
  let d := (norms (q.gauges b)).defect σ a
  change (∏ i : q.support, (q.rowCoroot b i).product (q.gauges b i) (d i) ^ n i.val) = _
  rw [DiagramRootChart.CorootSystem.product, DiagramRootChart.CorootSystem.inversions,
    Finset.prod_filter, Fintype.prod_sigma]
  let f := fun i : R.Index => ∏ j : R.rootField i →ₐ[F] Ω,
    if b.Inverts σ ⟨i, j⟩ then b.coroot ⟨i, j⟩ (q.liftData n ε ⟨i, j⟩) else 1
  have he : (∏ i : q.support, f i.val) = ∏ i, f i := by
    rw [Finset.prod_coe_sort]
    apply Finset.prod_subset (Finset.subset_univ _)
    intro i _ hi
    simp [f, liftData, hi]
  change _ = (∏ i, f i)⁻¹
  rw [← he, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [Coroot.product, MonoidHom.coe_mk, OneHom.coe_mk, ← Finset.prod_zpow, f,
    ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hi := q.symm_of_support i
  simp only [DiagramRootChart.CorootSystem.Inverts, DiagramRootChart.CorootSystem.coroot,
    dite_eq_left hi, liftData, ite_eq_left i.property]
  by_cases hj : j ∈ (q.gauges b i).pos
  · rw [ite_eq_left hj, show coord (d i).val j = _ from defect_at (q.gauges b) h σ i j hj]
    by_cases hk : σ.symm.toAlgHom.comp j ∈ (q.gauges b i).pos
    · simp only [gauges] at hj hk
      simp [gauges, hj, hk]
    · simp only [gauges] at hj hk
      simp [gauges, rowCoroot, hj, hk, map_zpow]
      rfl
  · simp only [gauges] at hj
    simp [gauges, hj]

/-- The reduced cochain uses the lifted arguments at inversions in the first
coordinate, and only the original point in the second. -/
theorem reduce_eq {y : (Gal(Ω/F) → U) × V} (hy : X.IsCycle y)
    (h : (quotients (q.gauges b)).proj (q.diagonalLift ε Ω) = r.root y.2) :
    (q.coordinates b n r).enlarge.reduce y ((quotients (q.gauges b)).coordinate h) =
      (fun σ => (y.1 σ * b.product (q.liftData n ε) σ,
        (q.coordinates b n r).enlarge.right σ y.2), y.2, 1) := by
  refine Prod.ext (funext fun σ => Prod.ext ?_ ?_) rfl
  · change y.1 σ / (q.coordinates b n r).enlarge.left σ ((quotients (q.gauges b)).coordinate h) = _
    rw [q.left_eq b n r ε h, div_inv_eq_mul]
  · exact div_eq_iff_eq_mul'.mpr (fixed_coordinate (q.gauges b) (q.coordinates b n r) h hy σ).symm

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
