import Langlands.Endoscopy.Weighted.DiagramFullProduct

/-! # The geometric point with both auxiliary groups -/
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

variable {Ω : Type} [Field Ω] [Algebra F Ω]
variable {U V : Type*} [CommGroup U] [CommGroup V]
  {X : TorusComplex Gal(Ω/F) U V}
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F K] [IsSepClosure F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z)

theorem inversions_lc : IsLocallyConstant b.inversions := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  have he : ∀ᶠ τ in 𝓝 σ, ∀ k : R.Place Ω,
      τ.symm.toAlgHom.comp k.2 = σ.symm.toAlgHom.comp k.2 := by
    refine eventually_all.mpr fun k => ?_
    let i := k.2
    have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
    have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
      (show Continuous (fun τ : Gal(Ω/F) => σ * τ⁻¹) from continuous_const.mul continuous_inv)
    have hσ : σ ∈ (fun τ : Gal(Ω/F) => σ * τ⁻¹) ⁻¹'
        (i.fieldRange.fixingSubgroup : Set Gal(Ω/F)) := by simp
    filter_upwards [ho.mem_nhds hσ] with τ ht
    exact AlgHom.ext fun u => σ.eq_symm_apply.mpr
      ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht (i u) ⟨u, rfl⟩)
  filter_upwards [he] with τ ht
  ext k
  simp only [DiagramRootChart.CorootSystem.inversions, Finset.mem_filter,
    DiagramRootChart.CorootSystem.Inverts, ht k]

theorem product_lc (a : R.Place Ω → Ωˣ) : IsLocallyConstant (b.product a) :=
  (q.inversions_lc b).comp fun s => ∏ k ∈ s, b.coroot k (a k)

variable (n : R.Index → ℤ) (r : NormRoots X R)

/-- Signed coordinates after the reduction on the support. -/
abbrev exterior := ((q.evaluation b n r).onFull (q.coordinates b n (q.onSupport r)).enlarge).coordinates

abbrev fullGeom := (q.exterior b n r).enlarge IsLocallyConstant (IsLocallyConstant.const 1)

variable [CharZero K] (ε : rationalPoints S.toGrp) {y : (Gal(Ω/F) → U) × V}

/-- The auxiliary cochains on the support and on its complement are kept separately. -/
def fullPoint (x : (Gal(Ω/F) → U) × V) :
    (Gal(Ω/F) → (U × q.Unordered Ω) × ((q.orientation b).pos → Ωˣ)) ×
      ((V × q.Unordered Ω) × ((q.orientation b).pos → Ωˣ)) :=
  (fun σ => ((x.1 σ * b.product (q.fullData b n ε) σ,
      (q.coordinates b n (q.onSupport r)).enlarge.right σ x.2),
      (q.exterior b n r).right σ (x.2,1)), (x.2,1),1)

abbrev outerValues (k : (q.orientation b).pos) := q.outerValue ε k.val

theorem fullPoint_mul (hz : Y.IsCycle z) (x : (Gal(Ω/F) → U) × V) (σ : Gal(Ω/F)) :
    (q.reducedPoint b n (q.onSupport r) ε x).1 σ *
        (q.exterior b n r).inversion σ (q.outerValues b ε) =
      ((q.fullPoint b n r ε x).1 σ).1 := by
  rw [exterior, RootOrientation.Evaluation.inversion_onFull]
  refine Prod.ext ?_ (mul_one _)
  exact (mul_assoc _ _ _).trans (congrArg (x.1 σ * ·) (q.full_product b n r ε hz σ))

variable (hz : Y.IsCycle z) (hs : q.AllSigns ε) (hy : X.IsCycle y) (hl : IsLocallyConstant y.1)
  (hv : r.HasValues ε y.2)

include hz hs hy hl hv in
theorem inner_cycle : (q.coordinates b n (q.onSupport r)).enlarge.full.IsCycle
    (q.reducedPoint b n (q.onSupport r) ε y) :=
  q.reducedPoint_cycle b n (q.onSupport r) ε hz hs.restrict hy hl (q.onSupport_values r ε y.2 hv)

include hz hs hy hl hv in
theorem full_regular : (q.coordinates b n (q.onSupport r)).enlarge.full.regular (fun σ =>
    (q.reducedPoint b n (q.onSupport r) ε y).1 σ * (q.exterior b n r).inversion σ (q.outerValues b ε)) := by
  simp only [q.fullPoint_mul b n r ε hz]
  exact ⟨reg _ (hl.mul (q.product_lc b (q.fullData b n ε))),
    (q.inner_cycle b n r ε hz hs hy hl hv).1.2⟩

include hz hs hy hl hv in
theorem exterior_lc : IsLocallyConstant (fun σ => (q.exterior b n r).right σ (y.2,1)) := by
  have h := q.inner_cycle b n r ε hz hs hy hl hv
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  filter_upwards [(q.inversions_lc b).eventually_eq σ] with τ ht
  funext k
  have he : b.Inverts τ (Outside.place k.val) ↔ b.Inverts σ (Outside.place k.val) := by
    simpa only [DiagramRootChart.CorootSystem.inversions, Finset.mem_filter, Finset.mem_univ,
      true_and] using (show Outside.place k.val ∈ b.inversions τ ↔
        Outside.place k.val ∈ b.inversions σ by rw [ht])
  change (q.exterior b n r).right τ (q.reducedPoint b n (q.onSupport r) ε y).2 k =
    (q.exterior b n r).right σ (q.reducedPoint b n (q.onSupport r) ε y).2 k
  simp only [RootSigns.Coordinates.right, MonoidHom.coe_mk, OneHom.coe_mk,
    (q.exterior b n r).root_fixed h, q.outside_inverts b, he]

/-- The second point lift, with the opposite value as auxiliary coordinate. -/
def geomLift (hz : Y.IsCycle z) (hs : q.AllSigns ε) (hy : X.IsCycle y) (hl : IsLocallyConstant y.1)
    (hv : r.HasValues ε y.2) :
    (q.fullGeom b n r).PointLift (q.reducedPoint b n (q.onSupport r) ε y) :=
  (q.exterior b n r).pointLift (q.outerValues b ε) (q.inner_cycle b n r ε hz hs hy hl hv)
    (((q.outerLift r ε b n hs y.2 hv).onFull (q.coordinates b n (q.onSupport r)).enlarge 1).lifts)
    (IsLocallyConstant.const 1) (q.full_regular b n r ε hz hs hy hl hv)
    (q.exterior_lc b n r ε hz hs hy hl hv)

theorem geomLift_eq : (q.geomLift b n r ε hz hs hy hl hv).representative = q.fullPoint b n r ε y := by
  refine Prod.ext (funext fun σ => ?_) rfl
  erw [geomLift, RootSigns.Coordinates.pointLift_apply]
  exact Prod.ext (q.fullPoint_mul b n r ε hz y σ) rfl

include hz hs hy hl hv in
theorem fullPoint_cycle : (q.fullGeom b n r).full.IsCycle (q.fullPoint b n r ε y) := by
  rw [← q.geomLift_eq b n r ε hz hs hy hl hv]
  exact TorusEnlargement.PointLift.cycle _ (q.inner_cycle b n r ε hz hs hy hl hv)

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
