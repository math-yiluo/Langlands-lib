import Langlands.Endoscopy.Weighted.WeilInversionSign
import Langlands.Endoscopy.Weighted.DiagramFullParameter
import Langlands.Endoscopy.Weighted.DiagramPinnedArgument

/-! # The signed asymmetric Weil cochain on all diagram places -/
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
  {W U' V' : Type*} [Group W] [TopologicalSpace W]
  [CommGroup U'] [CommGroup V'] [TopologicalSpace U'] {Y : TorusComplex W U' V'}
  {p : W →* Gal(Ω/F)} {reg : ∀ f : Gal(Ω/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  (b : R.CorootSystem hp reg Q q.s z) (u : q.DualNormRoots p Y z)

open WeilInversion Langlands.Algebra.SeparableTensor

/-- Evaluate with respect to the original root, including on the opposite copy. -/
def weilProduct (f : R.Place Ω → ℂˣ) (σ : Gal(Ω/F)) : U' :=
  ∏ k ∈ b.inversions σ, u.eval k (f k)

def oppositeData (f : R.Index → ℂˣ) (k : R.Place Ω) : ℂˣ :=
  if q.copy b k then f k.1 else 1

def asymmetricSign (a : R.Index → ℕ) (σ : Gal(Ω/F)) : U' :=
  q.weilProduct b u (q.oppositeData b (fun i => (-1) ^ a i)) σ

def ambientPower (R : DiagramRootChart C K S) (i : R.Index) : ℕ :=
  ambient (R.orbit i).Multipliable

def endoscopicPower (i : R.Index) : ℕ :=
  endoscopic (R.orbit i).Multipliable ((R.orbit i).dualNorm q.s)

theorem correction_product (σ : Gal(Ω/F)) :
    q.dualCorrection b R.powers u (b.inversions σ) =
      q.weilProduct b u (q.oppositeData b (fun i => (R.orbit i).dualNorm q.s ^ R.powers i)) σ := by
  let f := q.oppositeData b (fun i => (R.orbit i).dualNorm q.s ^ R.powers i)
  have he : q.weilProduct b u f σ =
      ∏ k ∈ (b.inversions σ).filter (fun k => k.1 ∉ q.support), u.eval k (f k) := by
    rw [weilProduct,Finset.prod_filter]
    refine Finset.prod_congr rfl fun k _ => ?_
    by_cases h : k.1 ∈ q.support
    · simp [h, f, oppositeData, copy, ((q.mem_support _).mp h).1]
    · simp [h]
  change _ = q.weilProduct b u f σ
  rw [he, dualCorrection, ← Finset.prod_filter]
  refine Finset.prod_bij (fun k _ => Outside.place k.val) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, k.val.1.property⟩
  · intro i _ j _ hij
    exact q.place_injective b hij
  · intro k hk
    obtain ⟨hi, hn⟩ := Finset.mem_filter.mp hk
    let j : (q.weilOrientation b).pos :=
      ⟨q.attachOutside b k hn, q.attach_positive b σ k hn (Finset.mem_filter.mp hi).2⟩
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩
  · intro k _
    unfold f oppositeData
    rw [q.positive_copy b k]
    rfl

def weilCommon (k : R.Place Ω) : ℂˣ :=
  common (R.orbit k.1).Multipliable ((R.orbit k.1).dualNorm q.s) (q.copy b k)

def weilChange (k : R.Place Ω) : ℂˣ :=
  WeilInversion.change (R.orbit k.1).Multipliable ((R.orbit k.1).dualNorm q.s) (q.copy b k)

def weilShift : U' := ∏ k : R.Place Ω, u.eval k (q.weilChange b k)

theorem weilShift_killed : Y.d (q.weilShift b u) = 1 := by
  simp only [weilShift, map_prod, u.killed, Finset.prod_const_one]

theorem weilShift_act (w : W) : Y.act₀ w (q.weilShift b u) =
    ∏ k : R.Place Ω, u.eval k (q.weilChange b ⟨k.1, (p w).symm.toAlgHom.comp k.2⟩) := by
  rw [weilShift, map_prod, Fintype.prod_sigma, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun i _ => ?_
  refine Fintype.prod_equiv (embeddingPermutation F (R.rootField i) Ω (p w)) _ _ fun j => ?_
  have he : (p w).symm.toAlgHom.comp ((p w).toAlgHom.comp j) = j :=
    AlgHom.ext fun y => (p w).symm_apply_apply (j y)
  simp only [embeddingPermutation_apply, he, ← u.act]

omit [TopologicalSpace U'] in
theorem weilCommon_symmetric (hz : Y.IsCycle z) (k : R.Place Ω) (hk : R.Symmetric k.1) :
    q.weilCommon b k = 1 := by
  apply common_at_signs
  by_cases he : (R.orbit k.1).dualNorm q.s = 1
  · exact Or.inl he
  · exact Or.inr (q.dual_neg b hz _ ((q.mem_support _).mpr ⟨hk,he⟩))

omit [TopologicalSpace U'] in
private theorem weil_row (hz : Y.IsCycle z) (σ : Gal(Ω/F)) (k : R.Place Ω) :
    (if b.Inverts σ k then
      q.oppositeData b (fun i => (-1) ^ ambientPower R i) k /
      q.oppositeData b (fun i => (-1) ^ q.endoscopicPower i) k *
      q.oppositeData b (fun i => (R.orbit i).dualNorm q.s ^ R.powers i) k else 1) =
    (if b.Inverts σ k then q.weilCommon b k else 1) *
      ((q.weilChange b k)⁻¹ * q.weilChange b ⟨k.1,σ.symm.toAlgHom.comp k.2⟩) := by
  by_cases h : R.Symmetric k.1
  · simp [q.weilCommon_symmetric b hz k h, oppositeData, copy, weilChange, WeilInversion.change, h]
  · have ht := copy_formula (R.orbit k.1).Multipliable ((R.orbit k.1).dualNorm q.s)
      (q.copy b k) (q.copy b ⟨k.1,σ.symm.toAlgHom.comp k.2⟩)
    by_cases hi : k.2 ∈ b.positive k.1 h <;>
      by_cases hj : σ.symm.toAlgHom.comp k.2 ∈ b.positive k.1 h <;>
      simp [DiagramRootChart.CorootSystem.Inverts, oppositeData, copy, weilCommon, weilChange,
        sign, ambientPower, endoscopicPower, DiagramRootChart.powers,h,hi,hj] at ht ⊢ <;> exact ht

theorem weil_product (hz : Y.IsCycle z) (w : W) :
    q.asymmetricSign b u (ambientPower R) (p w) / q.asymmetricSign b u q.endoscopicPower (p w) *
      q.dualCorrection b R.powers u (b.inversions (p w)) =
    q.weilProduct b u (q.weilCommon b) (p w) * ((q.weilShift b u)⁻¹ * Y.act₀ w (q.weilShift b u)) := by
  rw [q.correction_product b u, q.weilShift_act b u w]
  simp only [asymmetricSign, weilProduct, ← Finset.prod_div_distrib, ← Finset.prod_mul_distrib,
    DiagramRootChart.CorootSystem.inversions, Finset.prod_filter, weilShift, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have he := congrArg (u.eval k) (q.weil_row b hz (p w) k)
  by_cases hi : b.Inverts (p w) k <;>
    simpa only [hi, ite_true, ite_false, map_div, map_mul, map_inv, map_one, div_one, mul_one] using he

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
