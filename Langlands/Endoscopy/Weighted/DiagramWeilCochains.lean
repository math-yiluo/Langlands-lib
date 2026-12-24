import Langlands.Endoscopy.Weighted.DiagramWeilProduct

/-! # Cancellation of the symmetric character products -/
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


/-- Character product over the positive embeddings of a symmetric orbit.
Asymmetric character data are trivial. -/
def symmetricRow (i : R.Index) (f : RootParameter p (R.rootField i)) : U' :=
  if h : R.Symmetric i then
    ∏ j, if j ∈ (b.symmetric i h).g.pos then u.eval ⟨i,j⟩ (RootParameter.axis f j) else 1
  else 1

def symmetricProduct (a : R.Index → ℕ) (f : ∀ i : R.Index, RootParameter p (R.rootField i)) : U' :=
  ∏ i, q.symmetricRow b u i (f i) ^ a i

/-- The asymmetric sign and symmetric character parts of a Weil cochain. -/
def weilCochain (a : R.Index → ℕ) (f : ∀ i : R.Index, RootParameter p (R.rootField i))
    (σ : Gal(Ω/F)) : U' := q.asymmetricSign b u a σ * q.symmetricProduct b u a f

omit [TopologicalSpace U'] in
include b in
theorem power_support (hz : Y.IsCycle z) (i : q.support) :
    ambientPower R i.val = q.endoscopicPower i.val + 1 := by
  have h : (-1 : ℂˣ) ≠ 1 := by
    intro he
    have := congrArg Units.val he
    norm_num at this
  by_cases hm : (R.orbit i.val).Multipliable <;>
    simp [ambientPower,endoscopicPower,WeilInversion.endoscopic,WeilInversion.ambient,
      q.dual_neg b hz i.val i.property,h,hm]

theorem symmetricRow_off (i : R.Index) (hi : i ∉ q.support)
    (f : RootParameter p (R.rootField i)) :
    q.symmetricRow b u i f ^ ambientPower R i / q.symmetricRow b u i f ^ q.endoscopicPower i = 1 := by
  by_cases h : R.Symmetric i
  · have he : (R.orbit i).dualNorm q.s = 1 :=
      Classical.byContradiction fun hn => hi ((q.mem_support _).mpr ⟨h, hn⟩)
    simp [ambientPower,endoscopicPower,WeilInversion.endoscopic,he]
  · simp [symmetricRow,h]

variable (f : ∀ i : R.Index, RootParameter p (R.rootField i))

theorem symmetric_quotient (hz : Y.IsCycle z) :
    q.symmetricProduct b u (ambientPower R) f / q.symmetricProduct b u q.endoscopicPower f =
      q.rootProduct b (q.supportedDual u) (fun i => f i.val) := by
  rw [symmetricProduct,symmetricProduct,← Finset.prod_div_distrib]
  let g (i : R.Index) := q.symmetricRow b u i (f i) ^ ambientPower R i /
    q.symmetricRow b u i (f i) ^ q.endoscopicPower i
  have he : (∏ i, g i) = ∏ i : q.support, g i.val := by
    rw [← Finset.prod_subtype q.support (p := fun i => i ∈ q.support) (fun _ => Iff.rfl) g]
    exact (Finset.prod_subset (Finset.subset_univ _) fun i _ hi =>
      q.symmetricRow_off b u i hi (f i)).symm
  change (∏ i, g i) = ∏ i : q.support, (q.supportedDual u i).product (q.gauges b i) (f i.val)
  rw [he]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold g
  rw [q.power_support b hz i, pow_succ, mul_div_cancel_left]
  rw [symmetricRow,dite_eq_left (q.symm_of_support i)]
  rfl

theorem weil_quotient (hz : Y.IsCycle z) (σ : Gal(Ω/F)) :
    q.weilCochain b u (ambientPower R) f σ / q.weilCochain b u q.endoscopicPower f σ =
      q.asymmetricSign b u (ambientPower R) σ / q.asymmetricSign b u q.endoscopicPower σ *
        q.rootProduct b (q.supportedDual u) (fun i => f i.val) := by
  rw [weilCochain,weilCochain,← q.symmetric_quotient b u f hz]
  exact (div_mul_div_comm _ _ _ _).symm

end DiagramTransferRoots
end Langlands.Endoscopy.Weighted
