import Langlands.Endoscopy.Weighted.DiagramPinnedWord
import Langlands.Endoscopy.Weighted.DiagramUnramifiedRoots

/-! # Inertia and the action on all root embeddings -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

namespace DiagramRootChart
open LocalGalois LocalGalois.Separable Filter _root_.Topology GroupScheme.GaloisPointComparison
local notation "Ω" => SeparableClosure F
local notation "Γ" => Gal(SeparableClosure F/F)

/-- The inverse action on every embedding, retaining the orbit index. -/
def placeAction (R : DiagramRootChart C K S) (σ : Γ) (k : R.Place Ω) : R.rootField k.1 →ₐ[F] Ω :=
  σ.symm.toAlgHom.comp k.2

variable (R) [FiniteDimensional F K]

theorem placeAction_lc : IsLocallyConstant R.placeAction := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  suffices ∀ᶠ τ in 𝓝 σ, ∀ k, R.placeAction τ k = R.placeAction σ k from
    this.mono fun _ he => funext he
  refine eventually_all.mpr fun k => ?_
  let i := k.2
  have : FiniteDimensional F i.fieldRange := i.equivFieldRange.toLinearEquiv.finiteDimensional
  have ho := i.fieldRange.fixingSubgroup_isOpen.preimage
    (show Continuous (fun τ : Γ => σ * τ⁻¹) from continuous_const.mul continuous_inv)
  have hσ : σ ∈ (fun τ : Γ => σ * τ⁻¹) ⁻¹' (i.fieldRange.fixingSubgroup : Set Γ) := by simp
  filter_upwards [ho.mem_nhds hσ] with τ ht
  exact AlgHom.ext fun u => σ.eq_symm_apply.mpr
    ((IntermediateField.mem_fixingSubgroup_iff _ _).mp ht (i u) ⟨u, rfl⟩)

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  (hS : IsSplitTorus (baseChanged F (inertiaFixedField F) S.toGrp))
  (hsplit : IsSplitTorus (baseChanged F K S.toGrp))

include hS hsplit in
omit [FiniteDimensional F K] in
theorem placeAction_inertia [Normal F K] (σ : Γ) (hσ : σ ∈ separableInertia F) :
    R.placeAction σ = R.placeAction 1 := by
  funext k
  obtain ⟨i, j⟩ := k
  obtain ⟨τ, rfl⟩ := exists_move j
  let υ : Γ := τ⁻¹ * σ⁻¹ * τ
  have hu : υ ∈ separableInertia F :=
    (separableInertia_normal F).conj_mem' σ⁻¹ ((separableInertia F).inv_mem hσ) τ
  have hc := inertia_fixes_character (S := S) hS hsplit υ hu (R.character i)
  apply AlgHom.ext
  intro x
  have he := (R.mem_rootField_iff i x).mp x.property _ ((R.mem_stabilizer_iff i _).mp hc)
  have hf : υ (algebraMap K Ω (x : K)) = algebraMap K Ω (x : K) := by
    rw [← AlgEquiv.restrictNormal_commutes υ, he]
  change σ.symm (τ (algebraMap (R.rootField i) Ω x)) = τ (algebraMap (R.rootField i) Ω x)
  rw [IsScalarTower.algebraMap_apply (R.rootField i) K Ω]
  exact τ.symm_apply_eq.mp hf

variable {R}
variable {W U V U' V' : Type*} [Group W] [TopologicalSpace W] [CommGroup U] [CommGroup V]
  [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(SeparableClosure F/F) U V} {Y : TorusComplex W U' V'}
  {p : W →* Gal(SeparableClosure F/F)} {reg : ∀ f : Gal(SeparableClosure F/F) → U, IsLocallyConstant f → X.regular f}
  {Q : TorusComplex.Pairing X Y} {hp : DenseRange p} {z : (W → U') × V'}
  {s : D.Y →+ Additive ℂˣ}

namespace CorootSystem
open FoldedLift TwistedConjugacy
variable (b : R.CorootSystem hp reg Q s z) (a : ∀ i, (R.rootField i)ˣ)

theorem inversions_congr {σ τ : Γ} (h : R.placeAction σ = R.placeAction τ) :
    b.inversions σ = b.inversions τ := by
  ext k
  have he : σ.symm.toAlgHom.comp k.2 = τ.symm.toAlgHom.comp k.2 := congrFun h k
  simp only [inversions, Finset.mem_filter, Inverts, he]

theorem inversions_one : b.inversions 1 = ∅ := by
  ext k
  have he : (1 : Γ).symm.toAlgHom.comp k.2 = k.2 := rfl
  simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and, Inverts, he,
    Finset.notMem_empty, iff_false]
  split
  · simp
  · split <;> simp_all only [not_true_eq_false, not_false_eq_true]

include hS hsplit in
theorem inversions_inertia [Normal F K] (σ : Γ) (hσ : σ ∈ separableInertia F) :
    b.inversions σ = ∅ :=
  (b.inversions_congr (R.placeAction_inertia hS hsplit σ hσ)).trans b.inversions_one

variable [CharZero F]

theorem mwProduct_congr {σ τ : Γ} (h : b.inversions σ = b.inversions τ) :
    b.mwProduct a σ = b.mwProduct a τ := by
  simp only [mwProduct, product, doubleInversions, h]

variable {J J' Y' : Type*} [Group J] [Group J'] [MulDistribMulAction (Gal(SeparableClosure F/F)) J]
  [MulAction (Gal(SeparableClosure F/F)) Y'] {B₀ : TwistedSpace J' Y'} {π : J →* J'} {t : PinnedTorus X B₀ π}
  {a b} (d : b.PinnedWord a t)
  (hn : ∀ σ τ, b.inversions σ = b.inversions τ → t.n σ = t.n τ)

include d hn in
theorem PinnedWord.lc (hg : IsLocallyConstant (fun σ : Γ => σ • t.g)) : IsLocallyConstant t.v := by
  apply IsLocallyConstant.desc _ t.sc _ t.sc_injective
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ => ?_
  filter_upwards [R.placeAction_lc.eventually_eq σ, hg.eventually_eq σ] with τ he ht
  have hi := b.inversions_congr he
  change t.sc (t.v τ) = t.sc (t.v σ)
  rw [t.coord, t.coord, ht, hn τ σ hi, d.coroot_eq, d.coroot_eq, b.mwProduct_congr a hi]

include d hn hS hsplit in
theorem PinnedWord.inertia [Normal F K] (σ : Γ) (hσ : σ ∈ separableInertia F) :
    t.sc (t.r σ) * t.n σ = 1 := by
  have hi := b.inversions_congr (R.placeAction_inertia hS hsplit σ hσ)
  rw [hn σ 1 hi, d.coroot_eq, b.mwProduct_congr a hi, ← d.coroot_eq]
  have he := t.splitting 1 1
  simp only [one_smul, inv_mul_cancel, inv_one, mul_one] at he
  exact (mul_left_cancel (he.symm.trans (mul_one _).symm))

end CorootSystem
end DiagramRootChart
end Langlands.Endoscopy.Weighted
