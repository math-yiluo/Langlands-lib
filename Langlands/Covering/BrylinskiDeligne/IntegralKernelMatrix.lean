import Langlands.Covering.BrylinskiDeligne.IntegralKernelBasics
import Langlands.Covering.BrylinskiDeligne.HigherRankSteinbergRootSubgroups
import Langlands.Covering.BrylinskiDeligne.SplitK2CoverRootSubgroupInjective

/-!
# The full Steinberg group in the matrix representation of the Chevalley model

The projection `π : St → C(k)` of the full Steinberg group factors through the Chevalley model
`M` of `C` (`modelProj`, `proj_eq_map`), whose rational points embed in `GL_r(k)` by the matrix
representation of the Chevalley data (`chevMatrix`, `chevMatrix_injective`). This module records
the resulting matrix projection `mat : St → GL_r(k)` and the facts about it used for the integral
splitting:

* `mat_rootGenerator`: `x_α(t) ↦ x_α(ε_α t)` with the integral sign `ε_α = ±1` of the root;
* `mat_torusWord`: the torus words go to the diagonal coroot matrices;
* `mat_simpleWeyl`, `exists_mat_simpleWeyl_conj`: the simple Weyl words go to the Chevalley Weyl
  elements `φ_i(w)`, which conjugate the root element of `β` to the root element of `s_i β` up to
  a sign `±1` of the parameter;
* `mat_torusWord_conj`: `h_a(c) x_β(t) h_a(c)⁻¹` has the matrix of `x_β(c^⟨β, a^∨⟩ t)`;
* `proj_eq_one_iff`, `proj_eq_of_mat_eq`: `π w = 1` exactly when `mat w = 1`, and equal
  matrices give equal projections.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.LocalSplitCover

open SplitK2Cover SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly

set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

namespace IntegralKernel

section Model

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h) {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  (M : CD.toChevalleyData.ChevGroup k)

/-- The full Steinberg group evaluated at the signed root points of the Chevalley model. -/
def modelProj :
    FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) →* rationalPoints M.H :=
  (fullSteinbergRootGroup CD M).projection

@[simp] theorem modelProj_rootGenerator (a : q.pinning.rootIndex) (t : k) :
    modelProj q M (FullSteinbergGroup.rootGenerator _ a t) = M.steinbergX a t :=
  (fullSteinbergRootGroup CD M).projection_root a t

theorem modelProj_weylWord (a : q.pinning.rootIndex) (c : kˣ) :
    modelProj q M (FullSteinbergGroup.weylWord _ a c) = M.steinbergW a c := by
  rw [FullSteinbergGroup.weylWord, SteinbergPresentationData.map_weylWord]
  simp only [modelProj_rootGenerator]
  exact chevalleySteinbergData_weylWord CD M .atLeastTwo a c

theorem modelProj_torusWord (a : q.pinning.rootIndex) (c : kˣ) :
    modelProj q M (FullSteinbergGroup.torusWord _ a c) = M.corootPt a c := by
  rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [modelProj_rootGenerator]
  exact chevalleySteinbergData_torusWord CD M .atLeastTwo a c

section Comparison

set_option backward.isDefEq.respectTransparency false

local instance : Module.Finite ℤ (characterLattice q.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite q.pinning.isSplitTorus).2

local instance : Module.Free ℤ (characterLattice q.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite q.pinning.isSplitTorus).1

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

/-- The projection to `C(k)` factors through the Chevalley model. -/
theorem proj_eq_map (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    pinnedFullSteinbergProjection q.pinning M g =
      rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom (modelProj q M g) :=
  SplitK2Cover.pinnedFullSteinbergProjection_eq_map q M g

theorem map_chevalleyIso_injective :
    Function.Injective (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom) := by
  intro y y' he
  have h1 := congrArg (rationalPoints.map (q.pinning.chevalleyIso M).groupIso.inv) he
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id,
    Grp.id_hom_hom, Category.comp_id] at h1
  exact h1

end Comparison

/-- Matrix evaluation of a rational point of the Chevalley model. -/
def chevMatrix : rationalPoints M.H →* GL (Fin CD.toChevalleyData.n) k :=
  HigherRankSteinberg.pointMatrix CD M

theorem chevMatrix_injective : Function.Injective (chevMatrix q M) :=
  HigherRankSteinberg.pointMatrix_injective CD M

theorem chevMatrix_rootPt (i : q.pinning.rootIndex) (t : k) :
    chevMatrix q M (M.rootPt i t) = CD.toChevalleyData.x i t := by
  change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    (GeneralLinear.pointsEquiv (Fin CD.toChevalleyData.n) (CommRingCat.of k) _
      (M.rootPt i t ≫ M.i.hom.hom)) = _
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  calc
    _ = Matrix.GeneralLinearGroup.map e.hom.hom (CD.toChevalleyData.x i (e.inv t)) :=
      congrArg (Matrix.GeneralLinearGroup.map e.hom.hom) (M.pointsEquiv_rootPt i t)
    _ = CD.toChevalleyData.x i (e.hom (e.inv t)) := CD.toChevalleyData.x_map e.hom.hom i _
    _ = _ := congrArg (CD.toChevalleyData.x i) (e.commRingCatIsoToRingEquiv.apply_symm_apply t)

theorem chevMatrix_steinbergX (i : q.pinning.rootIndex) (t : k) :
    chevMatrix q M (M.steinbergX i t) = CD.toChevalleyData.x i
      ((CD.toChevalleyData.steinbergSign i : ℤ) * t) :=
  chevMatrix_rootPt q M i _

theorem chevMatrix_corootPt (i : q.pinning.rootIndex) (a : kˣ) :
    chevMatrix q M (M.corootPt i a) =
      CD.toChevalleyData.torusHom (ChevalleyData.corootChar (P := q.pinning.rootDatum) i a) := by
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let C := CD.toChevalleyData
  let χ := ChevalleyData.corootCharRing (P := q.pinning.rootDatum) i
    (Units.map e.inv.hom.toMonoidHom a)
  change Matrix.GeneralLinearGroup.map e.hom.hom
    (GeneralLinear.pointsEquiv (Fin C.n) (CommRingCat.of k) _ (M.torusPt χ ≫ M.i.hom.hom)) = _
  calc
    _ = Matrix.GeneralLinearGroup.map e.hom.hom (C.torusHom χ) :=
      congrArg (Matrix.GeneralLinearGroup.map e.hom.hom) (M.pointsEquiv_torusPt χ)
    _ = C.torusHom ((Units.map e.hom.hom.toMonoidHom).comp χ) := C.torusHom_map _ _
    _ = _ := by
      apply congrArg C.torusHom
      apply MonoidHom.ext
      intro x
      rw [MonoidHom.comp_apply]
      simp only [χ, ChevalleyData.corootCharRing, ChevalleyData.corootChar, MonoidHom.coe_mk,
        OneHom.coe_mk, map_zpow]
      congr 1
      apply Units.ext
      exact e.commRingCatIsoToRingEquiv.apply_symm_apply (a : k)

/-- The matrix projection `St → GL_r(k)`, where `r = CD.toChevalleyData.n`. -/
def mat : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) →*
    GL (Fin CD.toChevalleyData.n) k :=
  (chevMatrix q M).comp (modelProj q M)

@[simp] theorem mat_rootGenerator (a : q.pinning.rootIndex) (t : k) :
    mat q M (FullSteinbergGroup.rootGenerator _ a t) =
      CD.toChevalleyData.x a ((CD.toChevalleyData.steinbergSign a : ℤ) * t) := by
  rw [mat, MonoidHom.comp_apply, modelProj_rootGenerator, chevMatrix_steinbergX]

theorem mat_torusWord (a : q.pinning.rootIndex) (c : kˣ) :
    mat q M (FullSteinbergGroup.torusWord _ a c) =
      CD.toChevalleyData.torusHom (ChevalleyData.corootChar (P := q.pinning.rootDatum) a c) := by
  rw [mat, MonoidHom.comp_apply, modelProj_torusWord, chevMatrix_corootPt]


/-- The simple Weyl word `w_i(1)` of the full Steinberg group. -/
abbrev simpleWeyl (i : q.pinning.base.support) :
    FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo) :=
  FullSteinbergGroup.weylWord _ (i : q.pinning.rootIndex) 1

/-- The simple Weyl word goes to the Chevalley Weyl element `φ_i(w)`. -/
theorem mat_simpleWeyl (i : q.pinning.base.support) :
    mat q M (simpleWeyl q (CD := CD) i) = CD.toChevalleyData.φ i k sl2Weyl := by
  change mat q M (SteinbergPresentationData.weylWord _ (FullSteinbergGroup.rootGenerator _)
    (i : q.pinning.rootIndex) 1) = _
  rw [SteinbergPresentationData.map_weylWord]
  simp only [SteinbergPresentationData.weylWord, mat_rootGenerator,
    chevalleySteinbergData_opposite]
  rw [ChevalleyData.φ_sl2Weyl_eq, CD.toChevalleyData.steinbergSign_simple,
    CD.toChevalleyData.steinbergSign_opposite_simple, negIndex_apply]
  simp

/-- The integral sign `±1` of the conjugation of `x_β` by `w_i(1)`. -/
theorem exists_mat_simpleWeyl_conj (i : q.pinning.base.support) (β : q.pinning.rootIndex) :
    ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ ∀ t : k,
      mat q M (simpleWeyl q (CD := CD) i * FullSteinbergGroup.rootGenerator _ β t *
        (simpleWeyl q i)⁻¹) =
      mat q M (FullSteinbergGroup.rootGenerator _ (q.pinning.rootDatum.reflectionPerm i β)
        ((c : k) * t)) := by
  obtain ⟨ε, hε, hconj⟩ := CD.toChevalleyData.exists_weyl_conj_x i β
  let sβ : ℤ := CD.toChevalleyData.steinbergSign β
  let sγ : ℤ := CD.toChevalleyData.steinbergSign (q.pinning.rootDatum.reflectionPerm i β)
  have hsβ : sβ = 1 ∨ sβ = -1 := Int.isUnit_iff.mp (Units.isUnit _)
  have hsγ : sγ = 1 ∨ sγ = -1 := Int.isUnit_iff.mp (Units.isUnit _)
  refine ⟨sγ * ε * sβ, ?_, fun t => ?_⟩
  · rcases hsβ with h1 | h1 <;> rcases hsγ with h2 | h2 <;> rcases hε with h3 | h3 <;>
      simp [h1, h2, h3]
  · rw [map_mul, map_mul, map_inv, mat_simpleWeyl, mat_rootGenerator, hconj, mat_rootGenerator]
    congr 1
    have hγ2 : (sγ : k) * sγ = 1 := by
      rcases hsγ with h2 | h2 <;> simp [h2]
    change (ε : k) * ((sβ : k) * t) = (sγ : k) * (((sγ * ε * sβ : ℤ) : k) * t)
    push_cast
    linear_combination (-(ε : k) * sβ * t) * hγ2

/-- Conjugation by a torus word scales the root parameter by the root character. -/
theorem mat_torusWord_conj (a : q.pinning.rootIndex) (c : kˣ) (β : q.pinning.rootIndex)
    (t : k) :
    mat q M (FullSteinbergGroup.torusWord _ a c * FullSteinbergGroup.rootGenerator _ β t *
        (FullSteinbergGroup.torusWord _ a c)⁻¹) =
      mat q M (FullSteinbergGroup.rootGenerator (chevalleySteinbergData CD .atLeastTwo) β
        (((c ^ q.pinning.rootDatum.toLinearMap (q.pinning.rootDatum.root β)
          (q.pinning.rootDatum.coroot a) : kˣ) : k) * t)) := by
  rw [map_mul, map_mul, map_inv, mat_torusWord, mat_rootGenerator, ChevalleyData.torusHom_conj_x,
    mat_rootGenerator]
  congr 1
  simp only [ChevalleyData.corootChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  ring

/-- `π w = 1` exactly when `mat w = 1`. -/
theorem proj_eq_one_iff (g : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)) :
    pinnedFullSteinbergProjection q.pinning M g = 1 ↔ mat q M g = 1 := by
  rw [proj_eq_map, mat, MonoidHom.comp_apply]
  constructor
  · intro h1
    have h2 : modelProj q M g = 1 := by
      apply map_chevalleyIso_injective q M
      rw [h1, map_one]
    rw [h2, map_one]
  · intro h1
    have h2 : modelProj q M g = 1 := (chevMatrix_injective q M) (by rw [h1, map_one])
    rw [h2, map_one]

/-- Two elements with the same matrix have the same image in `C(k)`. -/
theorem proj_eq_of_mat_eq {g g' : FullSteinbergGroup k (chevalleySteinbergData CD .atLeastTwo)}
    (he : mat q M g = mat q M g') :
    pinnedFullSteinbergProjection q.pinning M g = pinnedFullSteinbergProjection q.pinning M g' := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, proj_eq_one_iff, map_mul, map_inv, he,
    mul_inv_cancel]

end Model

end IntegralKernel

end Langlands.Covering.BrylinskiDeligne.LocalSplitCover
