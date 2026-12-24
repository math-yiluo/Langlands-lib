import Langlands.Endoscopy.TransferFactor.WeilTorusTransportStatements
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Geometry.Building.KPApartmentCoefficientChart
import Langlands.GroupScheme.AlgebraicFundamentalGroupWeyl
import Mathlib.LinearAlgebra.RootSystem.Finite.CanonicalBilinear
import Mathlib.LinearAlgebra.RootSystem.WeylGroup

/-! # Roots of `Ĥ` are roots of `Ĝ` with the same coroots, Weil-type group (proof) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Generic
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

namespace RootCorrespondence

section RootForm

variable {J M N : Type*} [Fintype J] [AddCommGroup M] [AddCommGroup N]

/-- The canonical form `RootForm` of a root pairing over `ℤ` is invariant under its Weyl group. -/
theorem rootForm_weylGroup (R : RootPairing J ℤ M N) {w : R.Aut} (hw : w ∈ R.weylGroup)
    (x y : M) : R.RootForm (w.weightEquiv x) (w.weightEquiv y) = R.RootForm x y := by
  induction hw using RootPairing.weylGroup.induction generalizing x y with
  | mem i =>
    rw [RootPairing.Equiv.reflection_weightEquiv]
    exact R.rootForm_reflection_reflection_apply i x y
  | one => rfl
  | mul a b _ _ ha hb =>
    change R.RootForm (RootPairing.Equiv.weightHom R (a * b) x)
      (RootPairing.Equiv.weightHom R (a * b) y) = _
    rw [map_mul, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
    exact (ha _ _).trans (hb x y)

/-- The value `RootForm(α, α)` at a root is nonzero. -/
theorem rootForm_root_self_ne_zero (R : RootPairing J ℤ M N) (a : J) :
    R.RootForm (R.root a) (R.root a) ≠ 0 := by
  rw [R.rootForm_root_self]
  have h : R.pairing a a * R.pairing a a ≤ ∑ k : J, R.pairing a k * R.pairing a k :=
    Finset.single_le_sum (f := fun k => R.pairing a k * R.pairing a k)
      (fun k _ => mul_self_nonneg _) (Finset.mem_univ a)
  rw [R.pairing_same] at h
  omega

/-- If an element `w` of the Weyl group acts on the image of a map `λ : Y → M` by
`w(λ y) = λ y - f(y) α` for a root `α = λ(b)` and a linear form `f` with `f(b) = 2`, then
`f(y) = ⟨λ y, α^∨⟩`: the reflection `w` fixes the hyperplane `ker f` (in the image of `λ`), which
is therefore orthogonal to `α` for the invariant form, hence killed by `α^∨`. -/
theorem pairing_eq_of_weylGroup {Y : Type*} [AddCommGroup Y] (R : RootPairing J ℤ M N)
    {w : R.Aut} (hw : w ∈ R.weylGroup) (a : J) (lam : Y →+ M) (f : Y →+ ℤ) (b : Y)
    (hfb : f b = 2) (hb : lam b = R.root a)
    (hwl : ∀ y, w.weightEquiv (lam y) = lam y - f y • R.root a) (y : Y) :
    R.toLinearMap (lam y) (R.coroot a) = f y := by
  set z : Y := 2 • y - f y • b with hz
  have hfz : f z = 0 := by
    rw [hz, map_sub, map_zsmul, map_nsmul, hfb, smul_eq_mul]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hwz : w.weightEquiv (lam z) = lam z := by
    rw [hwl, hfz, zero_smul, sub_zero]
  have hwa : w.weightEquiv (R.root a) = - R.root a := by
    rw [← hb, hwl, hfb, hb, two_smul]
    abel
  have hB : R.RootForm (lam z) (R.root a) = 0 := by
    have h := rootForm_weylGroup R hw (lam z) (R.root a)
    rw [hwz, hwa, map_neg] at h
    omega
  have hpol := congrArg (fun v => R.toLinearMap (lam z) v) (R.rootForm_self_smul_coroot a)
  simp only [map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at hpol
  have hsym : R.RootForm (R.root a) (lam z) = R.RootForm (lam z) (R.root a) := by
    simp only [RootPairing.rootForm_apply_apply, mul_comm]
  rw [R.toLinearMap_apply_apply_Polarization, hsym, hB, mul_zero] at hpol
  have hz0 : R.toLinearMap (lam z) (R.coroot a) = 0 := by
    rcases mul_eq_zero.mp hpol with h | h
    · exact absurd h (rootForm_root_self_ne_zero R a)
    · exact h
  rw [hz, map_sub, map_nsmul, map_zsmul, hb, map_sub, map_nsmul, map_zsmul,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, R.root_coroot_two,
    smul_eq_mul] at hz0
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hz0
  linarith

end RootForm

section Coreflection

variable {Ix M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The coreflection `y ↦ y - ⟨β_j, y⟩ β_j^∨` of a root pairing over `ℤ`, as an additive map. -/
def coreflectionHom (P : RootPairing Ix ℤ M N) (j : Ix) : N →+ N :=
  (P.coreflection j).toLinearMap.toAddMonoidHom

theorem coreflectionHom_apply (P : RootPairing Ix ℤ M N) (j : Ix) (y : N) :
    coreflectionHom P j y = y - P.toLinearMap (P.root j) y • P.coroot j := by
  change P.coreflection j y = _
  rw [RootPairing.coreflection_apply]

/-- If an additive map `ℓ` carries the coroots of the positive roots of a based root pairing to
coroots, it carries every coroot to a coroot (`β^∨_{-j} = -β^∨_j`). -/
theorem exists_coroot_eq {ιH ιG MH NH MG NG : Type*} [AddCommGroup MH] [AddCommGroup NH]
    [AddCommGroup MG] [AddCommGroup NG] {PH : RootPairing ιH ℤ MH NH}
    {PG : RootPairing ιG ℤ MG NG} (bH : PH.Base) (bG : PG.Base) (ℓ : NH →+ NG)
    (hpos : ∀ i, bH.IsPos i → ∃ i', bG.IsPos i' ∧ ℓ (PH.coroot i) = PG.coroot i') (j : ιH) :
    ∃ i, ℓ (PH.coroot j) = PG.coroot i := by
  let := PH.indexNeg
  rcases RootPairing.Base.IsPos.or_neg (b := bH) j with hj | hj
  · obtain ⟨i, -, hi⟩ := hpos j hj
    exact ⟨i, hi⟩
  · obtain ⟨i', -, hi'⟩ := hpos (-j) hj
    refine ⟨PG.reflectionPerm i' i', ?_⟩
    have h1 : PH.coroot (-j) = -PH.coroot j := PH.coroot_eq_neg_iff.2 rfl
    have h2 : PG.coroot (PG.reflectionPerm i' i') = -PG.coroot i' := PG.coroot_eq_neg_iff.2 rfl
    rw [h2, ← hi', h1, map_neg, neg_neg]

/-- Let `E : R ≅ P_G^∨` identify a root pairing `R` with the flip of `P_G`, let `ℓ` carry the
coroot `β_j^∨` of `P_H` to the coroot `α_i^∨` of `P_G`, and let an element `w` of the Weyl group
of `R` act on the image of `E⁻¹ ∘ ℓ` through the coreflection `s_{β_j^∨}`. Then
`⟨α_i, ℓ y⟩ = ⟨β_j, y⟩` for all `y`. -/
theorem pairing_eq_of_equiv {ιH ιG J MH NH MG NG X Y : Type*} [Fintype J]
    [AddCommGroup MH] [AddCommGroup NH] [AddCommGroup MG] [AddCommGroup NG] [AddCommGroup X]
    [AddCommGroup Y] (PH : RootPairing ιH ℤ MH NH) (PG : RootPairing ιG ℤ MG NG)
    (R : RootPairing J ℤ X Y) (E : RootPairing.Equiv R PG.flip) (ℓ : NH →+ NG) {j : ιH}
    {i : ιG} (hi : ℓ (PH.coroot j) = PG.coroot i) {w : R.Aut} (hw : w ∈ R.weylGroup)
    (hwy : ∀ y, w.weightEquiv (E.weightEquiv.symm (ℓ y)) =
      E.weightEquiv.symm (ℓ (coreflectionHom PH j y)))
    (y : NH) : PG.toLinearMap (PG.root i) (ℓ y) = PH.toLinearMap (PH.root j) y := by
  have hroot : E.weightEquiv (R.root (E.indexEquiv.symm i)) = PG.coroot i := by
    rw [RootPairing.Equiv.weightEquiv_apply, RootPairing.Hom.root_weightMap_apply]
    change PG.flip.root (E.indexEquiv (E.indexEquiv.symm i)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hcoroot : E.coweightEquiv (PG.root i) = R.coroot (E.indexEquiv.symm i) :=
    RootPairing.Hom.coroot_coweightMap_apply R PG.flip i E.toHom
  let lam : NH →+ X := E.weightEquiv.symm.toLinearMap.toAddMonoidHom.comp ℓ
  let f : NH →+ ℤ := (PH.toLinearMap (PH.root j)).toAddMonoidHom
  have hlam : ∀ z, lam z = E.weightEquiv.symm (ℓ z) := fun _ => rfl
  have hb' : E.weightEquiv.symm (PG.coroot i) = R.root (E.indexEquiv.symm i) := by
    rw [LinearEquiv.symm_apply_eq, hroot]
  have hb : lam (PH.coroot j) = R.root (E.indexEquiv.symm i) := by
    rw [hlam, hi, hb']
  have hwl : ∀ z, w.weightEquiv (lam z) = lam z - f z • R.root (E.indexEquiv.symm i) := by
    intro z
    rw [hlam, hwy, coreflectionHom_apply, map_sub, map_zsmul, hi, map_sub, map_zsmul, hb']
    rfl
  have h := pairing_eq_of_weylGroup R hw (E.indexEquiv.symm i) lam f (PH.coroot j)
    (PH.root_coroot_two j) hb hwl y
  rw [← hcoroot, ← RootPairing.Equiv.toLinearMap_weightEquiv, hlam,
    LinearEquiv.apply_symm_apply] at h
  exact h

end Coreflection

section Separation

open Multiplicative

/-- Homomorphisms `Y → ℂ^×` separate the points of `Y` when `Y` is the right factor of a perfect
`ℤ`-pairing. -/
theorem eq_of_forall_units {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (p : X →ₗ[ℤ] Y →ₗ[ℤ] ℤ) [p.IsPerfPair] {y₁ y₂ : Y}
    (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y₁) = t (ofAdd y₂)) : y₁ = y₂ := by
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, p x (y₁ - y₂) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact sub_ne_zero.mpr hne
      ((LinearMap.IsPerfPair.separatingRight (p := p) inferInstance) _ hall)
  have h1 := h ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp
    (p x).toAddMonoidHom.toMultiplicative)
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, zpowersHom_apply] at h1
  have h2 : (Units.mk0 (2 : ℂ) two_ne_zero) ^ (p x (y₁ - y₂)) = 1 := by
    rw [map_sub, zpow_sub, h1, mul_inv_cancel]
  have h3 := congrArg (fun v : ℂˣ => ‖(v : ℂ)‖) h2
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Units.val_one, norm_one,
    Complex.norm_ofNat] at h3
  exact hx ((zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)).mp h3)

end Separation

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type u}
  {P : Cover.SplitPairing F K T I} {b : P.Base} {W : Type u} [Group W] {L : MatrixLGroup W}
  (D : Cover.PinnedDualGroup P b L)

open Multiplicative

omit [Field K] in
private theorem map_comp_apply' {k : Type} [Field k]
    {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

/-- A point normalizing a torus through `σ` conjugates its rational points by `σ`. -/
theorem conj_map_of_isNormalizingPoint {k : Type} [Field k]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {G : GroupScheme (Spec (CommRingCat.of k))}
    {i : S.toGrp ⟶ G} {n : rationalPoints G} {σ : S ≅ S} (hn : IsNormalizingPoint i n σ)
    (τ : rationalPoints S.toGrp) :
    n * rationalPoints.map i τ * n⁻¹ =
      rationalPoints.map i (rationalPoints.map (CommGroupScheme.groupHom σ.hom) τ) := by
  have h := congrArg (fun f => rationalPoints.map f τ) hn
  simp only [map_comp_apply', rationalPoints_map_innerIso] at h
  exact h

/-- The matrix torus point `j(t)` is the matrix of the torus point `torusPoint t`. -/
theorem torusEmbedding_eq (t : Cover.SplitDual F K T) :
    D.torusEmbedding t = D.matrix (rationalPoints.map D.pinning.inclusion (D.torusPoint t)) :=
  rfl

/-- A point normalizing the pinned torus conjugates the matrix torus into itself. -/
theorem exists_conj_torusEmbedding {n : rationalPoints D.group}
    {σ : D.pinning.torus ≅ D.pinning.torus} (hn : IsNormalizingPoint D.pinning.inclusion n σ)
    (t : Cover.SplitDual F K T) :
    ∃ t', D.matrix n * D.torusEmbedding t * (D.matrix n)⁻¹ = D.torusEmbedding t' := by
  obtain ⟨t', ht'⟩ := D.torusPoint_surjective
    (rationalPoints.map (CommGroupScheme.groupHom σ.hom) (D.torusPoint t))
  refine ⟨t', ?_⟩
  rw [torusEmbedding_eq, torusEmbedding_eq, ← map_inv, ← map_mul, ← map_mul,
    conj_map_of_isNormalizingPoint hn, ht']

/-- A point `n` normalizing the pinned torus through `σ` acts on the matrix torus by
`n⁻¹ j(t) n = j(t ∘ f)`, where `f` is the action of `characterAut σ` on `Y` through `datum`. -/
theorem inv_conj_torusEmbedding {n : rationalPoints D.group}
    {σ : D.pinning.torus ≅ D.pinning.torus} (hn : IsNormalizingPoint D.pinning.inclusion n σ)
    (f : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (hf : ∀ χ, D.datum.weightEquiv (characterAut σ χ) = f (D.datum.weightEquiv χ))
    (t : Cover.SplitDual F K T) :
    (D.matrix n)⁻¹ * D.torusEmbedding t * D.matrix n =
      D.torusEmbedding (t.comp f.toMultiplicative) := by
  set τ := rationalPoints.map (CommGroupScheme.groupHom σ.inv) (D.torusPoint t) with hτ
  have hστ : rationalPoints.map (CommGroupScheme.groupHom σ.hom) τ = D.torusPoint t := by
    rw [hτ, rationalPoints.map_apply, rationalPoints.map_apply, ← comp_groupHom_comp,
      Iso.inv_hom_id]
    exact Category.comp_id _
  have hconj := conj_map_of_isNormalizingPoint hn τ
  rw [hστ] at hconj
  have hτ' : τ = D.torusPoint (t.comp f.toMultiplicative) := by
    apply D.pinning.isSplitTorus.eq_of_characterValues_eq
    intro χ
    rw [D.characterValues_torusPoint, hτ, rationalPoints.map_apply,
      ← characterValues_characterAut, D.characterValues_torusPoint]
    simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
    rw [← RootPairing.Equiv.weightEquiv_apply, ← RootPairing.Equiv.weightEquiv_apply, hf]
  rw [torusEmbedding_eq, torusEmbedding_eq, ← hτ', ← map_inv, ← map_mul, ← map_mul, ← hconj]
  group

/-- A point of the pinned dual group whose matrix conjugates the matrix torus into itself, in
both directions, normalizes the pinned torus. -/
theorem mem_normalizerPoints_of_matrix (m : rationalPoints D.group)
    (h₁ : ∀ t, ∃ t', D.matrix m * D.torusEmbedding t * (D.matrix m)⁻¹ = D.torusEmbedding t')
    (h₂ : ∀ t, ∃ t', (D.matrix m)⁻¹ * D.torusEmbedding t * D.matrix m = D.torusEmbedding t') :
    m ∈ normalizerPoints D.pinning.inclusion := by
  refine Langlands.Geometry.Building.mem_normalizerPoints_of_conj D.pinning.isConnectedReductive
    D.pinning.inclusion ⟨D.pinning.isSplitTorus, D.pinning.isMaximalTorus.2.1⟩ m
    (fun τ => ?_) (fun τ => ?_)
  · obtain ⟨t, rfl⟩ := D.torusPoint_surjective τ
    obtain ⟨t', ht'⟩ := h₁ t
    refine ⟨D.torusPoint t', D.matrix_injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact ht'
  · obtain ⟨t, rfl⟩ := D.torusPoint_surjective τ
    obtain ⟨t', ht'⟩ := h₂ t
    refine ⟨D.torusPoint t', D.matrix_injective ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact ht'

/-- If `characterAut σ` is the reflection in the root of the pinned torus corresponding to the
coroot `β_j^∨` of `P`, then through `datum` it acts on cocharacters as the coreflection of `β_j`. -/
theorem weightEquiv_characterAut_of_reflection {j : I}
    {σ : D.pinning.torus ≅ D.pinning.torus}
    (hσ : characterAut σ = D.pinning.rootDatum.reflection (D.datum.indexEquiv.symm j))
    (χ : characterLattice D.pinning.torus) :
    D.datum.weightEquiv (characterAut σ χ) = coreflectionHom P j (D.datum.weightEquiv χ) := by
  rw [hσ, RootPairing.Equiv.weightEquiv_reflection, Equiv.apply_symm_apply,
    ← RootPairing.coreflection_eq_flip_reflection]
  rfl

end Pinned

section Transfer

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {TG TH : CommGroupScheme (Spec (CommRingCat.of F))} {IG IH : Type u}
  {PG : Cover.SplitPairing F K TG IG} {bG : PG.Base}
  {PH : Cover.SplitPairing F K TH IH} {bH : PH.Base}
  {W : Type u} [Group W] {LG : MatrixLGroup W} {grp : Subgroup (ComplexGL LG.n × W)}
  {hgrp : IsConnected ((fun g => (g, (1 : W))) ⁻¹' (grp : Set (ComplexGL LG.n × W)))}
  (Ĝ : Cover.PinnedDualGroup PG bG LG) (Ĥ : Cover.PinnedDualGroup PH bH ⟨LG.n, grp, hgrp⟩)
  (ℓ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH) →+
    cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TG))

open Multiplicative

/-- If `Ĥ ⊆ Ĝ` (`grp ≤ L`), `j_H ∘ ℓ^∨ = j_G` on the dual tori, and the matrix torus of `Ĝ` is
its own centralizer in `Ĝ`, then the matrix torus of `Ĥ` lies in the matrix torus of `Ĝ`. -/
theorem exists_torusEmbedding_eq (hle : grp ≤ LG.group)
    (htorus : ∀ t, Ĥ.torusEmbedding (t.comp ℓ.toMultiplicative) = Ĝ.torusEmbedding t)
    (hcent : ∀ g : ComplexGL LG.n, (g, (1 : W)) ∈ LG.group →
      (∀ t, g * Ĝ.torusEmbedding t = Ĝ.torusEmbedding t * g) → g ∈ Ĝ.torusEmbedding.range)
    (s : Cover.SplitDual F K TH) : ∃ t, Ĥ.torusEmbedding s = Ĝ.torusEmbedding t := by
  have hmem : (Ĥ.torusEmbedding s, (1 : W)) ∈ LG.group :=
    hle (Ĥ.matrix_mem_group (rationalPoints.map Ĥ.pinning.inclusion (Ĥ.torusPoint s)))
  obtain ⟨t, ht⟩ := hcent _ hmem (fun t => by
    rw [← htorus t, ← map_mul, ← map_mul]
    exact congrArg Ĥ.torusEmbedding (MonoidHom.ext fun x => by
      simp only [MonoidHom.mul_apply, mul_comm]))
  exact ⟨t, ht.symm⟩

/-- Under the hypotheses of `exists_torusEmbedding_eq`, a point `n` of `Ĥ` normalizing its
pinned torus through `σ`, whose action on cocharacters is `r`, gives an element `w` of the Weyl
group of `Ĝ` acting on the image of `ℓ` as `r`: its matrix lies in `Ĝ` and normalizes the common
matrix torus. -/
theorem exists_weylGroup_of_normalizingPoint (hle : grp ≤ LG.group)
    (htorus : ∀ t, Ĥ.torusEmbedding (t.comp ℓ.toMultiplicative) = Ĝ.torusEmbedding t)
    (hcent : ∀ g : ComplexGL LG.n, (g, (1 : W)) ∈ LG.group →
      (∀ t, g * Ĝ.torusEmbedding t = Ĝ.torusEmbedding t * g) → g ∈ Ĝ.torusEmbedding.range)
    {n : rationalPoints Ĥ.group} {σ : Ĥ.pinning.torus ≅ Ĥ.pinning.torus}
    (hn : IsNormalizingPoint Ĥ.pinning.inclusion n σ)
    (r : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TH))
    (hr : ∀ χ, Ĥ.datum.weightEquiv (characterAut σ χ) = r (Ĥ.datum.weightEquiv χ)) :
    ∃ w ∈ Ĝ.pinning.rootDatum.weylGroup, ∀ y,
      w.weightEquiv (Ĝ.datum.weightEquiv.symm (ℓ y)) = Ĝ.datum.weightEquiv.symm (ℓ (r y)) := by
  have hN : Ĥ.matrix n ∈ LG.dual := hle (Ĥ.matrix_mem_group n)
  rw [Ĝ.dual_eq] at hN
  obtain ⟨m, hm⟩ := hN
  have hm' : Ĝ.matrix m = Ĥ.matrix n := hm
  have hHinv := inv_conj_torusEmbedding Ĥ hn r hr
  have hrange := exists_torusEmbedding_eq Ĝ Ĥ ℓ hle htorus hcent
  have hmem : m ∈ normalizerPoints Ĝ.pinning.inclusion := by
    refine mem_normalizerPoints_of_matrix Ĝ m (fun t => ?_) (fun t => ?_)
    · obtain ⟨s', hs'⟩ := exists_conj_torusEmbedding Ĥ hn (t.comp ℓ.toMultiplicative)
      obtain ⟨t', ht'⟩ := hrange s'
      exact ⟨t', by rw [hm', ← htorus, hs', ht']⟩
    · obtain ⟨t', ht'⟩ := hrange ((t.comp ℓ.toMultiplicative).comp r.toMultiplicative)
      exact ⟨t', by rw [hm', ← htorus, hHinv, ht']⟩
  obtain ⟨σ', hσ'⟩ := (mem_normalizerPoints _).1 hmem
  obtain ⟨w, hw, hwχ⟩ := AlgebraicFundamentalGroup.IsNormalizingPoint.exists_weylGroup Ĝ.pinning.isConnectedReductive
    Ĝ.pinning.isSplitTorus Ĝ.pinning.isMaximalTorus Ĝ.pinning.isRootDatum hσ'
  set e := Ĝ.datum.weightEquiv with he
  let fG : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TG) →+
      cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TG) :=
    ((e.symm.trans w.weightEquiv).trans e).toLinearMap.toAddMonoidHom
  have hfG' : ∀ z, fG z = e (w.weightEquiv (e.symm z)) := fun _ => rfl
  have hfG : ∀ χ, e (characterAut σ' χ) = fG (e χ) := by
    intro χ
    rw [hfG', LinearEquiv.symm_apply_apply, hwχ, characterAut_apply]
  have hGinv := inv_conj_torusEmbedding Ĝ hσ' fG hfG
  refine ⟨w, hw, fun y => ?_⟩
  have key : ∀ t : Multiplicative
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj TG)) →* ℂˣ,
      t (ofAdd (fG (ℓ y))) = t (ofAdd (ℓ (r y))) := by
    intro t
    have h1 := hGinv t
    rw [hm', ← htorus, hHinv, ← htorus] at h1
    have h2 := congrArg (fun s : Cover.SplitDual F K TH => s (ofAdd y))
      (Ĥ.torusEmbedding_injective h1)
    simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd]
      at h2
    exact h2.symm
  have hy := eq_of_forall_units PG.toLinearMap key
  rw [← hy, hfG', LinearEquiv.symm_apply_apply]

end Transfer

end RootCorrespondence

/-- LS §1.2–1.3 for data satisfying `Weil.IsQuasiSplitTransferData`: `ℓ` carries every coroot
`β_j^∨` of the pinning of `H` to a coroot `α_i^∨` of the pinning of `G`, with
`⟨α_i, ℓ y⟩ = ⟨β_j, y⟩` for all cocharacters `y`. -/
theorem endoscopicRootCorrespondenceViaRootForm : EndoscopicRootCorrespondenceStatement.{u} := by
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH hdata j
  obtain ⟨jG, x₀, Ĝ, -, hjG, -, hsplitG, hcompat⟩ := hdata.dualG
  obtain ⟨xH, hH, Ĥ, -, hjH, -, hsplitH⟩ := hdata.dualH
  subst hjG hjH
  obtain ⟨i, hi⟩ := RootCorrespondence.exists_coroot_eq _ _ ℓ hcompat.positive j
  refine ⟨i, hi, fun y => ?_⟩
  obtain ⟨n, σ, hn, hσ⟩ := Ĥ.pinning.isRootDatum.2.2 (Ĥ.datum.indexEquiv.symm j)
  obtain ⟨w, hw, hwy⟩ := RootCorrespondence.exists_weylGroup_of_normalizingPoint Ĝ Ĥ ℓ D.le
    hcompat.torus hsplitG.1.centralizer_le hn _
    (RootCorrespondence.weightEquiv_characterAut_of_reflection Ĥ hσ)
  have := Fintype.ofFinite Ĝ.pinning.rootIndex
  exact RootCorrespondence.pairing_eq_of_equiv _ _ _ Ĝ.datum ℓ hi hw hwy y

end Langlands.Endoscopy.TransferFactor.Weil
