import Langlands.Covering.BrylinskiDeligne.SplitK2CoverUniquenessStatement
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.SteinbergRootGroupWeyl
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneTorusCocycle
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # Uniqueness of the central extension of a split reductive group by `K₂`

This module proves `SteinbergTorusCoverUniqueStatement` (theorem `steinbergTorusCoverUnique`):
two covers `S`, `S'` of `G(k)` by `K₂(k)`, presented by the full Steinberg group `St` of the
simply connected cover `C` and by the bisector cover `E_D` of the torus, are isomorphic by
`s g · t e ↦ s' g · t' e`, where `s`, `t` are `steinbergHom`, `torusHom`.

The key step is that `s g = t e` implies `s' g = t' e`. Call `torusAgreement S S'` the subgroup
of `g ∈ St` with `s g = t e` and `s' g = t' e` for one `e`.

* Simple Weyl conjugation in a cover: for a simple root `β` and a root `γ ≠ ±β`, the images of
  `w_β(1) x_γ(u) w_β(1)⁻¹` and `x_{s_β γ}(c u)` agree, `c` the scalar of the Chevalley model.
  Both have the same image in `C(k)`, so their ratio lies in `K₂(k)`, is central and additive in
  `u`. Over a finite field `K₂(k) = 1`. Over an infinite field the ratio is unchanged under
  `u ↦ γ(τ) u` for a torus point `τ` with `β(τ) = 1 ≠ γ(τ)`, hence trivial.
* The torus words of all roots lie in `torusAgreement`: the simple ones by the defining relation
  `steinbergHom_torusWord`, the others by induction over simple reflections, since conjugation
  by `w_β(1)` maps the image of `E_D` to itself in both covers.
* By Steinberg's presentation (`pinnedFullSteinbergPresentation`) the kernel of `St → C(k)` is the
  normal closure of the torus defects, which therefore lies in `torusAgreement`.
* If `s g = t e`, the image of `g` in `C(k)` lies in the preimage torus, whose points are
  products of simple-coroot points, the images of simple torus words. So `g ∈ torusAgreement`,
  and `t` is injective.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitReductiveCoverAssembly
open SplitCoverSteinbergRootData (ambientRoot)

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

private local instance {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom] {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D}
    {h : IsSimplyConnectedDerivedCover d π} (q : p.DerivedCoverPinning d π h) :
    q.pinning.rootDatum.IsReduced :=
  q.pinning.isReduced

namespace SteinbergTorusCover

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q}

local notation "coverChoice" => p.derivedCoverChoice d π h
local notation "St" => FullSteinbergGroup k (chevalleySteinbergData CD SteinbergRank.atLeastTwo)
local notation "TE" => TorusK2Cover.groupExtension p.isSplitTorus δ.bisector
local notation "xS" => FullSteinbergGroup.rootGenerator (F := k) (chevalleySteinbergData CD SteinbergRank.atLeastTwo)
local notation "wS" => FullSteinbergGroup.weylWord (F := k) (chevalleySteinbergData CD SteinbergRank.atLeastTwo)
local notation "hS" => FullSteinbergGroup.torusWord (F := k) (chevalleySteinbergData CD SteinbergRank.atLeastTwo)

/-! ### Relations in the full Steinberg group -/

theorem rootGenerator_add (α : q.pinning.rootIndex) (s t : k) :
    xS α (s + t) = xS α s * xS α t :=
  ((FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations _).1.1 α s t).symm

theorem weylWord_neg (α : q.pinning.rootIndex) (a : kˣ) : wS α (-a) = (wS α a)⁻¹ :=
  SteinbergPresentationData.weylWord_neg_of_additive _ _
    (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations _).1.1 α a

theorem torusWord_eq (α : q.pinning.rootIndex) (a : kˣ) : hS α a = wS α a * (wS α 1)⁻¹ := by
  rw [← weylWord_neg]
  rfl

/-- The torus word of the opposite root is the inverse torus word, by the rank-one relation
(B′) of the full Steinberg group. -/
theorem torusWord_negIndex (α : q.pinning.rootIndex) (a : kˣ) :
    hS (negIndex q.pinning.rootDatum α) a = (hS α a)⁻¹ := by
  have hw := congrArg (FullSteinbergGroup.ofSteinberg (chevalleySteinbergData CD SteinbergRank.atLeastTwo) .one)
    (SteinbergGroup.torusWord_opposite (F := k)
      ((chevalleySteinbergData CD SteinbergRank.atLeastTwo).withRank .one) rfl α a)
  simpa only [map_inv, FullSteinbergGroup.ofSteinberg_torusWord,
    SteinbergPresentationData.withRank_opposite, chevalleySteinbergData_opposite] using hw

theorem ambientFullSteinbergTorusAction_weylWord (t : rationalPoints p.torus.toGrp)
    (α : q.pinning.rootIndex) (a : kˣ) :
    ambientFullSteinbergTorusAction q (CD := CD) t (wS α a) =
      wS α (p.charEval (ambientRoot q α) t * a) := by
  simp only [ambientFullSteinbergTorusAction, MonoidHom.comp_apply,
    FullSteinbergGroup.characterAction_weylWord, ambientFullTorusRootCharacters_apply]

/-! ### One cover -/

section One

variable {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

theorem inl_comm (b : MilnorK2 k) (x : E) :
    S.extension.inl b * x = x * S.extension.inl b :=
  (Subgroup.mem_center_iff.1 (S.central ⟨b, rfl⟩) x).symm

/-- The image of an element of the kernel of `St → C(k)` lies in `K₂(k)`. -/
theorem exists_inl_of_projection_eq_one {g : St}
    (hg : pinnedFullSteinbergProjection q.pinning M g = 1) :
    ∃ b, S.steinbergHom g = S.extension.inl b := by
  have hk : S.steinbergHom g ∈ S.extension.rightHom.ker := by
    rw [MonoidHom.mem_ker, S.rightHom_steinbergHom, hg, map_one]
  rw [← S.extension.range_inl_eq_ker_rightHom] at hk
  obtain ⟨b, hb⟩ := hk
  exact ⟨b, hb.symm⟩

/-- The map from the bisector cover is injective. -/
theorem torusHom_injective : Function.Injective S.torusHom := by
  rw [injective_iff_map_eq_one]
  intro e he
  have h1 : (TE).rightHom e = 1 := by
    apply torusMap_injective (coverChoice)
    rw [← S.rightHom_torusHom, he, map_one, map_one]
  have hk : e ∈ (TE).rightHom.ker := h1
  rw [← (TE).range_inl_eq_ker_rightHom] at hk
  obtain ⟨b, rfl⟩ := hk
  rw [S.torusHom_inl] at he
  have hb : b = 1 := S.extension.inl_injective (he.trans (map_one _).symm)
  rw [hb, map_one]

/-- Conjugation by the image of the unit Weyl word of a simple root `β` preserves the image of
the bisector cover: `w_β(1) e w_β(1)⁻¹ = e · ẽ_β(β(t)⁻¹)` with `t` the image of `e` in `T(k)`. -/
theorem weylWord_conj_torusHom (β : q.pinning.base.support)
    (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    S.steinbergHom (wS β 1) * S.torusHom e * (S.steinbergHom (wS β 1))⁻¹ =
      S.torusHom (e * δ.torusCorootLift (q.simpleEquiv β)
        (p.charEval (ambientRoot q β) ((TE).rightHom e))⁻¹) := by
  have h1 := S.conj_steinbergHom e⁻¹ (wS β 1)
  rw [map_inv (TE).rightHom, ambientFullSteinbergTorusAction_weylWord, map_inv, map_inv,
    mul_one] at h1
  have h2 := S.steinbergHom_torusWord β (p.charEval (ambientRoot q β) ((TE).rightHom e))⁻¹
  rw [torusWord_eq, map_mul, map_inv, ← h1] at h2
  rw [map_mul, ← h2]
  group

end One


/-! ### A central additive discrepancy invariant under a nontrivial scaling is trivial -/

/-- If two additive maps `A, B : k → E` have central ratio `A u (B u)⁻¹`, and this ratio is
unchanged when `u` is scaled by some `l ≠ 1`, then `A = B`: the ratio is additive in `u`, so it
vanishes on `(l - 1) u`, which runs over all of `k`. -/
theorem eq_of_central_ratio_of_scale {H : Type*} [Group H] {A B : k → H}
    (hA : ∀ u v, A (u + v) = A u * A v) (hB : ∀ u v, B (u + v) = B u * B v)
    (hc : ∀ u, A u * (B u)⁻¹ ∈ Subgroup.center H) {l : k} (hl : l ≠ 1)
    (hs : ∀ u, A (l * u) * (B (l * u))⁻¹ = A u * (B u)⁻¹) (u : k) : A u = B u := by
  have hφ : ∀ u v, A (u + v) * (B (u + v))⁻¹ = A v * (B v)⁻¹ * (A u * (B u)⁻¹) := by
    intro u v
    have hcomm : A u * (A v * (B v)⁻¹) = A v * (B v)⁻¹ * A u :=
      Subgroup.mem_center_iff.1 (hc v) (A u)
    rw [hA, hB, mul_inv_rev]
    calc A u * A v * ((B v)⁻¹ * (B u)⁻¹) = A u * (A v * (B v)⁻¹) * (B u)⁻¹ := by group
      _ = _ := by rw [hcomm]; group
  have h1 : ∀ w, A ((l - 1) * w) * (B ((l - 1) * w))⁻¹ = 1 := by
    intro w
    have h := hφ w ((l - 1) * w)
    rw [show w + (l - 1) * w = l * w by ring, hs] at h
    exact mul_eq_right.1 h.symm
  have hl' : l - 1 ≠ 0 := sub_ne_zero.2 hl
  have h := h1 ((l - 1)⁻¹ * u)
  rw [← mul_assoc, mul_inv_cancel₀ hl', one_mul] at h
  exact mul_inv_eq_one.1 h

/-! ### Two covers -/

section Pair

variable {E : Type v} [Group E] {E' : Type w} [Group E']
  (S : SteinbergTorusCover q M δ E) (S' : SteinbergTorusCover q M δ E')

/-- The elements of the full Steinberg group whose images in both covers are the images of one
element of the bisector cover. -/
def torusAgreement : Subgroup St where
  carrier := {g : St | ∃ e, S.steinbergHom g = S.torusHom e ∧ S'.steinbergHom g = S'.torusHom e}
  one_mem' := ⟨1, by rw [map_one, map_one], by rw [map_one, map_one]⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨e₁, h₁, h₁'⟩ ⟨e₂, h₂, h₂'⟩
    exact ⟨e₁ * e₂, by rw [map_mul, map_mul, h₁, h₂], by rw [map_mul, map_mul, h₁', h₂']⟩
  inv_mem' := by
    rintro g ⟨e, h₁, h₁'⟩
    exact ⟨e⁻¹, by rw [map_inv, map_inv, h₁], by rw [map_inv, map_inv, h₁']⟩

/-- The elements of the full Steinberg group whose images in both covers are the images of one
element of `K₂(k)`. -/
def kernelAgreement : Subgroup St where
  carrier := {g : St | ∃ b, S.steinbergHom g = S.extension.inl b ∧
    S'.steinbergHom g = S'.extension.inl b}
  one_mem' := ⟨1, by rw [map_one, map_one], by rw [map_one, map_one]⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨b₁, h₁, h₁'⟩ ⟨b₂, h₂, h₂'⟩
    exact ⟨b₁ * b₂, by rw [map_mul, map_mul, h₁, h₂], by rw [map_mul, map_mul, h₁', h₂']⟩
  inv_mem' := by
    rintro g ⟨b, h₁, h₁'⟩
    exact ⟨b⁻¹, by rw [map_inv, map_inv, h₁], by rw [map_inv, map_inv, h₁']⟩

theorem kernelAgreement_normal : (kernelAgreement S S').Normal := ⟨by
  rintro g ⟨b, h₁, h₁'⟩ x
  refine ⟨b, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, h₁, ← inl_comm, mul_inv_cancel_right]
  · rw [map_mul, map_mul, map_inv, h₁', ← inl_comm, mul_inv_cancel_right]⟩

theorem kernelAgreement_le : kernelAgreement S S' ≤ torusAgreement S S' := by
  rintro g ⟨b, h₁, h₁'⟩
  exact ⟨(TE).inl b, by rw [h₁, S.torusHom_inl], by rw [h₁', S'.torusHom_inl]⟩

theorem mem_torusAgreement_of_eq {g z : St} (hz : z ∈ torusAgreement S S')
    (h₁ : S.steinbergHom g = S.steinbergHom z) (h₂ : S'.steinbergHom g = S'.steinbergHom z) :
    g ∈ torusAgreement S S' := by
  obtain ⟨e, he, he'⟩ := hz
  exact ⟨e, h₁.trans he, h₂.trans he'⟩

/-- Conjugation by the unit Weyl word of a simple root preserves `torusAgreement`. -/
theorem conj_mem_torusAgreement (β : q.pinning.base.support) {g : St}
    (hg : g ∈ torusAgreement S S') : wS β 1 * g * (wS β 1)⁻¹ ∈ torusAgreement S S' := by
  obtain ⟨e, he, he'⟩ := hg
  exact ⟨_, by rw [map_mul, map_mul, map_inv, he, weylWord_conj_torusHom],
    by rw [map_mul, map_mul, map_inv, he', weylWord_conj_torusHom]⟩

theorem torusWord_simple_mem (β : q.pinning.base.support) (x : kˣ) :
    hS β x ∈ torusAgreement S S' :=
  ⟨_, S.steinbergHom_torusWord β x, S'.steinbergHom_torusWord β x⟩

/-- An element of `torusAgreement` in the kernel of `St → C(k)` lies in `kernelAgreement`. -/
theorem mem_kernelAgreement {g : St} (hg : g ∈ torusAgreement S S')
    (hπ : pinnedFullSteinbergProjection q.pinning M g = 1) : g ∈ kernelAgreement S S' := by
  obtain ⟨e, he, he'⟩ := hg
  have h1 : (TE).rightHom e = 1 := by
    apply torusMap_injective (coverChoice)
    rw [← S.rightHom_torusHom, ← he, S.rightHom_steinbergHom, hπ, map_one, map_one]
  have hk : e ∈ (TE).rightHom.ker := h1
  rw [← (TE).range_inl_eq_ker_rightHom] at hk
  obtain ⟨b, rfl⟩ := hk
  exact ⟨b, by rw [he, S.torusHom_inl], by rw [he', S'.torusHom_inl]⟩

end Pair

/-! ### Simple Weyl conjugation of root generators in one cover -/

section Weyl

local instance : IsAffineHom M.H.X.hom := M.affine

/-- Conjugation by a simple Weyl word of the Chevalley model transports each signed root point
to the signed root point of the reflected root, scaled by `weylScale`. -/
theorem steinbergPoint_simple_conj (j : q.pinning.base.support) (a : kˣ)
    (i : q.pinning.rootIndex) (t : k) :
    M.steinbergW j a * M.steinbergX i t * (M.steinbergW j a)⁻¹ =
      M.steinbergX (q.pinning.rootDatum.reflectionPerm j i)
        ((SteinbergRootGroup.weylScale CD j a i : k) * t) := by
  apply HigherRankSteinberg.pointMatrix_injective CD M
  have hm := SteinbergRootGroup.matrixProjection_simple_conj
    (SteinbergRootGroup.chevRootGroup CD M) j a i t
  simp only [SteinbergRootGroup.matrixProjection, MonoidHom.comp_apply, map_mul, map_inv,
    SteinbergRootGroup.projection_w, SteinbergRootGroup.x,
    SteinbergRootGroup.RootGroup.projection_root] at hm
  simpa only [map_mul, map_inv] using hm

theorem projection_weylWord (α : q.pinning.rootIndex) (a : kˣ) :
    pinnedFullSteinbergProjection q.pinning M (wS α a) =
      rationalPoints.map (q.pinning.chevalleyIso M).groupIso.hom (M.steinbergW α a) := by
  simp only [FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul,
    pinnedFullSteinbergProjection_rootGenerator, pinnedSteinbergRoot,
    ChevalleyData.ChevGroup.steinbergW, chevalleySteinbergData_opposite, Units.val_inv_eq_inv_val]

/-- The projection to `C(k)` of a simple Weyl conjugate of a root generator. -/
theorem projection_simple_conj (j : q.pinning.base.support) (a : kˣ)
    (i : q.pinning.rootIndex) (t : k) :
    pinnedFullSteinbergProjection q.pinning M (wS j a * xS i t * (wS j a)⁻¹) =
      pinnedFullSteinbergProjection q.pinning M
        (xS (q.pinning.rootDatum.reflectionPerm j i)
          ((SteinbergRootGroup.weylScale CD j a i : k) * t)) := by
  rw [map_mul, map_mul, map_inv, projection_weylWord, pinnedFullSteinbergProjection_rootGenerator,
    pinnedFullSteinbergProjection_rootGenerator, pinnedSteinbergRoot, pinnedSteinbergRoot,
    ← map_inv, ← map_mul, ← map_mul, steinbergPoint_simple_conj]

/-- On the image of a point of the torus of the cover, the matched root of `G` takes the value
of the root of the cover. -/
theorem charEval_ambientRoot_map (a : q.pinning.rootIndex)
    (s : rationalPoints q.pinning.torus.toGrp) :
    p.charEval (ambientRoot q a)
        (rationalPoints.map
          (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s) =
      q.pinning.charEval (q.pinning.rootDatum.root a) s := by
  show rationalCharacterEval _ (rationalPoints.map _ s) = rationalCharacterEval _ s
  rw [← rationalCharacterEval_characterRestrict]
  exact congrArg (fun χ => rationalCharacterEval χ s) (q.root_eq a)

/-- Over an infinite field, for a simple root `β` and a root `γ ≠ ±β`, some point of the torus
of the cover is killed by `β` and not by `γ`: the cocharacter `ν = 2γ^∨ - ⟨β, γ^∨⟩β^∨` pairs to
`0` with `β` and to `4 - ⟨γ, β^∨⟩⟨β, γ^∨⟩ ≠ 0` with `γ`, and `ν(x)` works for any `x` with
`x^(4 - ⟨γ, β^∨⟩⟨β, γ^∨⟩) ≠ 1`. The reflected root `s_β γ` then takes the same value as `γ`. -/
theorem exists_torus_scale [Infinite k] (j : q.pinning.base.support) (i : q.pinning.rootIndex)
    (hij : i ≠ j) (hij' : i ≠ negIndex q.pinning.rootDatum j) :
    ∃ s : rationalPoints q.pinning.torus.toGrp,
      q.pinning.charEval (q.pinning.rootDatum.root j) s = 1 ∧
      q.pinning.charEval (q.pinning.rootDatum.root i) s ≠ 1 ∧
      q.pinning.charEval (q.pinning.rootDatum.root (q.pinning.rootDatum.reflectionPerm j i)) s =
        q.pinning.charEval (q.pinning.rootDatum.root i) s := by
  classical
  have : Module.Free ℤ (characterLattice q.pinning.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite q.pinning.isSplitTorus).1
  have hli : LinearIndependent ℤ
      ![q.pinning.rootDatum.root i, q.pinning.rootDatum.root j] := by
    refine RootPairing.IsReduced.linearIndependent _ hij fun h => hij' ?_
    apply q.pinning.rootDatum.root.injective
    rw [h, negIndex_apply, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hcw : q.pinning.rootDatum.coxeterWeight i j ≠ 4 :=
    (q.pinning.rootDatum.linearIndependent_iff_coxeterWeight_ne_four).1 hli
  set m : ℤ := 4 - q.pinning.rootDatum.coxeterWeight i j with hm
  have hm0 : m ≠ 0 := sub_ne_zero.2 (Ne.symm hcw)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset
    (insert (0 : k) (Polynomial.nthRootsFinset m.natAbs (1 : k)))
  have hy0 : y ≠ 0 := fun h => hy (Finset.mem_insert.2 (Or.inl h))
  have hym : y ^ m.natAbs ≠ 1 := fun h => hy (Finset.mem_insert_of_mem
    ((Polynomial.mem_nthRootsFinset (Int.natAbs_pos.2 hm0) (1 : k)).2 h))
  let x : kˣ := Units.mk0 y hy0
  have hxm : x ^ m ≠ 1 := by
    intro h
    apply hym
    have h' := (pow_natAbs_eq_one (a := x) (n := m)).2 h
    simpa [x] using congrArg Units.val h'
  let ν : cocharacterLattice q.pinning.torus := (2 : ℤ) • q.pinning.rootDatum.coroot i -
    q.pinning.rootDatum.pairing j i • q.pinning.rootDatum.coroot j
  have hval : ∀ χ, q.pinning.charEval χ (q.pinning.torusCocharacterPoint ν x) =
      x ^ q.pinning.rootDatum.toLinearMap χ ν := by
    intro χ
    rw [q.pinning.charEval_torusCocharacterPoint, ← q.pinning.isRootDatum.1]
  have hj : q.pinning.rootDatum.toLinearMap (q.pinning.rootDatum.root j) ν = 0 := by
    simp only [ν, map_sub, map_zsmul, RootPairing.root_coroot_eq_pairing,
      RootPairing.pairing_same, smul_eq_mul]
    ring
  have hi : q.pinning.rootDatum.toLinearMap (q.pinning.rootDatum.root i) ν = m := by
    simp only [ν, map_sub, map_zsmul, RootPairing.root_coroot_eq_pairing,
      RootPairing.pairing_same, smul_eq_mul, hm, RootPairing.coxeterWeight]
    ring
  refine ⟨q.pinning.torusCocharacterPoint ν x, ?_, ?_, ?_⟩
  · rw [hval, hj, zpow_zero]
  · rw [hval, hi]
    exact hxm
  · rw [hval, hval, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_root,
      map_sub q.pinning.rootDatum.toLinearMap, map_zsmul q.pinning.rootDatum.toLinearMap,
      LinearMap.sub_apply, LinearMap.smul_apply, hj, smul_zero, sub_zero]

variable {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)

/-- **Simple Weyl conjugation in a cover.** Conjugating a root generator `x_γ(u)` by the unit
Weyl word of a simple root `β`, with `γ ≠ ±β`, gives in the cover the image of the root
generator `x_{s_β γ}(c u)` with the scalar `c` of the Chevalley model. The ratio of the two
sides is central and additive in `u`; over a finite field it is trivial because `K₂` is, and
over an infinite field it is invariant under the scaling `u ↦ γ(t) u` by a torus point `t` with
`β(t) = 1 ≠ γ(t)`, hence trivial. -/
theorem steinbergHom_simple_conj (j : q.pinning.base.support) (i : q.pinning.rootIndex)
    (hij : i ≠ j) (hij' : i ≠ negIndex q.pinning.rootDatum j) (u : k) :
    S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹) =
      S.steinbergHom (xS (q.pinning.rootDatum.reflectionPerm j i)
        ((SteinbergRootGroup.weylScale CD j (1 : kˣ) i : k) * u)) := by
  set i' := q.pinning.rootDatum.reflectionPerm j i with hi'
  set c : k := (SteinbergRootGroup.weylScale CD j (1 : kˣ) i : k) with hc
  have hz : ∀ u, ∃ b, S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹ * (xS i' (c * u))⁻¹) =
      S.extension.inl b := fun u =>
    S.exists_inl_of_projection_eq_one (by
      rw [map_mul _ (wS j 1 * xS i u * (wS j 1)⁻¹), map_inv, projection_simple_conj,
        mul_inv_cancel])
  have hsplit : ∀ u, S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹ * (xS i' (c * u))⁻¹) =
      S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹) * (S.steinbergHom (xS i' (c * u)))⁻¹ :=
    fun u => by rw [map_mul S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹), map_inv]
  rcases finite_or_infinite k with hk | hk
  · obtain ⟨b, hb⟩ := hz u
    rw [MilnorK2.eq_one_of_finite b, map_one, hsplit] at hb
    exact mul_inv_eq_one.1 hb
  · obtain ⟨s, hsj, hsi, hsi'⟩ := exists_torus_scale j i hij hij'
    obtain ⟨e, he⟩ : ∃ e, (TE).rightHom e = rationalPoints.map
        (CommGroupScheme.groupHom (q.torusIso.hom ≫ (coverChoice).scToTorus)) s :=
      (TE).rightHom_surjective _
    have hl1 : (q.pinning.charEval (q.pinning.rootDatum.root i) s : k) ≠ 1 :=
      fun h => hsi (Units.ext h)
    refine eq_of_central_ratio_of_scale
      (A := fun u => S.steinbergHom (wS j 1 * xS i u * (wS j 1)⁻¹))
      (B := fun u => S.steinbergHom (xS i' (c * u))) (fun u v => ?_) (fun u v => ?_)
      (fun u => ?_) hl1 (fun u => ?_) u
    · rw [rootGenerator_add, ← map_mul]
      congr 1
      group
    · rw [mul_add, rootGenerator_add, map_mul]
    · obtain ⟨b, hb⟩ := hz u
      rw [← hsplit, hb]
      exact S.central ⟨b, rfl⟩
    · obtain ⟨b, hb⟩ := hz u
      rw [← hi'] at hsi'
      have hact : ambientFullSteinbergTorusAction q ((TE).rightHom e)
          (wS j 1 * xS i u * (wS j 1)⁻¹ * (xS i' (c * u))⁻¹) =
          wS j 1 * xS i ((q.pinning.charEval (q.pinning.rootDatum.root i) s : k) * u) *
            (wS j 1)⁻¹ *
            (xS i' (c * ((q.pinning.charEval (q.pinning.rootDatum.root i) s : k) * u)))⁻¹ := by
        rw [map_mul, map_mul, map_mul, map_inv, map_inv, ambientFullSteinbergTorusAction_weylWord,
          ambientFullSteinbergTorusAction_rootGenerator,
          ambientFullSteinbergTorusAction_rootGenerator, he, charEval_ambientRoot_map,
          charEval_ambientRoot_map, charEval_ambientRoot_map, hsj, hsi', one_mul,
          mul_left_comm (q.pinning.charEval (q.pinning.rootDatum.root i) s : k) c u]
      have h := S.conj_steinbergHom e (wS j 1 * xS i u * (wS j 1)⁻¹ * (xS i' (c * u))⁻¹)
      rw [hb, ← inl_comm, mul_inv_cancel_right, hact] at h
      rw [← hsplit, ← hsplit, hb]
      exact h.symm

local instance : Module.Finite ℤ (characterLattice q.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite q.pinning.isSplitTorus).2

local instance : Module.Free ℤ (characterLattice q.pinning.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite q.pinning.isSplitTorus).1

/-- Simple Weyl conjugation of Weyl words in a cover: for `γ ≠ ±β`,
`w_β(1) w_γ(a) w_β(1)⁻¹` and `w_{s_β γ}(c a)` have the same image, where `c` is the scalar of
the Chevalley model; the opposite root generator in `w_γ(a)` is transported with `c⁻¹`. -/
theorem steinbergHom_simple_conj_weylWord (j : q.pinning.base.support) (i : q.pinning.rootIndex)
    (hij : i ≠ j) (hij' : i ≠ negIndex q.pinning.rootDatum j) (a : kˣ) :
    S.steinbergHom (wS j 1 * wS i a * (wS j 1)⁻¹) =
      S.steinbergHom (wS (q.pinning.rootDatum.reflectionPerm j i)
        (SteinbergRootGroup.weylScale CD j (1 : kˣ) i * a)) := by
  have hopp : negIndex q.pinning.rootDatum i ≠ j := fun h =>
    hij' (by rw [← h, negIndex_negIndex])
  have hopp' : negIndex q.pinning.rootDatum i ≠ negIndex q.pinning.rootDatum j := fun h =>
    hij ((negIndex q.pinning.rootDatum).injective h)
  have h1 := steinbergHom_simple_conj S j i hij hij' (a : k)
  have h2 := steinbergHom_simple_conj S j (negIndex q.pinning.rootDatum i) hopp hopp'
    (-((a : k))⁻¹)
  rw [HigherRankSteinberg.reflect_opp, SteinbergRootGroup.weylScale_opp (M := M)] at h2
  have hw : ∀ (α : q.pinning.rootIndex) (b : kˣ), wS α b =
      xS α b * xS (negIndex q.pinning.rootDatum α) (-((b : k))⁻¹) * xS α b := fun _ _ => rfl
  have hconj : ∀ x y z : St, wS j 1 * (x * y * z) * (wS j 1)⁻¹ =
      (wS j 1 * x * (wS j 1)⁻¹) * (wS j 1 * y * (wS j 1)⁻¹) * (wS j 1 * z * (wS j 1)⁻¹) := by
    intro x y z
    group
  have hs1 : (SteinbergRootGroup.weylScale CD j (1 : kˣ) i : k) * a =
      ((SteinbergRootGroup.weylScale CD j (1 : kˣ) i * a : kˣ) : k) := (Units.val_mul _ _).symm
  have hs2 : (((SteinbergRootGroup.weylScale CD j (1 : kˣ) i)⁻¹ : kˣ) : k) * -((a : k))⁻¹ =
      -(((SteinbergRootGroup.weylScale CD j (1 : kˣ) i * a : kˣ) : k))⁻¹ := by
    rw [Units.val_mul, mul_inv, Units.val_inv_eq_inv_val]
    ring
  rw [hw i a, hw (q.pinning.rootDatum.reflectionPerm j i), hconj, map_mul, map_mul, h1, h2, hs1,
    hs2, ← map_mul, ← map_mul]

/-- Simple Weyl conjugation of torus words in a cover: for `γ ≠ ±β`,
`w_β(1) h_γ(a) w_β(1)⁻¹` and `h_{s_β γ}(c a) h_{s_β γ}(c)⁻¹` have the same image. -/
theorem steinbergHom_simple_conj_torusWord (j : q.pinning.base.support)
    (i : q.pinning.rootIndex) (hij : i ≠ j) (hij' : i ≠ negIndex q.pinning.rootDatum j)
    (a : kˣ) :
    S.steinbergHom (wS j 1 * hS i a * (wS j 1)⁻¹) =
      S.steinbergHom (hS (q.pinning.rootDatum.reflectionPerm j i)
          (SteinbergRootGroup.weylScale CD j (1 : kˣ) i * a) *
        (hS (q.pinning.rootDatum.reflectionPerm j i)
          (SteinbergRootGroup.weylScale CD j (1 : kˣ) i))⁻¹) := by
  have hconj : ∀ x y : St, wS j 1 * (x * y⁻¹) * (wS j 1)⁻¹ =
      (wS j 1 * x * (wS j 1)⁻¹) * (wS j 1 * y * (wS j 1)⁻¹)⁻¹ := by
    intro x y
    group
  rw [torusWord_eq i a, hconj, map_mul, map_inv, steinbergHom_simple_conj_weylWord S j i hij hij',
    steinbergHom_simple_conj_weylWord S j i hij hij', mul_one, ← map_inv, ← map_mul,
    torusWord_eq, torusWord_eq]
  congr 1
  group

end Weyl

/-! ### Torus words and the kernel lie in `torusAgreement` -/

section Agreement

variable {E : Type v} [Group E] {E' : Type w} [Group E']
  (S : SteinbergTorusCover q M δ E) (S' : SteinbergTorusCover q M δ E')

/-- If all torus words of a root `γ ≠ ±β` lie in `torusAgreement`, so do those of `s_β γ`. -/
theorem torusWord_mem_reflect (j : q.pinning.base.support) (i : q.pinning.rootIndex)
    (hij : i ≠ j) (hij' : i ≠ negIndex q.pinning.rootDatum j)
    (hi : ∀ a, hS i a ∈ torusAgreement S S') (b : kˣ) :
    hS (q.pinning.rootDatum.reflectionPerm j i) b ∈ torusAgreement S S' := by
  have hmem : ∀ x, hS (q.pinning.rootDatum.reflectionPerm j i)
      (SteinbergRootGroup.weylScale CD j (1 : kˣ) i * x) *
      (hS (q.pinning.rootDatum.reflectionPerm j i)
        (SteinbergRootGroup.weylScale CD j (1 : kˣ) i))⁻¹ ∈ torusAgreement S S' := fun x =>
    mem_torusAgreement_of_eq S S' (conj_mem_torusAgreement S S' j (hi x))
      (steinbergHom_simple_conj_torusWord S j i hij hij' x).symm
      (steinbergHom_simple_conj_torusWord S' j i hij hij' x).symm
  have hc : hS (q.pinning.rootDatum.reflectionPerm j i)
      (SteinbergRootGroup.weylScale CD j (1 : kˣ) i) ∈ torusAgreement S S' := by
    have h := hmem (SteinbergRootGroup.weylScale CD j (1 : kˣ) i)⁻¹
    rw [mul_inv_cancel, torusWord_eq, mul_inv_cancel, one_mul] at h
    exact (Subgroup.inv_mem_iff _).1 h
  have h := Subgroup.mul_mem _ (hmem ((SteinbergRootGroup.weylScale CD j (1 : kˣ) i)⁻¹ * b)) hc
  rwa [inv_mul_cancel_right, mul_inv_cancel_left] at h

/-- Every torus word lies in `torusAgreement`, by induction on roots through simple
reflections. -/
theorem torusWord_mem (α : q.pinning.rootIndex) (a : kˣ) : hS α a ∈ torusAgreement S S' := by
  refine q.pinning.base.induction_reflect α
    (p := fun r => ∀ a, hS r a ∈ torusAgreement S S') ?_ ?_ ?_ a
  · intro i hi a
    rw [← negIndex_apply, torusWord_negIndex]
    exact Subgroup.inv_mem _ (hi a)
  · intro i hi a
    exact torusWord_simple_mem S S' ⟨i, hi⟩ a
  · intro i j hi hj a
    by_cases h1 : i = j
    · subst h1
      rw [← negIndex_apply, torusWord_negIndex]
      exact Subgroup.inv_mem _ (hi a)
    by_cases h2 : i = negIndex q.pinning.rootDatum j
    · subst h2
      rw [negIndex_apply, RootPairing.reflectionPerm_self]
      exact torusWord_simple_mem S S' ⟨j, hj⟩ a
    · exact torusWord_mem_reflect S S' ⟨j, hj⟩ i h1 h2 hi a

/-- Given the presentation theorem, the kernel of `St → C(k)` lies in `torusAgreement`: it is
the normal closure of the torus defects, which lie in the normal subgroup `kernelAgreement`. -/
theorem ker_le_torusAgreement (hP : PinnedFullSteinbergPresentationStatement.{u}) :
    (pinnedFullSteinbergProjection q.pinning M).ker ≤ torusAgreement S S' := by
  have hC : IsSimplyConnected C := h.isSimplyConnectedCover.isSimplyConnected
  rw [ker_pinnedFullSteinbergProjection_of_injective q.pinning M (hP k C q.pinning hC M).1]
  refine le_trans ?_ (kernelAgreement_le S S')
  have := kernelAgreement_normal S S'
  refine Subgroup.normalClosure_le_normal ?_
  intro g hg
  simp only [Set.mem_iUnion, Set.mem_singleton_iff] at hg
  obtain ⟨α, c, d, rfl⟩ := hg
  refine mem_kernelAgreement S S' ?_ (pinnedFullSteinbergProjection_torusDefect q.pinning M α c d)
  show hS α c * hS α d * (hS α (c * d))⁻¹ ∈ _
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (torusWord_mem S S' α c) (torusWord_mem S S' α d))
    (Subgroup.inv_mem _ (torusWord_mem S S' α (c * d)))

section Coordinates

local instance : ∀ (α : Sort*), DecidableEq α := Classical.decEq

/-- The torus word of a simple root projects to the simple-coroot point of the preimage
torus. -/
theorem projection_torusWord_simple (i : q.pinning.base.support) (x : kˣ) :
    pinnedFullSteinbergProjection q.pinning M (hS i x) =
      SplitCoverCorootComparison.scInclusion (p := p) (h := h)
        (SplitCoverCorootComparison.scCoroot q i x) := by
  rw [SplitCoverCorootComparison.scInclusion_scCoroot, pinnedFullSteinbergProjection_torusWord]
  simp only [SplitPinning.simpleCorootPoint, MonoidHom.comp_apply, rationalPoints.map_apply,
    MulEquiv.coe_toMonoidHom, SplitPinning.corootHom_hom_hom, Category.assoc]

/-- Every point of the preimage torus in `C(k)` is the projection of an element of
`torusAgreement`: it is a product of simple-coroot points, the projections of torus words. -/
theorem scInclusion_mem_map
    (s : rationalPoints (CommGroupScheme.toGrp
      (AlgebraicFundamentalGroup.Choice.scTorus (coverChoice)))) :
    SplitCoverCorootComparison.scInclusion (p := p) (h := h) s ∈
      (torusAgreement S S').map (pinnedFullSteinbergProjection q.pinning M) := by
  let K : Subgroup (q.pinning.base.support → kˣ) :=
    ((torusAgreement S S').map (pinnedFullSteinbergProjection q.pinning M)).comap
      ((SplitCoverCorootComparison.scInclusion (p := p) (h := h)).comp
        (SplitCoverCorootComparison.coordinates q).symm.toMonoidHom)
  have hK : ∀ f, f ∈ K := by
    intro f
    rw [← Finset.univ_prod_mulSingle f]
    refine Subgroup.prod_mem _ fun i _ => ?_
    show SplitCoverCorootComparison.scInclusion (p := p) (h := h)
      ((SplitCoverCorootComparison.coordinates q).symm (Pi.mulSingle i (f i))) ∈
        (torusAgreement S S').map (pinnedFullSteinbergProjection q.pinning M)
    rw [SplitCoverCorootComparison.coordinates_symm_mulSingle, ← projection_torusWord_simple]
    exact Subgroup.mem_map_of_mem _ (torusWord_mem S S' i _)
  have h1 := Subgroup.mem_comap.1 (hK (SplitCoverCorootComparison.coordinates q s))
  rwa [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] at h1

end Coordinates

omit [IsAffineHom C.X.hom] in
/-- A point of `C(k)` whose image in `G(k)` lies in the image of `T(k)` lies in the preimage
torus. -/
theorem exists_scInclusion_eq {c : rationalPoints C} {t : rationalPoints p.torus.toGrp}
    (hct : derivedMap (coverChoice) c = torusMap (coverChoice) t) :
    ∃ s, SplitCoverCorootComparison.scInclusion (p := p) (h := h) s = c := by
  let hpb := subgroupIntersection_isPullback
    ((coverChoice).covering ≫ (coverChoice).derivedInclusion) (coverChoice).inclusion
  exact ⟨hpb.lift c t hct, hpb.lift_fst _ _ _⟩

/-- Given the presentation theorem, an element of `St` whose image in the first cover is the
image of an element of the bisector cover lies in `torusAgreement`. -/
theorem mem_torusAgreement_of_steinbergHom_eq (hP : PinnedFullSteinbergPresentationStatement.{u})
    {g : St} {e : TorusK2Cover.Extension p.isSplitTorus δ.bisector}
    (hge : S.steinbergHom g = S.torusHom e) : g ∈ torusAgreement S S' := by
  have hct : derivedMap (coverChoice) (pinnedFullSteinbergProjection q.pinning M g) =
      torusMap (coverChoice) ((TE).rightHom e) := by
    rw [← S.rightHom_steinbergHom, ← S.rightHom_torusHom, hge]
  obtain ⟨s, hs⟩ := exists_scInclusion_eq hct
  obtain ⟨w, hw, hwg⟩ := Subgroup.mem_map.1 (scInclusion_mem_map S S' s)
  have hk : g * w⁻¹ ∈ (pinnedFullSteinbergProjection q.pinning M).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hwg, hs, mul_inv_cancel]
  have h := Subgroup.mul_mem _ (ker_le_torusAgreement S S' hP hk) hw
  rwa [inv_mul_cancel_right] at h

/-- Given the presentation theorem, if `s g = t e` in the first cover then `s' g = t' e` in the
second. -/
theorem steinbergHom_eq_torusHom (hP : PinnedFullSteinbergPresentationStatement.{u})
    {g : St} {e : TorusK2Cover.Extension p.isSplitTorus δ.bisector}
    (hge : S.steinbergHom g = S.torusHom e) : S'.steinbergHom g = S'.torusHom e := by
  obtain ⟨e', h1, h2⟩ := mem_torusAgreement_of_steinbergHom_eq S S' hP hge
  have he : e = e' := S.torusHom_injective (hge.symm.trans h1)
  rw [he]
  exact h2

end Agreement

/-! ### The isomorphism -/

section Iso

variable {E : Type v} [Group E] {E' : Type w} [Group E']
  (S : SteinbergTorusCover q M δ E) (S' : SteinbergTorusCover q M δ E')

/-- Two decompositions `s g₁ · t e₁ = s g₂ · t e₂` in the first cover give equal products in
the second. -/
theorem agree (hP : PinnedFullSteinbergPresentationStatement.{u}) {g₁ g₂ : St}
    {e₁ e₂ : TorusK2Cover.Extension p.isSplitTorus δ.bisector}
    (he : S.steinbergHom g₁ * S.torusHom e₁ = S.steinbergHom g₂ * S.torusHom e₂) :
    S'.steinbergHom g₁ * S'.torusHom e₁ = S'.steinbergHom g₂ * S'.torusHom e₂ := by
  have h₁ : S.steinbergHom (g₂⁻¹ * g₁) = S.torusHom (e₂ * e₁⁻¹) := by
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
      eq_mul_inv_iff_mul_eq, he]
  have h₂ := steinbergHom_eq_torusHom S S' hP h₁
  rwa [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc,
    eq_mul_inv_iff_mul_eq] at h₂

/-- The product of two decomposed elements of a cover, decomposed again with the torus
action. -/
theorem mul_decomp (g₁ g₂ : St) (e₁ e₂ : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    S.steinbergHom g₁ * S.torusHom e₁ * (S.steinbergHom g₂ * S.torusHom e₂) =
      S.steinbergHom (g₁ * ambientFullSteinbergTorusAction q ((TE).rightHom e₁) g₂) *
        S.torusHom (e₁ * e₂) := by
  rw [map_mul, map_mul, ← S.conj_steinbergHom]
  group

/-- The map `s g · t e ↦ s' g · t' e` between the two covers. -/
def liftFun (x : E) : E' :=
  S'.steinbergHom (S.generated x).choose * S'.torusHom (S.generated x).choose_spec.choose

theorem liftFun_spec (hP : PinnedFullSteinbergPresentationStatement.{u}) (g : St)
    (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    liftFun S S' (S.steinbergHom g * S.torusHom e) = S'.steinbergHom g * S'.torusHom e :=
  agree S S' hP (S.generated _).choose_spec.choose_spec

/-- The homomorphism `s g · t e ↦ s' g · t' e` between the two covers. -/
def liftHom (hP : PinnedFullSteinbergPresentationStatement.{u}) : E →* E' where
  toFun := liftFun S S'
  map_one' := by simpa only [map_one, mul_one] using liftFun_spec S S' hP 1 1
  map_mul' x y := by
    obtain ⟨g₁, e₁, rfl⟩ := S.generated x
    obtain ⟨g₂, e₂, rfl⟩ := S.generated y
    rw [mul_decomp S, liftFun_spec S S' hP, liftFun_spec S S' hP, liftFun_spec S S' hP,
      mul_decomp S']

theorem liftHom_spec (hP : PinnedFullSteinbergPresentationStatement.{u}) (g : St)
    (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    liftHom S S' hP (S.steinbergHom g * S.torusHom e) = S'.steinbergHom g * S'.torusHom e :=
  liftFun_spec S S' hP g e

theorem liftHom_liftHom (hP : PinnedFullSteinbergPresentationStatement.{u}) (x : E) :
    liftHom S' S hP (liftHom S S' hP x) = x := by
  obtain ⟨g, e, rfl⟩ := S.generated x
  rw [liftHom_spec, liftHom_spec]

/-- The isomorphism `s g · t e ↦ s' g · t' e` between the two covers. -/
def liftEquiv (hP : PinnedFullSteinbergPresentationStatement.{u}) : E ≃* E' :=
  { liftHom S S' hP with
    invFun := liftHom S' S hP
    left_inv := liftHom_liftHom S S' hP
    right_inv := liftHom_liftHom S' S hP }

theorem liftEquiv_steinbergHom (hP : PinnedFullSteinbergPresentationStatement.{u}) (g : St) :
    liftEquiv S S' hP (S.steinbergHom g) = S'.steinbergHom g := by
  show liftHom S S' hP _ = _
  simpa only [map_one, mul_one] using liftHom_spec S S' hP g 1

theorem liftEquiv_torusHom (hP : PinnedFullSteinbergPresentationStatement.{u})
    (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    liftEquiv S S' hP (S.torusHom e) = S'.torusHom e := by
  show liftHom S S' hP _ = _
  simpa only [map_one, one_mul] using liftHom_spec S S' hP 1 e

end Iso

end SteinbergTorusCover

/-- **Uniqueness of the cover**, from the presentation theorem for split simply connected
groups. -/
theorem steinbergTorusCoverUnique_of_presentation
    (hP : PinnedFullSteinbergPresentationStatement.{u}) :
    SteinbergTorusCoverUniqueStatement.{u, v, w} := by
  intro k _ G D C _ _ p d π h q CD M Q δ E _ E' _ S S'
  exact ⟨SteinbergTorusCover.liftEquiv S S' hP, SteinbergTorusCover.liftEquiv_steinbergHom S S' hP,
    SteinbergTorusCover.liftEquiv_torusHom S S' hP⟩

/-- **Uniqueness of the cover** `SteinbergTorusCoverUniqueStatement`: any two covers with the
same `q`, `M` and `δ` are isomorphic compatibly with the maps from the full Steinberg group and
from the bisector cover. -/
theorem steinbergTorusCoverUnique : SteinbergTorusCoverUniqueStatement.{u, v, w} :=
  steinbergTorusCoverUnique_of_presentation pinnedFullSteinbergPresentation

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
