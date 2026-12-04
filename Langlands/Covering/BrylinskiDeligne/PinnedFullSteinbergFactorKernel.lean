import Langlands.Covering.BrylinskiDeligne.FactorSteinbergRootComparison
import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefectComparison
import Langlands.GroupTheory.CentralExtensionKernelTransfer
import Langlands.GroupScheme.SimplyConnected.RootFactorGalois

/-!
# Kernel homomorphisms of the full pinned Steinberg group from its almost-simple factors

Let `p` be a split pinning of a group `G` over a field `k`, `M` a Chevalley model of `p`, and
`πF` the projection from the full Steinberg group to the rational points of `G`. Assume that
`πF` is a universal central extension. For a homomorphism `f : G ⟶ H` to a group with a pinning
`q`, a Chevalley model `M₁` of `q` whose Steinberg projection `π₁` is a universal central
extension, and a homomorphism `φ₁` from the kernel of `π₁` to Milnor `K₂`, the module
`Langlands.GroupTheory.CentralExtensionKernelTransfer` gives a homomorphism `kernelHom` from the
kernel of `πF` to Milnor `K₂`. This module computes its values on the torus defects
`d_a(s, t) = h_a(s) h_a(t) h_a(st)⁻¹`. Write `d'_b(x, y)` for the torus defects of the Steinberg
group of `q`, the elements of the kernel of `π₁` on which `φ₁` is evaluated.

* `lift_torusDefect`: if `f` carries the coroots of `a` and `-a` to those of `b` and `-b`, and
  the root points of `a` and `-a` to those of `b` and `-b` with reciprocal scalars `c` and
  `c⁻¹`, then the lift of `d_a(s, t)` is the image of
  `d'_b(s, c)⁻¹ d'_b(t, c)⁻¹ d'_b(s, t) d'_b(st, c)`. For a general `φ₁` the value of `kernelHom`
  at `d_a(s, t)` therefore differs from the value of `φ₁` at `d'_b(s, t)` by the value of `φ₁` at
  the three correction defects.
* `kernelHom_fullDefect`: under the same hypotheses, if moreover `φ₁` sends `d'_b(x, y)` to
  `{x, y}^n` for all units `x, y`, then `kernelHom` sends `d_a(s, t)` to `{s, t}^n`; the
  correction factors cancel by bimultiplicativity of the Milnor symbol.
* `kernelHom_fullDefect_eq_one`: if `f` kills the root points of `a` and `-a`, the value is `1`.
* `kernelHom_fullDefect_factor` and `kernelHom_fullDefect_other_factor`: the two cases for the
  projection of a simply connected group to one of its almost-simple factors, with the induced
  pinning on the factor; the first again assumes the normalization `φ₁ (d'_b(x, y)) = {x, y}^n`.

For a unit `v` with `v² ≠ 1`, root generators are commutators of torus words with root
generators, `x_a(z) = ⁅h_a(v), x_a((v² - 1)⁻¹ z)⁆` (`rootGenerator_eq_commutator`, following
Steinberg, *Lectures on Chevalley Groups*, Chapter 7, proof of Theorem 10, step (3)), so their
lifts are determined by the projection. The results above that compute lifts assume such a unit.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj commutatorElement
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : p.rootDatum.IsReduced := p.isReduced
local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

variable {L : ChevalleyLieData p.rootDatum p.base} (M : L.toChevalleyData.ChevGroup k)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

local notation "SF" => chevalleySteinbergData L SteinbergRank.atLeastTwo
local notation "πF" => pinnedFullSteinbergProjection p M
local notation "XF" => FullSteinbergGroup.rootGenerator (F := k) SF
local notation "HF" => FullSteinbergGroup.torusWord (F := k) SF

/-- A torus word of the full Steinberg group goes to the coroot point of the pinned torus. -/
theorem projection_torusWord (α : p.rootIndex) (a : kˣ) :
    πF (HF α a) =
      rationalPoints.map p.inclusion (p.torusCocharacterPoint (p.rootDatum.coroot α) a) := by
  rw [pinnedFullSteinbergProjection_torusWord, p.corootHom_hom_hom, ← Category.assoc]
  rfl

/-- The root character `β` takes the value `a ^ ⟨β, α^∨⟩` at the coroot point `α^∨(a)`. -/
theorem coroot_character (α β : p.rootIndex) (a : kˣ) :
    (pinnedTorusRootCharacters p (D := L) .atLeastTwo
      (p.torusCocharacterPoint (p.rootDatum.coroot α) a) : p.rootIndex → kˣ) β =
        a ^ p.rootDatum.pairing β α := by
  rw [pinnedTorusRootCharacters_apply]
  change p.charEval (p.rootDatum.root β) (p.torusCocharacterPoint (p.rootDatum.coroot α) a) = _
  rw [p.charEval_torusCocharacterPoint, ← p.isRootDatum.1, p.rootDatum.root_coroot_eq_pairing]

section Conjugation

variable {p M} (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M))
include h

/-- Conjugation by a torus word of the full Steinberg group is the action of its coroot point,
when the projection is a universal central extension. -/
theorem conj_torusWord (α : p.rootIndex) (a : kˣ) :
    MulAut.conj (HF α a) =
      pinnedFullSteinbergTorusAction p (D := L)
        (p.torusCocharacterPoint (p.rootDatum.coroot α) a) := by
  let t := p.torusCocharacterPoint (p.rootDatum.coroot α) a
  have hlift := h.liftAut_unique (MulAut.conj (rationalPoints.map p.inclusion t))
    (MulAut.conj (HF α a)) (fun e => by
      simp only [MulAut.conj_apply, map_mul, map_inv, projection_torusWord, t])
  exact hlift.trans (pinnedFullSteinbergTorusAction_eq_liftAut p M h t).symm

/-- Conjugation by the torus word `h_α(a)` scales the root generator `x_β(z)` by
`a ^ ⟨β, α^∨⟩`. -/
theorem conj_torusWord_rootGenerator (α β : p.rootIndex) (a : kˣ) (z : k) :
    MulAut.conj (HF α a) (XF β z) =
      XF β (((a ^ p.rootDatum.pairing β α : kˣ) : k) * z) := by
  rw [conj_torusWord h]
  change FullSteinbergGroup.characterAction SF
    (pinnedTorusRootCharacters p .atLeastTwo (p.torusCocharacterPoint (p.rootDatum.coroot α) a))
      (XF β z) = _
  rw [FullSteinbergGroup.characterAction_rootGenerator, coroot_character]

/-- A root generator of the full Steinberg group is the commutator of a torus word at a unit
`v` with `v² ≠ 1` and a root generator of the same root. -/
theorem rootGenerator_eq_commutator (α : p.rootIndex) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (z : k) :
    XF α z = ⁅HF α v, XF α (((v : k) ^ 2 - 1)⁻¹ * z)⁆ := by
  have hs (y : k) : ⁅HF α v, XF α y⁆ = XF α (((v : k) ^ 2 - 1) * y) := by
    change MulAut.conj (HF α v) (XF α y) * (XF α y)⁻¹ = _
    rw [conj_torusWord_rootGenerator h, p.rootDatum.pairing_same, zpow_ofNat,
      Units.val_pow_eq_pow_val]
    apply mul_inv_eq_iff_eq_mul.mpr
    rw [(FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations SF).1.1 α,
      sub_mul, one_mul, sub_add_cancel]
  rw [hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hv), one_mul]

end Conjugation

/-- A torus defect of the full Steinberg group as an element of the kernel of the projection. -/
def fullDefect (α : p.rootIndex) (a b : kˣ) : (πF).ker :=
  ⟨FullSteinbergGroup.torusDefect SF α a b,
    (pinnedFullSteinbergProjection p M).mem_ker.2 (pinnedFullSteinbergProjection_torusDefect p M α a b)⟩

section Factor

variable (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) {i : D.Index}
  (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {R : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hR : IsRootDatumOf F.subgroupHom R) [Finite K] [R.IsReduced]

local instance factorAffine : IsAffineHom (D.factor i).X.hom :=
  (D.isSimplyConnected i).isSemisimple.isConnectedReductive.isAffineHom

local notation "idx" =>
  F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hR

local notation "pᵢ" => F.inducedPinning D hG p hR

local instance : (pᵢ).rootDatum.IsReduced := (pᵢ).isReduced

/-- The coroot of a factor root, followed by the projection to the factor, is the coroot of the
same root for the induced pinning of the factor. -/
theorem corootHom_comp_projection (b : K) :
    p.corootHom (idx b) ≫ D.projection i = (pᵢ).corootHom b := by
  rw [SplitPinning.corootHom, Category.assoc, ← F.projection_comp, ← Category.assoc,
    SplitPinning.corootHom]
  change _ = CommGroupScheme.groupHom (R.coroot b) ≫ F.subgroupHom
  rw [← F.coroot_projection D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hR b]
  rfl

end Factor

section Transfer

variable {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] (q : SplitPinning H)

local instance : q.rootDatum.IsReduced := q.isReduced

variable {L₁ : ChevalleyLieData q.rootDatum q.base} (M₁ : L₁.toChevalleyData.ChevGroup k)
  (r : SteinbergRank) (f : G ⟶ H)

local notation "S₁" => chevalleySteinbergData L₁ r
local notation "π₁" => pinnedSteinbergProjection q M₁ r
local notation "X₁" => SteinbergGroup.rootGenerator (F := k) S₁
local notation "H₁" => SteinbergGroup.torusWord (F := k) S₁

/-- If a homomorphism carries the coroot of `a` to the coroot of `b`, it carries the torus word
of `a` in the full Steinberg group to the image of the torus word of `b`. -/
theorem projection_torusWord_of_corootHom {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b) (v : kˣ) :
    π₁ (H₁ b v) = rationalPoints.map f (πF (HF a v)) := by
  rw [pinnedSteinbergProjection_torusWord, pinnedFullSteinbergProjection_torusWord,
    rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hco]

variable {p M q M₁ r f} (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M))
  (h₁ : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection q M₁ r))
  (φ₁ : (pinnedSteinbergProjection q M₁ r).ker →* MilnorK2 k)

local notation "liftᵢ" => CentralExtensionKernelTransfer.lift h₁.isCentralExtension φ₁
  (rationalPoints.map f) h
local notation "jᵢ" => CentralExtensionKernelTransfer.pushoutFromOld h₁.isCentralExtension φ₁

/-- The lift of a root generator, for a root whose root points and coroot are carried to those
of a root of the target with the parameter scaled by `c`, is the image of the target's root
generator at the scaled parameter. -/
theorem lift_rootGenerator {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b) {c : k}
    (hc : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) =
      pinnedSteinbergRoot q M₁ b (c * t))
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (z : k) :
    liftᵢ (XF a z) = jᵢ (X₁ b (c * z)) := by
  rw [rootGenerator_eq_commutator h a v hv z,
    PinnedSteinbergDefect.rootGenerator_eq_commutator q M₁ r h₁ b v hv (c * z) (H₁ b v)
      (X₁ b (c * (((v : k) ^ 2 - 1)⁻¹ * z))) rfl (by rw [mul_left_comm c])]
  apply CentralExtensionKernelTransfer.lift_commutator
  · exact projection_torusWord_of_corootHom p M q M₁ r f hco v
  · rw [pinnedSteinbergProjection_rootGenerator, pinnedFullSteinbergProjection_rootGenerator, hc]

/-- The lift of a Weyl word of the full Steinberg group, for a root carried with reciprocal
scalars on the two opposite root lines. -/
theorem lift_weylWord {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b)
    (hco' : p.corootHom (negIndex p.rootDatum a) ≫ f = q.corootHom (negIndex q.rootDatum b))
    {c : kˣ}
    (hc : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) =
      pinnedSteinbergRoot q M₁ b (c * t))
    (hc' : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M (negIndex p.rootDatum a) t) =
      pinnedSteinbergRoot q M₁ (negIndex q.rootDatum b) ((c⁻¹ : kˣ) * t))
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (t : kˣ) :
    liftᵢ ((SF).weylWord (FullSteinbergGroup.rootGenerator SF) a t) =
      jᵢ ((S₁).weylWord (SteinbergGroup.rootGenerator S₁) b (c * t)) := by
  simp only [SteinbergPresentationData.weylWord, map_mul, chevalleySteinbergData_opposite]
  rw [lift_rootGenerator h h₁ φ₁ hco hc v hv, lift_rootGenerator h h₁ φ₁ hco' hc' v hv]
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, mul_inv, mul_neg]

/-- The lift of a torus word of the full Steinberg group: `h_a(t) ↦ h_b(ct) h_b(c)⁻¹`. -/
theorem lift_torusWord {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b)
    (hco' : p.corootHom (negIndex p.rootDatum a) ≫ f = q.corootHom (negIndex q.rootDatum b))
    {c : kˣ}
    (hc : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) =
      pinnedSteinbergRoot q M₁ b (c * t))
    (hc' : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M (negIndex p.rootDatum a) t) =
      pinnedSteinbergRoot q M₁ (negIndex q.rootDatum b) ((c⁻¹ : kˣ) * t))
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (t : kˣ) :
    liftᵢ (HF a t) = jᵢ (H₁ b (c * t) * (H₁ b c)⁻¹) := by
  rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.torusWord, map_mul,
    lift_weylWord h h₁ φ₁ hco hco' hc hc' v hv, lift_weylWord h h₁ φ₁ hco hco' hc hc' v hv,
    ← map_mul, mul_neg_one]
  congr 1
  exact SteinbergPresentationData.weylWord_mul_weylWord_neg_eq_torusWord
    (SteinbergGroup.rootGenerator_satisfiesSteinbergRelations S₁).1 b (c * t) c

/-- The lift of a torus defect of the full Steinberg group, for a root carried with reciprocal
scalars on the two opposite root lines, is the image of a product of torus defects of the target:
`d_a(s, t) ↦ d_b(s, c)⁻¹ d_b(t, c)⁻¹ d_b(s, t) d_b(st, c)`. -/
theorem lift_torusDefect {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b)
    (hco' : p.corootHom (negIndex p.rootDatum a) ≫ f = q.corootHom (negIndex q.rootDatum b))
    {c : kˣ}
    (hc : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) =
      pinnedSteinbergRoot q M₁ b (c * t))
    (hc' : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M (negIndex p.rootDatum a) t) =
      pinnedSteinbergRoot q M₁ (negIndex q.rootDatum b) ((c⁻¹ : kˣ) * t))
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (s t : kˣ) :
    liftᵢ (FullSteinbergGroup.torusDefect SF a s t) =
      jᵢ ((((PinnedSteinbergDefect.defect q M₁ r b s c)⁻¹ *
          (PinnedSteinbergDefect.defect q M₁ r b t c)⁻¹) *
        PinnedSteinbergDefect.defect q M₁ r b s t *
          PinnedSteinbergDefect.defect q M₁ r b (s * t) c :
            (pinnedSteinbergProjection q M₁ r).ker) : SteinbergGroup k S₁) := by
  let d := PinnedSteinbergDefect.defect q M₁ r b
  rw [FullSteinbergGroup.torusDefect, SteinbergPresentationData.torusDefectWord, map_mul,
    map_mul, map_inv, lift_torusWord h h₁ φ₁ hco hco' hc hc' v hv s,
    lift_torusWord h h₁ φ₁ hco hco' hc hc' v hv t,
    lift_torusWord h h₁ φ₁ hco hco' hc hc' v hv (s * t), ← map_inv, ← map_mul, ← map_mul]
  congr 1
  have hH (x : kˣ) : H₁ b (c * x) * (H₁ b c)⁻¹ = ((d x c)⁻¹ : (π₁).ker).val * H₁ b x := by
    rw [mul_comm c x]
    change _ = (H₁ b x * H₁ b c * (H₁ b (x * c))⁻¹)⁻¹ * H₁ b x
    group
  rw [hH, hH, hH]
  change (((d s c).val)⁻¹ * H₁ b s) * (((d t c).val)⁻¹ * H₁ b t) *
      (((d (s * t) c).val)⁻¹ * H₁ b (s * t))⁻¹ =
    (((d s c).val)⁻¹ * ((d t c).val)⁻¹) * (H₁ b s * H₁ b t * (H₁ b (s * t))⁻¹) *
      (d (s * t) c).val
  have hcomm := Subgroup.mem_center_iff.mp
    ((Subgroup.center _).inv_mem (h₁.isCentralExtension.2 (d t c).property)) (H₁ b s)
  rw [mul_assoc ((d s c).val)⁻¹, ← mul_assoc (H₁ b s), hcomm]
  group

/-- The kernel homomorphism obtained from the target takes the value `{s, t} ^ n` on the torus
defect `d_a(s, t)`, when `φ₁` takes this value on the torus defects of `b`. -/
theorem kernelHom_fullDefect {a : p.rootIndex} {b : q.rootIndex}
    (hco : p.corootHom a ≫ f = q.corootHom b)
    (hco' : p.corootHom (negIndex p.rootDatum a) ≫ f = q.corootHom (negIndex q.rootDatum b))
    {c : kˣ}
    (hc : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) =
      pinnedSteinbergRoot q M₁ b (c * t))
    (hc' : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M (negIndex p.rootDatum a) t) =
      pinnedSteinbergRoot q M₁ (negIndex q.rootDatum b) ((c⁻¹ : kˣ) * t))
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (n : ℤ)
    (hφ : ∀ x y : kˣ, φ₁ (PinnedSteinbergDefect.defect q M₁ r b x y) =
      MilnorK2.symbol k x y ^ n)
    (s t : kˣ) :
    CentralExtensionKernelTransfer.kernelHom h₁.isCentralExtension φ₁ (rationalPoints.map f) h
      (fullDefect p M a s t) = MilnorK2.symbol k s t ^ n := by
  rw [CentralExtensionKernelTransfer.kernelHom_eq_of_lift_eq _ _ _ _ _ _
    (lift_torusDefect h h₁ φ₁ hco hco' hc hc' v hv s t)]
  simp only [map_mul, map_inv, hφ]
  let σ := MilnorK2.symbol k
  change ((σ s c ^ n)⁻¹ * (σ t c ^ n)⁻¹) * σ s t ^ n * σ (s * t) c ^ n = σ s t ^ n
  rw [σ.map_mul_left, mul_zpow, mul_right_comm, ← _root_.mul_inv, _root_.inv_mul_cancel,
    _root_.one_mul]

/-- A root generator whose root points are killed by the homomorphism lifts to the identity. -/
theorem lift_rootGenerator_eq_one {a : p.rootIndex}
    (hone : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) = 1)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (z : k) : liftᵢ (XF a z) = 1 := by
  rw [rootGenerator_eq_commutator h a v hv z, map_commutatorElement]
  have hker : CentralExtensionKernelTransfer.pushoutProj h₁.isCentralExtension φ₁
      (liftᵢ (XF a (((v : k) ^ 2 - 1)⁻¹ * z))) = 1 := by
    rw [CentralExtensionKernelTransfer.pushoutProj_lift,
      pinnedFullSteinbergProjection_rootGenerator, hone]
  obtain ⟨x, hx⟩ := CentralExtensionKernelTransfer.exists_eq_pushoutInl _ _ hker
  rw [← hx, commutatorElement_eq_one_iff_commute]
  exact Subgroup.mem_center_iff.mp
    (CentralExtensionKernelTransfer.pushoutInl_mem_center _ _ x) _

/-- The kernel homomorphism obtained from the target vanishes on the torus defects of a root
whose two opposite root lines are killed by the homomorphism. -/
theorem kernelHom_fullDefect_eq_one {a : p.rootIndex}
    (hone : ∀ t : k, rationalPoints.map f (pinnedSteinbergRoot p M a t) = 1)
    (hone' : ∀ t : k,
      rationalPoints.map f (pinnedSteinbergRoot p M (negIndex p.rootDatum a) t) = 1)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (s t : kˣ) :
    CentralExtensionKernelTransfer.kernelHom h₁.isCentralExtension φ₁ (rationalPoints.map f) h
      (fullDefect p M a s t) = 1 := by
  have hX := lift_rootGenerator_eq_one h h₁ φ₁ hone v hv
  have hY := lift_rootGenerator_eq_one h h₁ φ₁ hone' v hv
  have hW (u : kˣ) : liftᵢ ((SF).weylWord (FullSteinbergGroup.rootGenerator SF) a u) = 1 := by
    simp only [SteinbergPresentationData.weylWord, map_mul, chevalleySteinbergData_opposite, hX,
      hY, mul_one]
  have hH (u : kˣ) : liftᵢ (HF a u) = 1 := by
    rw [FullSteinbergGroup.torusWord, SteinbergPresentationData.torusWord, map_mul, hW, hW,
      mul_one]
  have hz := CentralExtensionKernelTransfer.kernelHom_eq_of_lift_eq h₁.isCentralExtension φ₁
    (rationalPoints.map f) h (fullDefect p M a s t) 1 (by
      change liftᵢ (FullSteinbergGroup.torusDefect SF a s t) = _
      rw [FullSteinbergGroup.torusDefect, SteinbergPresentationData.torusDefectWord, map_mul,
        map_mul, map_inv, hH, hH, hH]
      simp)
  rw [hz, map_one]

end Transfer

section FactorKernel

variable (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) {i : D.Index}
  (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {R : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hR : IsRootDatumOf F.subgroupHom R) [Finite K] [R.IsReduced]

local instance factorAffine' : IsAffineHom (D.factor i).X.hom :=
  (D.isSimplyConnected i).isSemisimple.isConnectedReductive.isAffineHom

local instance : (F.inducedPinning D hG p hR).rootDatum.IsReduced :=
  (F.inducedPinning D hG p hR).isReduced

/-- The kernel homomorphism obtained from an almost-simple factor takes the value `{s, t} ^ n`
on the torus defects of a root of that factor, when the factor's kernel homomorphism takes
this value on the torus defects of the same root. -/
theorem kernelHom_fullDefect_factor
    {L₁ : ChevalleyLieData (F.inducedPinning D hG p hR).rootDatum
      (F.inducedPinning D hG p hR).base}
    (M₁ : L₁.toChevalleyData.ChevGroup k) (r : SteinbergRank)
    (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M))
    (h₁ : IsUniversalCentralExtension.{u}
      (pinnedSteinbergProjection (F.inducedPinning D hG p hR) M₁ r))
    (φ₁ : (pinnedSteinbergProjection (F.inducedPinning D hG p hR) M₁ r).ker →* MilnorK2 k)
    (b : K) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (n : ℤ)
    (hφ : ∀ x y : kˣ,
      φ₁ (PinnedSteinbergDefect.defect (F.inducedPinning D hG p hR) M₁ r b x y) =
        MilnorK2.symbol k x y ^ n)
    (s t : kˣ) :
    CentralExtensionKernelTransfer.kernelHom h₁.isCentralExtension φ₁
        (rationalPoints.map (D.projection i)) h
        (fullDefect p M
          (F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hR b) s t) =
      MilnorK2.symbol k s t ^ n := by
  obtain ⟨c, hc0, hc⟩ :=
    FactorSteinbergRoot.exists_projection_pinnedSteinbergRoot D hG p F hR M M₁ b
  obtain ⟨c', hc0', hc'⟩ :=
    FactorSteinbergRoot.exists_projection_pinnedSteinbergRoot D hG p F hR M M₁ (negIndex R b)
  have hmul := FactorSteinbergRoot.mul_eq_one_of_projection_pinnedSteinbergRoot D hG p F hR M M₁
    b hc0' hc hc'
  have hinv : c' = ((((Units.mk0 c hc0)⁻¹ : kˣ)) : k) := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    exact eq_inv_of_mul_eq_one_right hmul
  refine kernelHom_fullDefect h h₁ φ₁ (corootHom_comp_projection p D hG F hR b) ?_
    (c := Units.mk0 c hc0) hc ?_ v hv n hφ s t
  · rw [← FactorSteinbergRoot.rootIndex_negIndex D hG p F hR b]
    exact corootHom_comp_projection p D hG F hR (negIndex R b)
  · intro t
    rw [← FactorSteinbergRoot.rootIndex_negIndex D hG p F hR b, hc', hinv]
    rfl

end FactorKernel

section OtherFactor

variable (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) {i : D.Index}

local instance factorAffine'' : IsAffineHom (D.factor i).X.hom :=
  (D.isSimplyConnected i).isSemisimple.isConnectedReductive.isAffineHom

/-- The kernel homomorphism obtained from an almost-simple factor vanishes on the torus defects
of a root carried by a different factor. -/
theorem kernelHom_fullDefect_other_factor (q : SplitPinning (D.factor i))
    [q.rootDatum.IsReduced] {L₁ : ChevalleyLieData q.rootDatum q.base}
    (M₁ : L₁.toChevalleyData.ChevGroup k) (r : SteinbergRank)
    (h : IsUniversalCentralExtension.{u} (pinnedFullSteinbergProjection p M))
    (h₁ : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection q M₁ r))
    (φ₁ : (pinnedSteinbergProjection q M₁ r).ker →* MilnorK2 k) {a : p.rootIndex}
    (ha : D.rootDatumFactorIndex hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum a ≠
      i)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (s t : kˣ) :
    CentralExtensionKernelTransfer.kernelHom h₁.isCentralExtension φ₁
        (rationalPoints.map (D.projection i)) h (fullDefect p M a s t) = 1 := by
  refine kernelHom_fullDefect_eq_one h h₁ φ₁ (fun z => ?_) (fun z => ?_) v hv s t
  · rw [pinnedSteinbergRoot_eq_rationalPoint]
    exact D.projection_rationalPoint_eq_one hG p ha _ _
  · rw [pinnedSteinbergRoot_eq_rationalPoint]
    refine D.projection_rationalPoint_eq_one hG p ?_ _ _
    rwa [negIndex_apply, D.rootDatumFactorIndex_reflection hG]

end OtherFactor

end Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergFactorKernel
