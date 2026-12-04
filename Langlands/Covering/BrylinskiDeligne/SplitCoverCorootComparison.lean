import Langlands.Covering.BrylinskiDeligne.SplitReductiveCoverAssembly
import Langlands.Covering.BrylinskiDeligne.TorusK2CorootLifts
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Langlands.GroupScheme.Rational.SimpleCorootCoordinates
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinning
import Langlands.GroupScheme.Torus.AffineWeilInducedTransitivity
import Langlands.GroupTheory.ExtensionCoordinateComparison

/-! # The simple-coroot comparison over the actual preimage torus

Let `p` be a split pinning of a connected reductive group `G` over a field `k`, with maximal torus
`T`, let `C → D → G` be the simply connected cover of the derived group, and let `T_sc = C ×_G T`
be the scheme-theoretic preimage of `T` in `C` (`AlgebraicFundamentalGroup.Choice.scTorus`). A
compatible based pinning `q : p.DerivedCoverPinning d π h` of `C` has `T_sc` as its torus and the
roots and coroots of `p` as its own.

For a simple root `α`, write `α^∨_sc(a)` for the simple-coroot point of `T_sc(k)` and `α^∨(a)`
for its image in `T(k)`; the first determines the unit `a`, the second need not.

* `coordinates`: the simple coroots of `q` give an isomorphism `T_sc(k) ≃ ∏_{α ∈ Δ} kˣ`.
* `RootData`: the hypotheses on a central extension `K₂(k) → H → C(k)`: lifts `h_α(a)` of the
  images of `α^∨_sc(a)` in `C(k)` with `h_α(a) h_α(b) = h_α(ab) {a, b} ^ Q(α^∨)`, and an action
  of `T(k)` on `H` that lifts conjugation in `G(k)`, fixes `K₂(k)`, multiplies `h_α(a)` by
  `{α(t), a} ^ Q(α^∨)` and acts through a point of `T_sc(k)` by the inner automorphism of any
  lift of that point.
* `equiv`: the pullbacks of `H` and of the bisector cover `E_D` of `T(k)` to `T_sc(k)` are
  equivalent over the identities of `K₂(k)` and `T_sc(k)`, and `equiv_apply_lift` sends
  `(h_α(a), α^∨_sc(a))` to `(({η(α^∨), a}, α^∨(a)), α^∨_sc(a))`.
* `restrictionComparison_action`: the resulting map from the root restriction to `E_D` intertwines
  the action of the image of `e ∈ E_D` in `T(k)` with conjugation by `e`.
* `extension`, `extension_central`, `rootFactor_lift`, `torusPullbackEquiv` and
  `rootPullbackEquiv`: the central extension of `G(k)` by `K₂(k)` obtained from the antidiagonal
  quotient, the equality of the two images of `h_α(a)`, and the recovery of `E_D` and `H` by
  pullback.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupTheory Langlands.KTheory
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1500000

local instance : ∀ (α : Sort*), DecidableEq α := Classical.decEq

universe u v

variable {k : Type u} [Field k]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)

local notation "coverChoice" => p.derivedCoverChoice d π h
local notation "PreimagePoints" =>
  rationalPoints (CommGroupScheme.toGrp (AlgebraicFundamentalGroup.Choice.scTorus coverChoice))

private theorem map_points_comp {G₁ G₂ G₃ : GroupScheme (Spec (CommRingCat.of k))}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) (x : rationalPoints G₁) :
    rationalPoints.map g (rationalPoints.map f x) = rationalPoints.map (f ≫ g) x := by
  simp only [rationalPoints.map_apply, Category.assoc, Grp.comp_hom_hom]

/-- The point map from the full preimage torus to the ambient pinned torus. -/
abbrev scToTorus : PreimagePoints →* rationalPoints p.torus.toGrp :=
  rationalPoints.map (CommGroupScheme.groupHom (coverChoice).scToTorus)

/-- The point map from the full preimage torus to the simply connected cover. -/
abbrev scInclusion : PreimagePoints →* rationalPoints C :=
  rationalPoints.map (coverChoice).scInclusion

/-- A simple-coroot point of the full preimage torus in the numbering of the cover. -/
def scCoroot (i : q.pinning.base.support) : kˣ →* PreimagePoints :=
  (rationalPoints.map (CommGroupScheme.groupHom q.torusIso.hom)).comp (q.pinning.simpleCorootPoint i)

/-- In `C(k)`, the simple-coroot point of the preimage torus is the simple-coroot point of the
pinning of the cover. -/
theorem scInclusion_scCoroot (i : q.pinning.base.support) (x : kˣ) :
    scInclusion (p := p) (h := h) (scCoroot q i x) =
      rationalPoints.map q.pinning.inclusion (q.pinning.simpleCorootPoint i x) := by
  simp only [scInclusion, scCoroot, MonoidHom.comp_apply, map_points_comp, q.inclusion_eq]

/-- In `T(k)`, the simple-coroot point of the preimage torus is the value of the corresponding
coroot of the ambient pinning. -/
theorem scToTorus_scCoroot (i : q.pinning.base.support) (x : kˣ) :
    scToTorus (p := p) (h := h) (scCoroot q i x) =
      TorusSymbol.cocharacterPoint (p.rootDatum.coroot (q.simpleEquiv i)) x := by
  simp only [scToTorus, scCoroot, SplitPinning.simpleCorootPoint,
    MonoidHom.comp_apply, map_points_comp]
  change rationalPoints.map (CommGroupScheme.groupHom
    (q.pinning.rootDatum.coroot i ≫ (q.torusIso.hom ≫ (coverChoice).scToTorus))) _ = _
  rw [q.coroot_eq]
  rfl

/-- The full preimage torus has simple-coroot coordinates. -/
def coordinates : PreimagePoints ≃* (q.pinning.base.support → kˣ) :=
  (rationalPoints.mapEquiv (Langlands.GroupScheme.CommGroupScheme.toGrpIso q.torusIso)).symm.trans
    (q.pinning.simpleCorootCoordinates
      (q.pinning.simpleCorootSpan_eq_top h.isSimplyConnectedCover.isSimplyConnected))

theorem coordinates_symm_mulSingle (i : q.pinning.base.support) (x : kˣ) :
    (coordinates q).symm (Pi.mulSingle i x) = scCoroot q i x := by
  apply (coordinates q).injective
  rw [MulEquiv.apply_symm_apply]
  have hspan := q.pinning.simpleCorootSpan_eq_top h.isSimplyConnectedCover.isSimplyConnected
  change Pi.mulSingle i x = q.pinning.simpleCorootCoordinates hspan
    ((rationalPoints.mapEquiv (Langlands.GroupScheme.CommGroupScheme.toGrpIso q.torusIso)).symm
      (rationalPoints.mapEquiv (Langlands.GroupScheme.CommGroupScheme.toGrpIso q.torusIso)
        (q.pinning.simpleCorootPoint i x)))
  rw [MulEquiv.symm_apply_apply]
  funext j
  change Pi.mulSingle (M := fun _ : q.pinning.base.support => kˣ) i x j =
    q.pinning.fundamentalWeightEval hspan j (q.pinning.simpleCorootPoint i x)
  rw [q.pinning.fundamentalWeightEval_simpleCorootPoint]
  by_cases hij : i = j
  · subst j
    simp
  · rw [Pi.mulSingle_eq_of_ne' hij]
    simp [hij]

variable {Q : WeylInvariantQuadraticForm p} {H : Type v} [Group H]
  (R : GroupExtension (MilnorK2 k) H (rationalPoints C))

/-- The coefficient `{α(t), a} ^ Q(α^∨)` that describes conjugation by a torus point `t` on the
lift of `α^∨(a)` for a simple root `α`. -/
def actionCoefficient (i : q.pinning.base.support) (t : rationalPoints p.torus.toGrp) (x : kˣ) :
    MilnorK2 k :=
  MilnorK2.symbol k (p.charEval (p.rootDatum.root (q.simpleEquiv i)) t) x ^
    Q.form (p.rootDatum.coroot (q.simpleEquiv i))

/-- The hypotheses on an extension `R` of `C(k)` by `K₂(k)` used to compare its restriction to the
preimage torus with the bisector cover: the kernel is central; lifts `lift i x` of the
simple-coroot points satisfy the multiplication law of Brylinski–Deligne (11.1.4)–(11.1.5); and an
action of `T(k)` on the extension lifts conjugation in `G(k)`, fixes the kernel, multiplies the
lift of `α^∨(a)` by `{α(t), a} ^ Q(α^∨)`, and acts through a point of the preimage torus by the
inner automorphism of any lift of that point to the extension. -/
structure RootData (Q : WeylInvariantQuadraticForm p) where
  central : R.inl.range ≤ Subgroup.center H
  lift : q.pinning.base.support → kˣ → H
  lift_projects (i : q.pinning.base.support) (x : kˣ) :
    R.rightHom (lift i x) = scInclusion (p := p) (h := h) (scCoroot q i x)
  lift_mul (i : q.pinning.base.support) (x y : kˣ) :
    lift i x * lift i y = lift i (x * y) * R.inl (MilnorK2.symbol k x y ^
      Q.form (p.rootDatum.coroot (q.simpleEquiv i)))
  action : rationalPoints p.torus.toGrp →* MulAut H
  action_projects (t : rationalPoints p.torus.toGrp) (x : H) :
    SplitReductiveCoverAssembly.derivedMap (coverChoice) (R.rightHom (action t x)) =
      rationalPoints.map p.inclusion t *
        SplitReductiveCoverAssembly.derivedMap (coverChoice) (R.rightHom x) *
        (rationalPoints.map p.inclusion t)⁻¹
  action_inl (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k) :
    action t (R.inl b) = R.inl b
  action_lift (t : rationalPoints p.torus.toGrp) (i : q.pinning.base.support) (x : kˣ) :
    action t (lift i x) = R.inl (actionCoefficient (Q := Q) q i t x) * lift i x
  action_inner (x : H) (s : PreimagePoints)
      (hx : R.rightHom x = scInclusion (p := p) (h := h) s) :
    action (scToTorus (p := p) (h := h) s) = MulAut.conj x

variable {R q}
  (L : RootData q R Q) (δ : BisectorDatum p Q)

/-- The restriction of the root extension to the points of the full preimage torus. -/
abbrev rootRestriction (R : GroupExtension (MilnorK2 k) H (rationalPoints C)) :=
  pullbackExtension R (scInclusion (p := p) (h := h))

/-- The bisector cover of the points of the ambient torus. -/
abbrev torusExtension :=
  TorusK2Cover.groupExtension p.isSplitTorus δ.bisector

/-- The pullback of the bisector cover to the points of the full preimage torus. -/
abbrev torusRestriction :=
  pullbackExtension (torusExtension δ) (scToTorus (p := p) (h := h))

/-- The supplied lift of a simple-coroot point in the root restriction. -/
def rootLift (i : q.pinning.base.support) (x : kˣ) :
    Pullback R.rightHom (scInclusion (p := p) (h := h)) :=
  ⟨(L.lift i x, scCoroot q i x), L.lift_projects i x⟩

/-- The lift of the simple-coroot point `α^∨_sc(a)` in the torus restriction: the bisector lift
`({η(α^∨), a}, α^∨(a))` paired with `α^∨_sc(a)`. -/
def torusLift (i : q.pinning.base.support) (x : kˣ) :
    Pullback (torusExtension δ).rightHom (scToTorus (p := p) (h := h)) :=
  ⟨(δ.torusCorootLift (q.simpleEquiv i) x, scCoroot q i x),
    (BisectorDatum.rightHom_torusCorootLift δ (q.simpleEquiv i) x).trans
      (scToTorus_scCoroot q i x).symm⟩

theorem rootLift_base (i : q.pinning.base.support) (x : kˣ) :
    (rootRestriction R (p := p) (h := h)).rightHom (rootLift L i x) =
      (coordinates q).symm (Pi.mulSingle i x) :=
  (coordinates_symm_mulSingle q i x).symm

theorem torusLift_base (i : q.pinning.base.support) (x : kˣ) :
    (torusRestriction δ (h := h)).rightHom (torusLift (q := q) δ i x) =
      (coordinates q).symm (Pi.mulSingle i x) :=
  (coordinates_symm_mulSingle q i x).symm

private theorem div_eq_of_mul_eq_mul_central {E : Type*} [Group E] {a b c z : E}
    (hz : z ∈ Subgroup.center E) (hmul : a * b = c * z) : a * b / c = z := by
  rw [hmul, Subgroup.mem_center_iff.mp hz c, mul_div_cancel_right]

private theorem comparison_defect (i : q.pinning.base.support) (x y : kˣ) :
    ∃ b : MilnorK2 k,
      rootLift L i x * rootLift L i y / rootLift L i (x * y) =
        (rootRestriction R (p := p) (h := h)).inl b ∧
      torusLift (q := q) δ i x * torusLift δ i y / torusLift δ i (x * y) =
        (torusRestriction δ (h := h)).inl b := by
  let b := MilnorK2.symbol k x y ^ Q.form (p.rootDatum.coroot (q.simpleEquiv i))
  refine ⟨b, ?_, ?_⟩
  · refine div_eq_of_mul_eq_mul_central
      (pullbackExtension_central R (scInclusion (p := p) (h := h)) L.central ⟨b, rfl⟩) ?_
    apply Subtype.ext
    refine Prod.ext (L.lift_mul i x y) ?_
    change scCoroot q i x * scCoroot q i y = scCoroot q i (x * y) * 1
    rw [map_mul, mul_one]
  · refine div_eq_of_mul_eq_mul_central
      (pullbackExtension_central (torusExtension δ) (scToTorus (p := p) (h := h))
        (TorusK2Cover.central _ _) ⟨b, rfl⟩) ?_
    apply Subtype.ext
    refine Prod.ext (δ.torusCorootLift_mul (q.simpleEquiv i) x y) ?_
    change scCoroot q i x * scCoroot q i y = scCoroot q i (x * y) * 1
    rw [map_mul, mul_one]

private theorem comparison_cross (i j : q.pinning.base.support) (x y : kˣ) :
    ∃ b : MilnorK2 k, ⁅rootLift L i x, rootLift L j y⁆ =
      (rootRestriction R (p := p) (h := h)).inl b ∧
      ⁅torusLift (q := q) δ i x, torusLift δ j y⁆ = (torusRestriction δ (h := h)).inl b := by
  let t := scToTorus (p := p) (h := h) (scCoroot q i x)
  refine ⟨actionCoefficient (Q := Q) q j t y, ?_, ?_⟩
  · apply Subtype.ext
    apply Prod.ext
    · change ⁅L.lift i x, L.lift j y⁆ = R.inl (actionCoefficient (Q := Q) q j t y)
      apply mul_right_cancel (b := L.lift j y)
      rw [← conj_eq_commutatorElement_mul,
        ← L.action_inner (L.lift i x) (scCoroot q i x) (L.lift_projects i x)]
      exact L.action_lift t j y
    · change ⁅scCoroot q i x, scCoroot q j y⁆ = 1
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)
  · apply Subtype.ext
    apply Prod.ext
    · change ⁅δ.torusCorootLift (q.simpleEquiv i) x, δ.torusCorootLift (q.simpleEquiv j) y⁆ =
        (torusExtension δ).inl (actionCoefficient (Q := Q) q j t y)
      rw [commutatorElement_def]
      exact δ.commutator_torusCorootLift (q.simpleEquiv j) y t _
        ((δ.rightHom_torusCorootLift (q.simpleEquiv i) x).trans (scToTorus_scCoroot q i x).symm)
    · change ⁅scCoroot q i x, scCoroot q j y⁆ = 1
      exact commutatorElement_eq_one_iff_commute.mpr (Commute.all _ _)

/-- Compare the two restrictions over the actual preimage torus, preserving the
common Milnor K₂ kernel and the base. -/
def equiv : (rootRestriction R (p := p) (h := h)).Equiv (torusRestriction δ (h := h)) :=
  ExtensionCoordinateComparison.equiv _ _
    (pullbackExtension_central R _ L.central)
    (pullbackExtension_central (torusExtension δ) _ (TorusK2Cover.central _ _))
    (coordinates q) (rootLift L) (torusLift δ) (rootLift_base L) (torusLift_base δ)
    (comparison_defect L δ) (fun {i j} _ => comparison_cross L δ i j)

/-- The comparison carries the supplied lift of `α^∨_sc(a)` to the lift with bisector coordinates
`({η(α^∨), a}, α^∨(a))`. -/
@[simp] theorem equiv_apply_lift (i : q.pinning.base.support) (x : kˣ) :
    equiv L δ (rootLift L i x) = torusLift δ i x :=
  ExtensionCoordinateComparison.equiv_apply_lift .. |>.trans rfl

private abbrev rootFst :=
  pullbackFst R.rightHom (scInclusion (p := p) (h := h))

private abbrev torusFst :=
  pullbackFst (torusExtension δ).rightHom (scToTorus (p := p) (h := h))

private theorem action_preserves_restriction (t : rationalPoints p.torus.toGrp) :
    R.rightHom.comp ((L.action t).toMonoidHom.comp (rootFst (R := R) (p := p) (h := h))) =
      (scInclusion (p := p) (h := h)).comp (rootRestriction R (p := p) (h := h)).rightHom := by
  apply ExtensionCoordinateComparison.hom_ext (rootRestriction R (p := p) (h := h))
    (coordinates q) (rootLift L) (rootLift_base L)
  · intro b
    change R.rightHom (L.action t (R.inl b)) = scInclusion (p := p) (h := h) 1
    rw [L.action_inl, R.rightHom_inl, map_one]
  · intro i x
    change R.rightHom (L.action t (L.lift i x)) = scInclusion (p := p) (h := h) (scCoroot q i x)
    rw [L.action_lift, map_mul, R.rightHom_inl, one_mul, L.lift_projects]

/-- The supplied torus action on the root restriction: it acts on the first coordinate and fixes
the point of the preimage torus. -/
def rootAction (t : rationalPoints p.torus.toGrp) :
    Pullback R.rightHom (scInclusion (p := p) (h := h)) →*
      Pullback R.rightHom (scInclusion (p := p) (h := h)) :=
  pullbackLift R.rightHom (scInclusion (p := p) (h := h))
    ((L.action t).toMonoidHom.comp (rootFst (R := R) (p := p) (h := h)))
    (rootRestriction R (p := p) (h := h)).rightHom (action_preserves_restriction L t)

theorem rootAction_inl (t : rationalPoints p.torus.toGrp) (b : MilnorK2 k) :
    rootAction L t ((rootRestriction R (p := p) (h := h)).inl b) =
      (rootRestriction R (p := p) (h := h)).inl b :=
  Subtype.ext (Prod.ext (L.action_inl t b) rfl)

theorem rootAction_lift (t : rationalPoints p.torus.toGrp)
    (i : q.pinning.base.support) (x : kˣ) :
    rootAction L t (rootLift L i x) =
      (rootRestriction R (p := p) (h := h)).inl (actionCoefficient (Q := Q) q i t x) *
        rootLift L i x := by
  apply Subtype.ext
  refine Prod.ext (L.action_lift t i x) ?_
  change scCoroot q i x = 1 * scCoroot q i x
  rw [one_mul]

/-- The comparison followed by the projection of the torus restriction to the bisector cover. -/
def restrictionComparison :
    Pullback R.rightHom (scInclusion (p := p) (h := h)) →*
      TorusK2Cover.Extension p.isSplitTorus δ.bisector :=
  (torusFst (h := h) δ).comp (equiv L δ).toMulEquiv.toMonoidHom

theorem restrictionComparison_inl (b : MilnorK2 k) :
    restrictionComparison L δ ((rootRestriction R (p := p) (h := h)).inl b) =
      (torusExtension δ).inl b := by
  change torusFst (h := h) δ (equiv L δ ((rootRestriction R (p := p) (h := h)).inl b)) = _
  rw [GroupExtension.Equiv.map_inl]
  rfl

theorem restrictionComparison_lift (i : q.pinning.base.support) (x : kˣ) :
    restrictionComparison L δ (rootLift L i x) = δ.torusCorootLift (q.simpleEquiv i) x := by
  change torusFst (h := h) δ (equiv L δ (rootLift L i x)) = _
  rw [equiv_apply_lift]
  rfl

theorem restrictionComparison_projects
    (z : Pullback R.rightHom (scInclusion (p := p) (h := h))) :
    (torusExtension δ).rightHom (restrictionComparison L δ z) =
      scToTorus (p := p) (h := h) z.1.2 :=
  (equiv L δ z).property.trans
    (congrArg (scToTorus (p := p) (h := h)) ((equiv L δ).rightHom_map z))

/-- Equivariance: the comparison intertwines the action of the image of `e` in `T(k)` on the root
restriction with conjugation by `e` in the bisector cover. -/
theorem restrictionComparison_action (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    (restrictionComparison L δ).comp (rootAction L ((torusExtension δ).rightHom e)) =
      (MulAut.conj e).toMonoidHom.comp (restrictionComparison L δ) := by
  apply ExtensionCoordinateComparison.hom_ext (rootRestriction R (p := p) (h := h))
    (coordinates q) (rootLift L) (rootLift_base L)
  · intro b
    change restrictionComparison L δ
      (rootAction L ((torusExtension δ).rightHom e) ((rootRestriction R (p := p) (h := h)).inl b)) =
        e * restrictionComparison L δ ((rootRestriction R (p := p) (h := h)).inl b) * e⁻¹
    rw [rootAction_inl, restrictionComparison_inl]
    have hc : e * (torusExtension δ).inl b = (torusExtension δ).inl b * e :=
      Subgroup.mem_center_iff.mp (TorusK2Cover.central _ _ ⟨b, rfl⟩) e
    rw [hc, mul_inv_cancel_right]
  · intro i x
    change restrictionComparison L δ
      (rootAction L ((torusExtension δ).rightHom e) (rootLift L i x)) =
        MulAut.conj e (restrictionComparison L δ (rootLift L i x))
    rw [rootAction_lift, map_mul, restrictionComparison_inl, restrictionComparison_lift,
      conj_eq_commutatorElement_mul, commutatorElement_def,
      δ.commutator_torusCorootLift (q.simpleEquiv i) x ((torusExtension δ).rightHom e) e rfl]
    rfl

open SplitCoverAssembly SplitReductiveCoverAssembly

omit [IsAffineHom C.X.hom] in
private theorem torus_square (s : PreimagePoints) :
    torusMap coverChoice (scToTorus (p := p) (h := h) s) =
      derivedMap coverChoice (scInclusion (p := p) (h := h) s) := by
  change rationalPoints.map p.inclusion (scToTorus (p := p) (h := h) s) =
    rationalPoints.map (π ≫ d) (scInclusion (p := p) (h := h) s)
  simp only [scToTorus, scInclusion, map_points_comp]
  exact congrArg (fun f => rationalPoints.map f s) (subgroupIntersection_condition
    (π ≫ d) p.inclusion).symm

omit [IsAffineHom C.X.hom] in
private theorem overlapEquiv_symm_fst
    (x : Overlap ((derivedMap coverChoice).comp R.rightHom) (torusMap coverChoice)) :
    ((overlapEquiv coverChoice R).symm x).1.1 = (x : H) :=
  (overlapEquiv_val coverChoice R ((overlapEquiv coverChoice R).symm x)).symm.trans
    (congrArg Subtype.val ((overlapEquiv coverChoice R).apply_symm_apply x))

/-- The torus action and the comparison of restrictions give compatible data
for the antidiagonal quotient over the split group. -/
def assemblyData :
    Data ((derivedMap coverChoice).comp R.rightHom) (torusMap coverChoice) (torusExtension δ) where
  action := L.action
  action_projects := L.action_projects
  comparison := (restrictionComparison L δ).comp (overlapEquiv coverChoice R).symm.toMonoidHom
  comparison_projects x := by
    let z := (overlapEquiv coverChoice R).symm x
    change torusMap coverChoice ((torusExtension δ).rightHom (restrictionComparison L δ z)) =
      derivedMap coverChoice (R.rightHom (x : H))
    rw [restrictionComparison_projects, torus_square]
    have hz : R.rightHom z.1.1 = scInclusion (p := p) (h := h) z.1.2 := z.property
    exact congrArg (derivedMap coverChoice)
      (hz.symm.trans (congrArg R.rightHom (overlapEquiv_symm_fst x)))
  comparison_equivariant e x y hy := by
    let z := (overlapEquiv coverChoice R).symm x
    let w := (overlapEquiv coverChoice R).symm y
    have hact : rootAction L ((torusExtension δ).rightHom e) z = w := by
      apply (overlapEquiv coverChoice R).injective
      apply Subtype.ext
      simp only [overlapEquiv_val]
      change L.action ((torusExtension δ).rightHom e) z.1.1 = w.1.1
      rw [overlapEquiv_symm_fst x, overlapEquiv_symm_fst y]
      exact hy.symm
    change restrictionComparison L δ w =
      e * restrictionComparison L δ z * e⁻¹
    rw [← hact]
    exact DFunLike.congr_fun (restrictionComparison_action L δ e) z
  action_comparison x := by
    let z := (overlapEquiv coverChoice R).symm x
    change L.action ((torusExtension δ).rightHom (restrictionComparison L δ z)) = MulAut.conj (x : H)
    rw [restrictionComparison_projects, ← overlapEquiv_symm_fst x]
    exact L.action_inner z.1.1 z.1.2 z.property

/-- Assemble the root extension and bisector torus extension into an extension
of the rational points of the split reductive group. -/
def extension : GroupExtension (MilnorK2 k) (assemblyData L δ).Cover (rationalPoints G) :=
  SplitReductiveCoverAssembly.extension coverChoice (assemblyData L δ) p.isSplitTorus

/-- The assembled extension has central kernel. -/
theorem extension_central :
    (extension L δ).inl.range ≤ Subgroup.center (assemblyData L δ).Cover :=
  SplitReductiveCoverAssembly.extension_central coverChoice (assemblyData L δ) p.isSplitTorus
    (TorusK2Cover.central _ _)

/-- The two factor maps identify the specified simple-coroot lifts in the cover. -/
theorem rootFactor_lift (i : q.pinning.base.support) (x : kˣ) :
    (assemblyData L δ).rootFactor (L.lift i x) =
      (assemblyData L δ).torusFactor (δ.torusCorootLift (q.simpleEquiv i) x) := by
  let z := overlapEquiv coverChoice R (rootLift L i x)
  have hc : (assemblyData L δ).comparison z = δ.torusCorootLift (q.simpleEquiv i) x := by
    change restrictionComparison L δ
      ((overlapEquiv coverChoice R).symm (overlapEquiv coverChoice R (rootLift L i x))) = _
    rw [MulEquiv.symm_apply_apply, restrictionComparison_lift]
  exact ((assemblyData L δ).factors_agree z).trans (congrArg (assemblyData L δ).torusFactor hc)

/-- The extension restricts to the bisector cover on the torus. -/
def torusPullbackEquiv :
    (torusExtension δ).Equiv (pullbackExtension (extension L δ) (torusMap coverChoice)) :=
  SplitReductiveCoverAssembly.torusPullbackEquiv coverChoice (assemblyData L δ) p.isSplitTorus

/-- The extension pulls back to the given root extension on the simply connected cover. -/
def rootPullbackEquiv :
    R.Equiv (pullbackExtension (extension L δ) (derivedMap coverChoice)) :=
  SplitReductiveCoverAssembly.rootPullbackEquiv coverChoice (assemblyData L δ) p.isSplitTorus
    (fun b => by
      change restrictionComparison L δ ((overlapEquiv coverChoice R).symm
        (overlapEquiv coverChoice R ((rootRestriction R (p := p) (h := h)).inl b))) = _
      rw [MulEquiv.symm_apply_apply, restrictionComparison_inl])

end Langlands.Covering.BrylinskiDeligne.SplitCoverCorootComparison
