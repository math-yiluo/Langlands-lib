import Langlands.Covering.BrylinskiDeligne.SplitK2Cover

/-! # Lifts of root, Weyl and coroot elements to the central extension by `K₂`

For a split reductive group `G` over a field `k` and a cover `S : SteinbergTorusCover q M δ E`
of `G(k)` by `K₂(k)` (module `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`), let `St` be
the full Steinberg group of the simply connected cover `C` of the derived group, and `−α` the
opposite of a root `α` of `C`.

* `rootLift S α t = x̃_α(t)`, `weylLift S α a = ñ_α(a)` and `corootSection S α a = s_α(a)`: the
  images under `S.steinbergHom` of the root generator `x_α(t)`, of the Weyl word
  `w_α(a) = x_α(a) x_{−α}(−a⁻¹) x_α(a)` and of the torus word `h_α(a) = w_α(a) w_α(−1)`.
* `rootLift_add`, `rootLift_zero`, `rootLift_neg`: `t ↦ x̃_α(t)` is a homomorphism from `k`.
* `weylLift_eq`, `weylLift_eq_opposite`: the trijection of Tits,
  `ñ_α(a) = x̃_α(a) x̃_{−α}(−a⁻¹) x̃_α(a) = x̃_{−α}(−a⁻¹) x̃_α(a) x̃_{−α}(−a⁻¹)`.
* `weylLift_neg`: `ñ_α(−a) = ñ_α(a)⁻¹`.
* `conj_weylLift_rootLift`: `ñ_α(a) x̃_α(u) ñ_α(a)⁻¹ = x̃_{−α}(−a⁻² u)`.
* `corootSection_eq`: `s_α(a) = ñ_α(a) ñ_α(−1)`.
* `conj_torusHom_rootLift`, `conj_torusHom_weylLift`, `conj_torusHom_corootSection`: conjugation
  by the image of an element of the bisector cover of `T(k)` over `t` sends `x̃_α(u)` to
  `x̃_α(α(t) u)`, `ñ_α(a)` to `ñ_α(α(t) a)` and `s_α(a)` to `s_α(α(t) a) s_α(α(t))⁻¹`, where
  `α(t)` is the value at `t` of the matched root of `G`.
* `weylLift_one_conj_torusHom`: `ñ_α(1) t̃ ñ_α(1)⁻¹ = t̃ s_α(α(t)⁻¹)` for every lift `t̃` of
  `t ∈ T(k)` in the image of the bisector cover.
* `corootSection_simple`, `corootSection_mul_simple`: for a simple root, `s_α(a)` is the image of
  the coroot lift of the bisector datum, and `s_α(a) s_α(b) = s_α(ab) {a, b}^{Q(α^∨)}`.
* `CorootSectionCocycleStatement`: the same product law for every root of `C`, stated as a
  proposition. This module does not prove it for roots that are not simple.

Here `x̃_α(t)` is the image of a Steinberg generator in an extension of abstract groups. It is not
the algebraic trivializing section used by Brylinski–Deligne and Gan–Gao, the unique splitting
over the root subgroup of their central extension of sheaves of groups on the big Zariski site of
`Spec k` by the `K₂` sheaf, and the module does not compare the two.

References: J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by `K₂`*,
Publ. Math. IHÉS 94 (2001), Introduction, printed p. 6 (PDF p. 2), Proposition 3.2, printed p. 27
(PDF p. 23), §11.1–§11.2, printed pp. 72–75 (PDF pp. 68–71), Proposition 11.3,
printed p. 75 (PDF p. 71), and Proposition 11.9, printed p. 77 (PDF p. 73); W. T. Gan and F. Gao,
*The Langlands–Weissman program for Brylinski–Deligne extensions*, Astérisque 398 (2018), §1.2,
printed p. 189 (PDF p. 207 of the volume), §2.4 with (2.3), printed pp. 197–198 (PDF pp. 215–216),
and Proposition 2.5, printed p. 201 (PDF p. 219).
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.SplitK2Cover

open SplitCoverFullSteinbergRootData SplitCoverSteinbergRootData SplitReductiveCoverAssembly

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
  {δ : BisectorDatum p Q} {E : Type*} [Group E] (S : SteinbergTorusCover q M δ E)

/-- The lift `x̃_α(t)` of the root element `x_α(t)`: the image of the root generator. -/
def rootLift (α : q.pinning.rootIndex) (t : k) : E :=
  S.steinbergHom (FullSteinbergGroup.rootGenerator _ α t)

/-- The lift `ñ_α(a)` of the Weyl element `w_α(a)`: the image of the Weyl word
`x_α(a) x_{−α}(−a⁻¹) x_α(a)`. -/
def weylLift (α : q.pinning.rootIndex) (a : kˣ) : E :=
  S.steinbergHom (FullSteinbergGroup.weylWord _ α a)

/-- The section `s_α(a)` over the coroot element `h_α(a)`: the image of the torus word
`w_α(a) w_α(−1)`. -/
def corootSection (α : q.pinning.rootIndex) (a : kˣ) : E :=
  S.steinbergHom (FullSteinbergGroup.torusWord _ α a)

/-- The root lift lies over the image of the root generator in `G(k)`. -/
theorem rightHom_rootLift (α : q.pinning.rootIndex) (t : k) :
    S.extension.rightHom (S.rootLift α t) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.rootGenerator _ α t)) :=
  S.rightHom_steinbergHom _

/-- The Weyl lift lies over the image of the Weyl word in `G(k)`. -/
theorem rightHom_weylLift (α : q.pinning.rootIndex) (a : kˣ) :
    S.extension.rightHom (S.weylLift α a) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.weylWord _ α a)) :=
  S.rightHom_steinbergHom _

/-- The coroot section lies over the image of the torus word in `G(k)`. -/
theorem rightHom_corootSection (α : q.pinning.rootIndex) (a : kˣ) :
    S.extension.rightHom (S.corootSection α a) =
      derivedMap (p.derivedCoverChoice d π h)
        (pinnedFullSteinbergProjection q.pinning M (FullSteinbergGroup.torusWord _ α a)) :=
  S.rightHom_steinbergHom _

/-! ### Root lifts -/

/-- Additivity: `x̃_α(s) x̃_α(t) = x̃_α(s + t)`. -/
theorem rootLift_add (α : q.pinning.rootIndex) (s t : k) :
    S.rootLift α s * S.rootLift α t = S.rootLift α (s + t) := by
  rw [rootLift, rootLift, rootLift, ← map_mul]
  exact congrArg S.steinbergHom
    ((FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := k)
      (chevalleySteinbergData CD .atLeastTwo)).1.1 α s t)

@[simp] theorem rootLift_zero (α : q.pinning.rootIndex) : S.rootLift α 0 = 1 := by
  have h0 := S.rootLift_add α 0 0
  rw [add_zero] at h0
  exact mul_eq_left.mp h0

theorem rootLift_neg (α : q.pinning.rootIndex) (t : k) :
    S.rootLift α (-t) = (S.rootLift α t)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [rootLift_add, neg_add_cancel, rootLift_zero])

/-! ### Weyl lifts -/

/-- The Weyl lift is `x̃_α(a) x̃_{−α}(−a⁻¹) x̃_α(a)`. -/
theorem weylLift_eq (α : q.pinning.rootIndex) (a : kˣ) :
    S.weylLift α a =
      S.rootLift α a *
        S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-(a : k)⁻¹) *
        S.rootLift α a := by
  simp only [weylLift, rootLift, FullSteinbergGroup.weylWord, SteinbergPresentationData.weylWord,
    map_mul]

/-- `ñ_α(−a) = ñ_α(a)⁻¹`. -/
theorem weylLift_neg (α : q.pinning.rootIndex) (a : kˣ) :
    S.weylLift α (-a) = (S.weylLift α a)⁻¹ := by
  rw [weylLift, weylLift, FullSteinbergGroup.weylWord, FullSteinbergGroup.weylWord,
    (chevalleySteinbergData CD .atLeastTwo).weylWord_neg_of_additive _
      (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := k)
        (chevalleySteinbergData CD .atLeastTwo)).1.1,
    map_inv]

/-- The rank-one relation (B′) in the cover: `ñ_α(a) x̃_α(u) ñ_α(−a) = x̃_{−α}(−a⁻² u)`. -/
theorem weylLift_mul_rootLift_mul (α : q.pinning.rootIndex) (a : kˣ) (u : k) :
    S.weylLift α a * S.rootLift α u * S.weylLift α (-a) =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α)
        (-((a : k) ^ (-2 : ℤ)) * u) := by
  have hB := (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations (F := k)
    (chevalleySteinbergData CD .atLeastTwo)).1.2 α a u
  rw [weylLift, rootLift, weylLift, rootLift, ← map_mul, ← map_mul]
  exact congrArg S.steinbergHom hB

/-- Conjugation by `ñ_α(a)` carries `x̃_α(u)` to `x̃_{−α}(−a⁻² u)`. -/
theorem conj_weylLift_rootLift (α : q.pinning.rootIndex) (a : kˣ) (u : k) :
    S.weylLift α a * S.rootLift α u * (S.weylLift α a)⁻¹ =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α)
        (-((a : k) ^ (-2 : ℤ)) * u) := by
  rw [← weylLift_neg, weylLift_mul_rootLift_mul]

private theorem neg_zpow_neg_two_mul (a : kˣ) : -((a : k) ^ (-2 : ℤ)) * a = -(a : k)⁻¹ := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  rw [zpow_neg, zpow_two]
  field_simp

private theorem neg_zpow_neg_two_mul_neg (a : kˣ) :
    -((-(a : k)) ^ (-2 : ℤ)) * a = -(a : k)⁻¹ := by
  have ha : (a : k) ≠ 0 := a.ne_zero
  rw [zpow_neg, zpow_two]
  field_simp

/-- **The trijection of Tits** (Brylinski–Deligne (11.1.2)):
`ñ_α(a) = x̃_{−α}(−a⁻¹) x̃_α(a) x̃_{−α}(−a⁻¹)`. -/
theorem weylLift_eq_opposite (α : q.pinning.rootIndex) (a : kˣ) :
    S.weylLift α a =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-(a : k)⁻¹) *
        S.rootLift α a *
        S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-(a : k)⁻¹) := by
  have h2 : (S.weylLift α a)⁻¹ * S.rootLift α a * S.weylLift α a =
      S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-(a : k)⁻¹) := by
    have h := S.conj_weylLift_rootLift α (-a) (a : k)
    rw [S.weylLift_neg α a, inv_inv, Units.val_neg, neg_zpow_neg_two_mul_neg] at h
    exact h
  calc S.weylLift α a
      = S.rootLift ((chevalleySteinbergData CD .atLeastTwo).opposite α) (-(a : k)⁻¹) *
          S.rootLift α a * ((S.weylLift α a)⁻¹ * S.rootLift α a * S.weylLift α a) := by
        conv_rhs => rw [S.weylLift_eq α a]
        conv_lhs => rw [S.weylLift_eq α a]
        group
    _ = _ := by rw [h2]

/-! ### Coroot sections -/

/-- `s_α(a) = ñ_α(a) ñ_α(−1)` (Gan–Gao §2.4). -/
theorem corootSection_eq (α : q.pinning.rootIndex) (a : kˣ) :
    S.corootSection α a = S.weylLift α a * S.weylLift α (-1) := by
  rw [corootSection, weylLift, weylLift, FullSteinbergGroup.torusWord,
    SteinbergPresentationData.torusWord, map_mul]

/-- `s_α(a) = ñ_α(a) ñ_α(1)⁻¹`. -/
theorem corootSection_eq_mul_inv (α : q.pinning.rootIndex) (a : kˣ) :
    S.corootSection α a = S.weylLift α a * (S.weylLift α 1)⁻¹ := by
  rw [corootSection_eq, weylLift_neg]

/-- At a simple root, the coroot section is the image of the coroot lift of the bisector
datum. -/
theorem corootSection_simple (i : q.pinning.base.support) (a : kˣ) :
    S.corootSection i a = S.torusHom (δ.torusCorootLift (q.simpleEquiv i) a) :=
  S.steinbergHom_torusWord i a

/-- **Steinberg's cocycle at a simple root** (Brylinski–Deligne (11.1.4)–(11.1.5)):
`s_α(a) s_α(b) = s_α(ab) {a, b}^{Q(α^∨)}`. -/
theorem corootSection_mul_simple (i : q.pinning.base.support) (a b : kˣ) :
    S.corootSection i a * S.corootSection i b =
      S.corootSection i (a * b) *
        S.extension.inl
          (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.simpleEquiv i))) := by
  rw [corootSection_simple, corootSection_simple, corootSection_simple, ← map_mul,
    δ.torusCorootLift_mul, map_mul, S.torusHom_inl]

/-! ### Conjugation by the torus -/

section Torus

variable (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector)

/-- Conjugation by the image of `e` over `t ∈ T(k)`: `x̃_α(c) ↦ x̃_α(α(t) c)`. -/
theorem conj_torusHom_rootLift (α : q.pinning.rootIndex) (c : k) :
    S.torusHom e * S.rootLift α c * (S.torusHom e)⁻¹ =
      S.rootLift α ((p.charEval (ambientRoot q α)
        ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e) : k) * c) := by
  rw [rootLift, rootLift, S.conj_steinbergHom, ambientFullSteinbergTorusAction_rootGenerator]

/-- Conjugation by the image of `e` over `t ∈ T(k)`: `ñ_α(a) ↦ ñ_α(α(t) a)`. -/
theorem conj_torusHom_weylLift (α : q.pinning.rootIndex) (a : kˣ) :
    S.torusHom e * S.weylLift α a * (S.torusHom e)⁻¹ =
      S.weylLift α (p.charEval (ambientRoot q α)
        ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e) * a) := by
  rw [weylLift, weylLift, S.conj_steinbergHom]
  simp only [ambientFullSteinbergTorusAction, MonoidHom.comp_apply]
  rw [FullSteinbergGroup.characterAction_weylWord]
  rfl

/-- Conjugation by the image of `e` over `t ∈ T(k)`: `s_α(a) ↦ s_α(α(t) a) s_α(α(t))⁻¹`. -/
theorem conj_torusHom_corootSection (α : q.pinning.rootIndex) (a : kˣ) :
    S.torusHom e * S.corootSection α a * (S.torusHom e)⁻¹ =
      S.corootSection α (p.charEval (ambientRoot q α)
          ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e) * a) *
        (S.corootSection α (p.charEval (ambientRoot q α)
          ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e)))⁻¹ := by
  rw [corootSection, corootSection, corootSection, S.conj_steinbergHom]
  simp only [ambientFullSteinbergTorusAction, MonoidHom.comp_apply]
  rw [FullSteinbergGroup.characterAction_torusWord, map_mul, map_inv]
  rfl

/-- **Conjugation of the torus by `ñ_α(1)`** (Brylinski–Deligne, Proposition 11.3 and
(11.9.1)): for the image `t̃` of `e` over `t ∈ T(k)`, `ñ_α(1) t̃ ñ_α(1)⁻¹ = t̃ s_α(α(t)⁻¹)`. -/
theorem weylLift_one_conj_torusHom (α : q.pinning.rootIndex) :
    S.weylLift α 1 * S.torusHom e * (S.weylLift α 1)⁻¹ =
      S.torusHom e * S.corootSection α (p.charEval (ambientRoot q α)
        ((TorusK2Cover.groupExtension p.isSplitTorus δ.bisector).rightHom e))⁻¹ := by
  have h := S.conj_torusHom_weylLift e⁻¹ α 1
  simp only [map_inv, inv_inv, mul_one] at h
  rw [corootSection_eq_mul_inv, ← h]
  group

end Torus

end SteinbergTorusCover

/-- **Steinberg's cocycle at every root.** For every field `k`, every split pinning of a
connected reductive group `G` over `k` with simply connected derived cover `C` and compatible
pinning `q`, every Chevalley model `M`, every Weyl-invariant quadratic form `Q` with bisector
datum `δ`, every cover `S : SteinbergTorusCover q M δ E` of `G(k)` by `K₂(k)`, every root `α`
of `C` and all units `a, b`, the coroot sections satisfy
`s_α(a) s_α(b) = s_α(ab) {a, b}^{Q(α^∨)}`, where `α^∨` is the coroot of the matched root of `G`
(Brylinski–Deligne (11.1.4)–(11.1.5), applied to the `SL(2)`-subgroup `S_α` of their §11.2).

This module proves the formula at simple roots (`SteinbergTorusCover.corootSection_mul_simple`)
and does not prove the statement for the other roots. -/
def CorootSectionCocycleStatement : Prop :=
  ∀ {k : Type u} [Field k] {G D C : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] (S : SteinbergTorusCover q M δ E)
    (α : q.pinning.rootIndex) (a b : kˣ),
    S.corootSection α a * S.corootSection α b =
      S.corootSection α (a * b) *
        S.extension.inl (MilnorK2.symbol k a b ^ Q.form (p.rootDatum.coroot (q.indexEquiv α)))

end Langlands.Covering.BrylinskiDeligne.SplitK2Cover
