import Langlands.Covering.BrylinskiDeligne.SplitK2Cover
import Langlands.Covering.BrylinskiDeligne.SplitCoverTorusBaseChange
import Langlands.GroupScheme.SimplyConnected.DerivedCoverPinningBaseChange

/-! # Change of field for the central extensions of split groups by `K₂`

Let `K / k` be a field extension, `p` a split pinning of a connected reductive group `G` over
`k` with a derived-cover pinning `q` of the simply connected cover `C → D → G`, and let
`p_K : p.BaseChange K` and `q_K : q.BaseChange K p_K` be base changes of these pinnings.

* `PinnedSteinbergRootBaseChangeStatement` (stated, not proved here): for Chevalley models `M`
  of `p` and `M_K` of `p_K`, scalar extension `G(k) → G(K)` carries each signed root point of
  `M` to the signed root point of `M_K` at the corresponding root, evaluated at the image of the
  parameter multiplied by a sign `±1` that depends only on the root, is `1` on the simple roots
  and is the same for opposite roots.
* `SteinbergTorusCover.FieldChange S S_K`: for covers `S` over `k` (for a Weyl-invariant
  quadratic form `Q` and bisector datum `δ`) and `S_K` over `K` (for the base-changed form and
  bisector datum, the derived-cover pinning of `q_K`, and any Chevalley model), a homomorphism
  `E → E_K` over `G(k) → G(K)` that is the change of field `TorusK2Cover.baseChangeTo` on the
  bisector covers of the tori and sends each root generator `x_a(t)` to the root generator
  `x_{a'}(±t)` of the corresponding root, with a sign attached to the root. It is
  `K₂(k) → K₂(K)` on the kernels (`toHom_inl`), carries torus words of simple roots to torus
  words (`toHom_steinbergHom_torusWord`), and is determined by its signs
  (`toHom_eq_of_sign_eq`).
* `SteinbergTorusCover.FieldChangeExistsStatement` (stated, not proved here): when `k`
  satisfies Steinberg's condition `SteinbergFieldCondition q`, such a change of field exists
  for all covers `S` and `S_K`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne

/-- **Signed root points under change of field.** For a split pinning `p` of `G` over `k`, a
Chevalley model `M` of `p`, a base change `p_K` of `p` along a field extension `K / k` and a
Chevalley model `M_K` of `p_K`, there are signs `ε_a = ±1`, one for each root index of `p_K`,
equal to `1` on the simple roots and equal on opposite roots, such that scalar extension
`G(k) → G(K)` sends the signed root point `x_a(t)` of `M` at the corresponding root of `p` to
the signed root point `x_a(ε_a t)` of `M_K`. -/
def PinnedSteinbergRootBaseChangeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G)
    (D : ChevalleyLieData p.rootDatum p.base) (M : D.toChevalleyData.ChevGroup k)
    (pK : p.BaseChange K) (DK : ChevalleyLieData pK.pinning.rootDatum pK.pinning.base)
    (MK : DK.toChevalleyData.ChevGroup K),
    ∃ ε : pK.pinning.rootIndex → ℤˣ,
      (∀ a ∈ pK.pinning.base.support, ε a = 1) ∧
      (∀ a, ε (pK.pinning.rootDatum.reflectionPerm a a) = ε a) ∧
      ∀ (a : pK.pinning.rootIndex) (t : k),
        rationalExtend k K G (pinnedSteinbergRoot p M (pK.indexEquiv a) t) =
          pinnedSteinbergRoot pK.pinning MK a (((ε a : ℤ) : K) * algebraMap k K t)

namespace SplitK2Cover

namespace SteinbergTorusCover

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {pK : p.BaseChange K} {qK : q.BaseChange K pK}
  {CDK : ChevalleyLieData qK.toDerivedCoverPinning.pinning.rootDatum
    qK.toDerivedCoverPinning.pinning.base}
  {MK : CDK.toChevalleyData.ChevGroup K}
  {E : Type v} [Group E] {EK : Type w} [Group EK]

/-- **Change of field** from a cover `S` of `G(k)` by `K₂(k)` to a cover `S_K` of `G(K)` by
`K₂(K)` attached to the base-changed pinnings and bisector datum: a homomorphism `E → E_K` lying
over scalar extension `G(k) → G(K)`, equal to the change of field of the bisector covers of the
tori on the image of the bisector cover, and sending the image of each root generator `x_a(t)`
of the Steinberg group over `k` to the image of the root generator `x_{a'}(ε_a t)` of the
Steinberg group over `K` at the corresponding root `a'`, for a sign `ε_a = ±1` attached to `a`. -/
structure FieldChange (S : SteinbergTorusCover q M δ E)
    (SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK) where
  /-- The homomorphism of covers. -/
  toHom : E →* EK
  /-- The sign attached to each root. -/
  sign : q.pinning.rootIndex → ℤˣ
  /-- `toHom` lies over scalar extension `G(k) → G(K)` of rational points. -/
  rightHom_toHom (x : E) :
    SK.extension.rightHom (toHom x) = rationalExtend k K G (S.extension.rightHom x)
  /-- On the image of the bisector cover of `T(k)`, `toHom` is the change of field of the
  bisector covers. -/
  toHom_torusHom (e : TorusK2Cover.Extension p.isSplitTorus δ.bisector) :
    toHom (S.torusHom e) = SK.torusHom (TorusK2Cover.baseChangeTo pK δ e)
  /-- The image of the root generator `x_a(t)` goes to the image of the root generator
  `x_{a'}(ε_a t)` at the corresponding root `a'`, where `ε_a = sign a`. -/
  toHom_steinbergHom_rootGenerator (a : q.pinning.rootIndex) (t : k) :
    toHom (S.steinbergHom (FullSteinbergGroup.rootGenerator _ a t)) =
      SK.steinbergHom (FullSteinbergGroup.rootGenerator _ (qK.coverPinning.indexEquiv.symm a)
        (((sign a : ℤ) : K) * algebraMap k K t))

namespace FieldChange

variable {S : SteinbergTorusCover q M δ E}
  {SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK}

/-- On the kernels a change of field is `K₂(k) → K₂(K)`. -/
theorem toHom_inl (F : S.FieldChange SK) (b : MilnorK2 k) :
    F.toHom (S.extension.inl b) = SK.extension.inl (MilnorK2.map (algebraMap k K) b) := by
  rw [← S.torusHom_inl, F.toHom_torusHom, TorusK2Cover.baseChangeTo_inl, SK.torusHom_inl]

/-- A change of field carries the torus word `h_α(x)` of a simple root of the cover over `k`
to the torus word `h_{α'}(x)` of the corresponding simple root over `K`, at the image of `x`
in `Kˣ`. -/
theorem toHom_steinbergHom_torusWord (F : S.FieldChange SK)
    (i : qK.coverPinning.pinning.base.support) (x : kˣ) :
    F.toHom (S.steinbergHom (FullSteinbergGroup.torusWord _
        ((qK.coverPinning.simpleEquiv i : q.pinning.base.support) : q.pinning.rootIndex) x)) =
      SK.steinbergHom (FullSteinbergGroup.torusWord _
        (i : qK.coverPinning.pinning.rootIndex) (Units.map (algebraMap k K).toMonoidHom x)) := by
  have key : q.simpleEquiv (qK.coverPinning.simpleEquiv i) =
      pK.simpleEquiv (qK.toDerivedCoverPinning.simpleEquiv i) := by
    apply Subtype.ext
    change q.indexEquiv (qK.coverPinning.indexEquiv i) =
      pK.indexEquiv (pK.indexEquiv.symm (q.indexEquiv (qK.coverPinning.indexEquiv i)))
    rw [Equiv.apply_symm_apply]
  rw [S.steinbergHom_torusWord, F.toHom_torusHom, SK.steinbergHom_torusWord i, key,
    BisectorDatum.baseChangeTo_torusCorootLift]

/-- **A change of field is determined by its signs.** -/
theorem toHom_eq_of_sign_eq (F₁ F₂ : S.FieldChange SK) (hsign : F₁.sign = F₂.sign) :
    F₁.toHom = F₂.toHom := by
  have hst : F₁.toHom.comp S.steinbergHom = F₂.toHom.comp S.steinbergHom :=
    FullSteinbergGroup.hom_ext _ fun a t => by
      simp only [MonoidHom.comp_apply, F₁.toHom_steinbergHom_rootGenerator,
        F₂.toHom_steinbergHom_rootGenerator, hsign]
  ext x
  obtain ⟨g, e, rfl⟩ := S.generated x
  rw [map_mul, map_mul, F₁.toHom_torusHom, F₂.toHom_torusHom]
  exact congrArg (· * _) (DFunLike.congr_fun hst g)

end FieldChange

/-- **Existence of the change of field.** For every field extension `K / k` such that `k`
satisfies Steinberg's condition for the root system of the cover, every cover `S` of `G(k)` by
`K₂(k)` has a change of field to every cover `S_K` of `G(K)` by `K₂(K)` attached to base changes
`p_K` of `p` and `q_K` of `q`, any Chevalley model of the pinning of `q_K`, and the base-changed
bisector datum. -/
def FieldChangeExistsStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G D C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup k} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {pK : p.BaseChange K} {qK : q.BaseChange K pK}
    {CDK : ChevalleyLieData qK.toDerivedCoverPinning.pinning.rootDatum
      qK.toDerivedCoverPinning.pinning.base}
    {MK : CDK.toChevalleyData.ChevGroup K} {E : Type v} [Group E] {EK : Type w} [Group EK]
    (S : SteinbergTorusCover q M δ E)
    (SK : SteinbergTorusCover qK.toDerivedCoverPinning MK (δ.baseChange pK) EK),
    SteinbergFieldCondition q → Nonempty (S.FieldChange SK)

end SteinbergTorusCover

end SplitK2Cover

end Langlands.Covering.BrylinskiDeligne
