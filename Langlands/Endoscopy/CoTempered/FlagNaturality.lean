import Langlands.Endoscopy.CoTempered.FlagColumns
import Langlands.Endoscopy.CoTempered.IntegralMark

/-! # Naturality at zero in the quotient and reordering squares -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open GenericIntertwining
open scoped TensorProduct
universe g r v t a b
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] {K : OpenSubgroup G}
  {P P₀ I : Series.{g,r,0} ℂ K}
  {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {Y : Type b} [AddCommGroup Y] [Module ℂ Y]
namespace TensorQuotient
variable {H : Inside P I} {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] Y} {e : I.A ≃ₗ[ℂ] X ⊗[ℂ] Y}
  (C : TensorQuotient H q p e)

variable {P' : Series.{g,r,0} ℂ K} {w : Lift I.D I.D} {H' : Inside P' (I.translate w)}
  (B : TensorQuotient H' q p e) (U : V ≃ₗ[ℂ] V)
  (gl : ∀ m u, U (B.gl 0 m u) = C.gl 0 m (U u))
  (res : ∀ m z, B.residual 0 m z = C.residual 0 m z)
variable [SecondCountableTopology G]

/-- The value of the inner standard module at the identity in tensor coordinates. -/
def evaluate : V ⊗[ℂ] T →ₗ[ℂ] P.A where
  toFun t := ((C.domain 0).symm t).1.1 1
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

theorem evaluate_slice (f : (P.induced 0).Sec) (x : G) :
    C.evaluate (C.slice 0 x f) = f.1.1 x := by
  change ((C.domain 0).symm (C.domain 0 (H.slice 0 x f))).1.1 1 = _
  rw [LinearEquiv.symm_apply_apply]
  exact H.step.slice_one _ _ _

theorem quotient_eq (J : (P.induced 0).act.IntertwiningMap (I.induced 0).act)
    (h : ∀ f x, e ((J f).1.1 x) = TensorProduct.map q p (C.slice 0 x f)) :
    J = C.quotient 0 := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext x
  exact e.injective ((h f x).trans (C.quotient_apply 0 f x).symm)

theorem middle_eq (d : (P'.induced 0).act.Equiv (P.induced 0).act)
    (h : ∀ f x, C.slice 0 x (d f) = TensorProduct.map U.toLinearMap LinearMap.id
      (B.slice 0 x f)) : d = C.middle B U gl res := by
  ext f x
  have he := congrArg C.evaluate ((h f x).trans (C.middle_apply B U gl res f x).symm)
  rw [C.evaluate_slice, C.evaluate_slice] at he
  exact he

/-- A pure tensor test identifies the inducing extension at every point
of the middle section. -/
theorem middle_value (φ : P'.A →ₗ[ℂ] P.A)
    (pure : ∀ u z, C.evaluate (U u ⊗ₜ[ℂ] z) = φ (B.evaluate (u ⊗ₜ[ℂ] z)))
    (f : (P'.induced 0).Sec) (x : G) :
    (C.middle B U gl res f).1.1 x = φ (f.1.1 x) := by
  have h : C.evaluate.comp (TensorProduct.map U.toLinearMap LinearMap.id) = φ.comp B.evaluate := by
    apply TensorProduct.ext'
    intro u z
    exact pure u z
  rw [← C.evaluate_slice, C.middle_apply, ← B.evaluate_slice f x]
  exact LinearMap.congr_fun h _

/-- If the maximal extension descends from the GL operator on the
standard quotient, the square of the two induced quotient maps commutes. -/
theorem quotient_square (E : (w.act (I.family 0)).Equiv (I.family 0))
    (pure : ∀ u z, E (e.symm (q u ⊗ₜ[ℂ] p z)) = e.symm (q (U u) ⊗ₜ[ℂ] p z))
    (f : (P'.induced 0).Sec) :
    I.identify w E (B.quotient 0 f) = C.quotient 0 (C.middle B U gl res f) := by
  have h : E.toLinearEquiv.toLinearMap.comp (e.symm.toLinearMap.comp (TensorProduct.map q p)) =
      e.symm.toLinearMap.comp ((TensorProduct.map q p).comp
        (TensorProduct.map U.toLinearMap LinearMap.id)) := by
    apply TensorProduct.ext'
    intro u z
    exact pure u z
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change E (e.symm (TensorProduct.map q p (B.slice 0 x f))) =
    e.symm (TensorProduct.map q p (C.slice 0 x (C.middle B U gl res f)))
  erw [C.middle_apply]
  exact LinearMap.congr_fun h _

end TensorQuotient
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData
open GenericIntertwining Mixed
universe g r
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B B' : Series.{g,r,0} (Parameters b k) K} {w : Lift A.D A.D}
  (L : A.IntegralData B) (R : (A.translate w).IntegralData B') (e : Fin k → ℝ)

local notation "p₀" => exponents b e 0

section
variable {E : Parabolic G} {z : Lift A.D E} {π : SmoothRep.{0,g,r} ℂ A.D.M}

theorem target_eval (hE : B'.D = E) (hr : R.change.w.rep = z.rep)
    (φ : (w.act ((A.onLine e).family 0)).Equiv π.representation)
    (f : ((B'.onLine e).induced 0).Sec) (x : G) :
    (R.target e (w := z) (π := π) rfl hE hr φ f).1.1 x =
      φ ((R.change.identify (p₀)).symm (f.1.1 x)) := by
  subst E
  have hz : z = R.change.w := by cases z; congr 1; exact hr.symm
  subst z
  rfl

end

/-- The same lift, measure and scalar on both reordering integrals allow
the inducing isomorphism to pass through the marked integral. -/
theorem reorder_square [T2Space G] [MeasurableSpace L.change.w.domain] [BorelSpace L.change.w.domain]
    [MeasurableSpace R.change.w.domain] [BorelSpace R.change.w.domain]
    (hE : B'.D = B.D) (hr : R.change.w.rep = L.change.w.rep)
    (hl : A.χ (p₀) ∈ L.Ω) (hr' : (A.translate w).χ (p₀) ∈ R.Ω)
    (vol : HEq (R.J ⟨_,hr'⟩).measure (L.J ⟨_,hl⟩).measure)
    (sc : R.scalar ⟨_,hr'⟩ = L.scalar ⟨_,hl⟩)
    (φ : (w.act ((A.onLine e).family 0)).Equiv ((A.onLine e).family 0))
    (d : ((B'.onLine e).induced 0).act.Equiv ((B.onLine e).induced 0).act)
    (he : ∀ f x, (d f).1.1 x = L.change.identify (p₀)
      (φ ((R.change.identify (p₀)).symm (f.1.1 x))))
    (f : (((A.translate w).onLine e).induced 0).Sec) :
    d (R.arrow (p₀) f) = L.arrow (p₀) ((A.onLine e).identify w φ f) := by
  let T := R.target e (w := L.change.w) (π := A.twisted (p₀)) rfl hE hr φ
  have ht (y) : d y = B.D.map (L.change.identify (p₀)) (T y) := by
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [he]
    exact congrArg (L.change.identify (p₀))
      (R.target_eval e (π := A.twisted (p₀)) (z := L.change.w) hE hr φ y x).symm
  rw [ht, L.integral (p₀) hl]
  have h := R.target_integral e (π := A.twisted (p₀)) (w := L.change.w) rfl hE hr φ hr'
    (L.J ⟨_,hl⟩) vol A.closedLevi f
  rw [sc] at h
  unfold T
  rw [h, map_smul]
  rfl

end Langlands.Endoscopy.CoTempered.MainDiagram.Series.IntegralData

open MeasureTheory Filter _root_.Topology
open scoped NNReal ENNReal

namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram
open GenericIntertwining UpperSeries
open scoped TensorProduct
universe g r v t a l
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [T2Space G] [SecondCountableTopology G]
  {K : OpenSubgroup G} {b : ℕ+} {k : ℕ} (Y : IntegralDiagram.{g,r} b k K) (e : Fin k → ℝ)
  {Z : Series.{g,r,0} (Parameters 1 0) K} {w : Lift Z.D Z.D}
  (L : Y.upper.Columns e Z w)
  (φ : (Y.w₂.act ((Y.P₂.onLine e).family 0)).Equiv ((Y.P₂.onLine e).family 0))
  (E : (w.act (Z.singleLine.family 0)).Equiv (Z.singleLine.family 0))
  (S : ∀ s, (Z.singleLine.induced s).act.IntertwiningMap ((Z.singleLine.translate w).induced s).act)

/-- The three identifications in the given inducing coordinates. -/
abbrev markedIdent := (L.regularImages S).diagram.identify ((Y.P₂.onLine e).identify Y.w₂ φ)
  (Z.singleLine.identify w E)

abbrev outerIdentification (Z : Series.{g,r,0} (Parameters 1 0) K) (w : Lift Z.D Z.D) :=
  (w.act (Z.singleLine.family 0)).Equiv (Z.singleLine.family 0)

abbrev outerOperator (Z : Series.{g,r,0} (Parameters 1 0) K) (w : Lift Z.D Z.D) :=
  ∀ s, (Z.singleLine.induced s).act.IntertwiningMap ((Z.singleLine.translate w).induced s).act

local notation "p₀" => exponents b e 0

/-- Transport the sorted inducing isomorphism through the two changes
of inducing coordinates of the reorderings. -/
def middleValue : Y.wP₁.A →ₗ[ℂ] Y.P₁.A :=
  (Y.reorder.change.identify (p₀)).toLinearEquiv.toLinearMap.comp
    (φ.toLinearEquiv.toLinearMap.comp
      (Y.reorder'.change.identify (p₀)).toLinearEquiv.symm.toLinearMap)

variable {V : Type v} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {X : Type a} [AddCommGroup X] [Module ℂ X] {W : Type l} [AddCommGroup W] [Module ℂ W]
  {q : V →ₗ[ℂ] X} {p : T →ₗ[ℂ] W} {ev : Z.singleLine.A ≃ₗ[ℂ] X ⊗[ℂ] W}
  {H : Inside (Y.P₁.onLine e) Z.singleLine} {H' : Inside (Y.wP₁.onLine e) (Z.singleLine.translate w)}
  (C : TensorQuotient H q p ev) (B : TensorQuotient H' q p ev) (U : V ≃ₗ[ℂ] V)
  (hg : ∀ m u, U (B.gl 0 m u) = C.gl 0 m (U u))
  (hs : ∀ m z, B.residual 0 m z = C.residual 0 m z)

/-- Induction of the two identifications is natural at the mark. Only
scalar and measure agreement of the reorderings and two pure tensor
tests of the inducing extensions are needed. -/
theorem tensor_natural [MeasurableSpace Y.reorder.change.w.domain]
    [BorelSpace Y.reorder.change.w.domain] [MeasurableSpace Y.reorder'.change.w.domain]
    [BorelSpace Y.reorder'.change.w.domain]
    (par : Y.wP₁.D = Y.P₁.D) (rep : Y.reorder'.change.w.rep = Y.reorder.change.w.rep)
    (hl : Y.P₂.χ (p₀) ∈ Y.reorder.Ω)
    (hr : (Y.P₂.translate Y.w₂).χ (p₀) ∈ Y.reorder'.Ω)
    (vol : HEq (Y.reorder'.J ⟨_,hr⟩).measure (Y.reorder.J ⟨_,hl⟩).measure)
    (sc : Y.reorder'.scalar ⟨_,hr⟩ = Y.reorder.scalar ⟨_,hl⟩)
    (left : L.left.quotient 0 = C.quotient 0) (right : L.right.quotient 0 = B.quotient 0)
    (one : L.atOne = C.middle B U hg hs)
    (pure : ∀ u t, C.evaluate (U u ⊗ₜ[ℂ] t) = Y.middleValue e φ (B.evaluate (u ⊗ₜ[ℂ] t)))
    (chart : ∀ u t, E (ev.symm (q u ⊗ₜ[ℂ] p t)) = ev.symm (q (U u) ⊗ₜ[ℂ] p t)) :
    (Y.markedIdent e L φ E S).Natural := by
  constructor
  · refine Series.IntegralData.reorder_square Y.reorder Y.reorder' e par rep hl hr vol sc φ
      L.atOne ?_
    rw [one]
    exact C.middle_value B U hg hs (Y.middleValue e φ) pure
  · change ∀ f, Z.singleLine.identify w E (L.right.quotient 0 f) = L.left.quotient 0 (L.atOne f)
    rw [left,right,one]
    exact C.quotient_square B U hg hs E chart

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.IntegralDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Parameter Parameter.LocalKind Langlands.Endoscopy.LocalFactor
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open BlockOrders

universe u v w z
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 6600000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {X : StarFactors.{z}} {k N : ℕ}
  {labels : Fin N → Coordinate X.b k} {ρ : MatrixRepresentation G (Fin N)}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  {B : FlagTorus a j labels ρ} [Mono ρ.hom.hom] [IsAffine M.X.left]
  {D : Frame B} {hG : IsConnectedReductive G} {π : SmoothRep.{0,u,v} ℂ (rationalPoints M)}
  {C : FlagCompact G} {e : Fin k → ℝ} {pos : ∀ d, 0 < e d} {inj : Function.Injective e}
  (H : Rectangle.{u,v,w} D hG π C e pos inj)
attribute [local instance] Wing.affine
variable (W : Wing B e) (δ : rationalCharacters W.M)
  (σ : SmoothRep.{0,u,v} ℂ (rationalPoints W.M))

local notation "Z₀" => (Wing.node W hG δ σ).series C
local notation "w₁" => Wing.lift W D hG δ σ C
local notation "I₀" => (Z₀).singleLine
attribute [local instance] measurableQuotient borelQuotient
open UpperSeries
open scoped TensorProduct
universe r t m n
set_option genSizeOf false
variable {V : Type r} [AddCommGroup V] [Module ℂ V] {T : Type t} [AddCommGroup T] [Module ℂ T]
  {A₁ : Type m} [AddCommGroup A₁] [Module ℂ A₁] {A₂ : Type n} [AddCommGroup A₂] [Module ℂ A₂]

local notation "Y" => H.diagram.upper
local notation "N₁" => H.middleFlags (X := X) W δ σ
local notation "p₁" => exponents X.b e

variable {q : V →ₗ[ℂ] A₁} {p : T →ₗ[ℂ] A₂} {ev : σ ≃ₗ[ℂ] A₁ ⊗[ℂ] A₂} {U : V ≃ₗ[ℂ] V}

namespace TensorData
variable {H W δ σ} (Q : H.TensorData (X := X) W δ σ q p ev U)
local notation "A₂₀" => (H.diagram.P₂.onLine e)
local notation "p₀" => exponents X.b e 0
local notation "L" => H.diagram.reorder
local notation "R" => H.diagram.reorder'

set_option maxHeartbeats 650000
/-- On the rational frame the three middle maps used by the general
naturality argument are precisely the ones in the long factorizations. -/
theorem natural
    (φ : (H.diagram.w₂.act ((A₂₀).family 0)).Equiv ((A₂₀).family 0))
    (E : IntegralDiagram.outerIdentification (Z₀) (w₁))
    (hl : H.diagram.P₂.χ (p₀) ∈ (L).Ω)
    (hr : (H.diagram.P₂.translate H.diagram.w₂).χ (p₀) ∈ (R).Ω)
    (vol : HEq ((R).J ⟨_,hr⟩).measure ((L).J ⟨_,hl⟩).measure)
    (sc : (R).scalar ⟨_,hr⟩ = (L).scalar ⟨_,hl⟩)
    (pure : ∀ u t, Q.left.evaluate (U u ⊗ₜ[ℂ] t) =
      H.diagram.middleValue e φ (Q.right.evaluate (u ⊗ₜ[ℂ] t)))
    (chart : ∀ u t, E (ev.symm (q u ⊗ₜ[ℂ] p t)) = ev.symm (q (U u) ⊗ₜ[ℂ] p t))
    (S : IntegralDiagram.outerOperator (Z₀) (w₁)) :
    (H.diagram.markedIdent (Z := Z₀) (w := w₁) e Q.columns φ E S).Natural := by
  refine H.diagram.tensor_natural (Z := Z₀) (w := w₁) (H := (N₁).1) (H' := (N₁).2)
    (q := q) (p := p) (ev := ev) e Q.columns φ E S Q.left Q.right U Q.gl Q.residual
    rfl H.right_rep hl hr vol sc ?_ ?_ ?_ pure chart
  · exact Q.left.quotient_eq _ (Q.first_slice 0)
  · exact Q.right.quotient_eq _ (Q.second_slice 0)
  · exact Q.left.middle_eq Q.right U Q.gl Q.residual _ Q.middle_slice

end TensorData
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
