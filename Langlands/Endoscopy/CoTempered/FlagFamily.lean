import Langlands.Endoscopy.CoTempered.FlagComparison
import Langlands.Endoscopy.CoTempered.ChamberSections
import Langlands.Endoscopy.CoTempered.MarkedMixed
import Langlands.Endoscopy.CoTempered.MixedSpecializationProof

/-! # The mixed family from the actual chains of flag integrals -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology MeasureTheory
open Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open Langlands.Endoscopy.LocalFactor

universe g r z m n
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

section Groups
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {K : OpenSubgroup G} {k : ℕ} {e : Fin k → ℝ}

namespace FlagLiftProducts

theorem Arrow.same {A B : Inducing.{g,r} G} {X : Vertex V A} {Y : Vertex V B}
    (u v : Arrow X Y) (ha : u.a.rep = v.a.rep) (hc : u.c = v.c) (hR : u.R = v.R) :
    u.weyl = v.weyl := by
  obtain ⟨⟨g,_⟩,_,R,c⟩ := u
  obtain ⟨⟨g',_⟩,_,S,d⟩ := v
  change g = g' at ha
  change c = d at hc
  change R = S at hR
  subst g' d S
  rfl

/-- A common starting family identifies the direct Weyl data themselves. -/
def Chains.four {T : Rectangle.{g,r} G} (P : Chains V T) (h : P.Tests) (hj : P.a.R = P.s.R)
    (ha : T.reorder = P.a.weyl.op) (hb : T.long = P.b.weyl.op)
    (hc : T.bottom = P.c.weyl.op) (hs : T.sorted = P.s.weyl.op)
    (ha' : T.reorder' = P.a'.weyl.op) (hb' : T.long' = P.b'.weyl.op) : T.FourProducts := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := h
  refine ⟨P.a.weyl,P.b.weyl,P.c.weyl,P.s.weyl,P.a'.weyl,P.b'.weyl,
    (P.a.through P.b).weyl, (P.s.through P.a').weyl, P.left.weyl,
    P.a.compatible P.b h₁, (P.a.through P.b).compatible P.c h₂,
    P.s.compatible P.a' h₃, ?_, ha, hb, hc, hs, ha', hb'⟩
  rw [P.left.same P.right P.rep h₅ hj]
  exact (P.s.through P.a').compatible P.b' h₄

end FlagLiftProducts

namespace Mixed.UpperSeries.Images

/-- The maximal and refined integral tests on the same radical, with
one representative and one set of inversion fields for both normalizers. -/
structure Comparison (X : StarFactors.{z}) {U : UpperSeries.{g,r} X.b k K}
    (J : U.Images e) where
  P : Subgroup G
  M : Subgroup G
  N : Subgroup G
  outer : OuterParabolic P M N
  R : Reflection outer
  lift : J.w.rep = R.w
  levi : U.P₀.D.M = R.fine.M
  closed : IsClosed (R.fine.M : Set G)
  [meas : MeasurableSpace N]
  [borel : BorelSpace N]
  [meas₁ : MeasurableSpace R.maximalDomain]
  [borel₁ : BorelSpace R.maximalDomain]
  [meas₀ : MeasurableSpace R.refinedDomain]
  [borel₀ : BorelSpace R.refinedDomain]
  μN : Measure N
  [haar : μN.IsHaarMeasure]
  μ : SelfDualMeasure X.F (baseExtension X.F) X.ψF
  d : ℕ
  τ : LRep nonarchimedean (weilSubgroup X.F (baseExtension X.F)) d
  inv : G → InversionFields X.ψF
  clear : J.I.ClearedValues (J.I.translate J.w) J.maximal
  regular : J.I.RegularMap (J.I.translate J.w) J.maximal
  point : ℂ
  integrals : ∀ᶠ s in 𝓝 point,
    let α := X.maximalMultiplier μ τ (inv R.w) s
    let β := X.refinedMultiplier μ τ (inv R.w) s
    α ≠ 0 → β ≠ 0 → ∃ D : ChamberCoordinates.{g,r,m,n} J.diagram R s,
      D.FlatIntegrals μN (J.bottom s) α β

variable {X : StarFactors.{z}} {U : UpperSeries.{g,r} X.b k K} {J : U.Images e}
  (C : Comparison.{g,r,z,m,n} X J)

namespace Comparison

theorem realizes : ∃ W : Set ℂ, IsOpen W ∧ W.Nonempty ∧ ∀ s ∈ W,
    let α := X.maximalMultiplier C.μ C.τ (C.inv C.R.w) s
    let β := X.refinedMultiplier C.μ C.τ (C.inv C.R.w) s
    let _ := C.meas
    let _ := C.borel
    let _ := C.meas₁
    let _ := C.borel₁
    let _ := C.meas₀
    let _ := C.borel₀
    α ≠ 0 → β ≠ 0 → ∃ D : ChamberCoordinates.{g,r,m,n} J.diagram C.R s,
      D.Realizes C.μN (J.bottom s) α β := by
  let := C.meas
  let := C.borel
  let := C.meas₁
  let := C.borel₁
  let := C.meas₀
  let := C.borel₀
  obtain ⟨W, hW, ho, hp⟩ := mem_nhds_iff.mp C.integrals
  refine ⟨W, ho, ⟨C.point,hp⟩, ?_⟩
  intro s hs
  dsimp only
  intro ha hb
  obtain ⟨D, hD⟩ := hW hs ha hb
  exact ⟨D, (D.realizes_iff_flat _ _ _ _ ha hb).mpr hD⟩

include C in
theorem family (H : U.Presentations e)
    (h : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (U.rectangle p).FourProducts))
    (inj : Function.Injective (J.maximal 0)) :
    MixedFamily.{z,g,r,m,n} J.diagram J.w.rep X := by
  obtain ⟨d,hd,hn,hp⟩ := h
  exact ⟨k,e,U,H,J,d,rfl,hd,hn,fun p hi he _ => hp p he hi,
    C.P,C.M,C.N,C.outer,C.R,C.meas,C.borel,C.meas₁,C.borel₁,C.meas₀,C.borel₀,C.μN,C.haar,
    C.μ,C.d,C.τ,C.inv,rfl,C.lift,C.levi,C.closed,C.clear,C.regular,inj,C.realizes⟩

include C in
/-- Keep the prescribed bottom operator through specialization. -/
theorem atZero [T2Space G] [SecondCountableTopology G] (H : U.Presentations e)
    (h : OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty (U.rectangle p).FourProducts))
    (inj : Function.Injective (J.maximal 0)) (dual : X.ResidualDual)
    (ι : (J.diagram.compact.fiber 0).Identification) (nat : ι.Natural)
    (nz : ∃ f, (J.diagram.compact.fiber 0).left.vertical (ι.top f) ≠ 0) :
    let D := J.diagram.compact
    let F := D.fiber 0
    Commutes ι.top ι.paired F.left.vertical X.ratio ∧
      ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ D.charts.OnImage J.bottom c ∧
        ∀ f, F.right.vertical (F.sorted f) = c⁻¹ • F.maximal (F.left.vertical f) := by
  obtain ⟨d,hd,hn,hp⟩ := h
  obtain ⟨W,ho,hw,ht⟩ := C.realizes
  let := C.meas
  let := C.borel
  let := C.meas₁
  let := C.borel₁
  let := C.meas₀
  let := C.borel₀
  let := C.haar
  exact mixedSpecialization normalizedProductOn H J d hd hn (fun p hi he _ => hp p he hi)
    C.R C.μN X C.μ C.τ C.inv dual C.lift C.levi C.closed C.clear C.regular inj
    W ho hw ht ι nat nz

end Comparison
end Mixed.UpperSeries.Images
end Groups
end Langlands.Endoscopy.CoTempered.MainDiagram

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining
open Langlands.Endoscopy.LocalFactor

universe u v w
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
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
  (L : H.diagram.Chambers)

local notation "Y" => H.diagram

/-- The four local tests use only the flags traversed by the chains.
The two starting arrows use the same normalized same-Levi family. -/
def LocalProducts : Prop :=
  OffZeros (fun p => (∀ i, (p i).re = 0) →
    L.a.J p = L.s.J p ∧ (H.chains L p).Tests)

theorem products (h : H.LocalProducts L) :
    OffZeros (fun p => (∀ i, (p i).re = 0) → Nonempty ((Y).upper.rectangle p).FourProducts) := by
  apply (L.regular.and h).imp
  rintro p ⟨⟨ha,hb,hc,hs,ha',hb'⟩,h₀⟩ hi
  obtain ⟨hj,ht⟩ := h₀ hi
  refine ⟨(H.chains L p).four ht hj
    (ha.trans (congrArg WeylValue.op ?_)) (hb.trans (congrArg WeylValue.op ?_))
    (hc.trans (congrArg WeylValue.op ?_)) (hs.trans (congrArg WeylValue.op ?_))
    (ha'.trans (congrArg WeylValue.op ?_)) (hb'.trans (congrArg WeylValue.op ?_))⟩
  · exact (H.chains L p).a.weyl_eq ((Y).reorder.change.targetEquiv p)
      (fun f x => H.reorder_apply p (f.1.1 x))
  · exact (H.chains L p).b.weyl_eq ((Y).long.change.targetEquiv p)
      (fun f x => H.long_apply p (f.1.1 x))
  · exact (H.chains L p).c.weyl_eq ((Y).bottom.change.targetEquiv p)
      (fun f x => H.base_apply p (f.1.1 x))
  · exact (H.chains L p).s.weyl_eq ((Y).sorted.change.targetEquiv p)
      (fun f x => (Y).topId p (f.1.1 x))
  · exact (H.chains L p).a'.weyl_eq ((Y).reorder'.change.targetEquiv p)
      (fun f x => H.right_apply p (f.1.1 x))
  · exact (H.chains L p).b'.weyl_eq ((Y).long'.change.targetEquiv p)
      (fun f x => H.other_apply p (f.1.1 x))

variable {J : H.diagram.upper.Images e}
  (R : UpperSeries.Images.Comparison.{u,v,z,m,n} X J)

include R in
theorem mixedFamily (P : (Y).upper.Presentations e) (h : H.LocalProducts L)
    (hi : Function.Injective (J.maximal 0)) :
    MixedFamily.{z,u,v,m,n} J.diagram J.w.rep X :=
  R.family P (H.products L h) hi

include R in
/-- The quotient in the paired equation and its inverse on the long
image, with the bottom operator of the original flag rectangle. -/
theorem atZero (P : (Y).upper.Presentations e) (h : H.LocalProducts L)
    (hi : Function.Injective (J.maximal 0)) (dual : X.ResidualDual)
    (ident : (J.diagram.compact.fiber 0).Identification) (nat : ident.Natural)
    (nz : ∃ f, (J.diagram.compact.fiber 0).left.vertical (ident.top f) ≠ 0) :
    let T := J.diagram.compact
    let Z := T.fiber 0
    Commutes ident.top ident.paired Z.left.vertical X.ratio ∧
      ∃ c, ExtendsAtZero X.ratio c ∧ c ≠ 0 ∧ T.charts.OnImage J.bottom c ∧
        ∀ f, Z.right.vertical (Z.sorted f) = c⁻¹ • Z.maximal (Z.left.vertical f) :=
  R.atZero P (H.products L h) hi dual ident nat nz

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus.Frame.Rectangle
