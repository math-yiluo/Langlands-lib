import Langlands.Endoscopy.Tempered.FiniteSelectionStatement
import Langlands.Endoscopy.Tempered.PacketOrbitsStatement
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.Tempered.PacketReturnStatement
import Langlands.Endoscopy.Generic.OuterExpansion

noncomputable section
set_option maxHeartbeats 3000000
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open Generic.ClassicalPacket

universe u v w i g r o a j x k s t b l q h j' b' v' e' p' o' k' l' t'

namespace TablePlace
variable (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H]

/-- The fixed classes and operators of a connected Levi, with Whittaker
data on the Levi, connected group and ambient group. -/
structure SelectedSource where
  par : Parabolic P.H
  lift : Lift par par
  I : Type j
  [finite : Fintype I]
  ρ : CharacterFamily.{g,j,x} par.M I
  intertwine : ∀ d : FixedClass ρ lift.levi.toMulEquiv,
    (par.ind (ρ.rep d.val)).IntertwiningMap (par.ind (lift.act (ρ.rep d.val)))
  pairing : ∀ d : FixedClass ρ lift.levi.toMulEquiv, (lift.act (ρ.rep d.val)).Equiv (ρ.rep d.val)
  U : Subgroup P.H
  χ : U →* ℂˣ
  M : Subgroup par.M
  ξ : M →* ℂˣ
  N : Subgroup (P.B.group P.x).X
  η : N →* ℂˣ
  equiv : U ≃* N
  align : ∀ n, (equiv n).val = (n.val : (P.B.group P.x).X) ∧ η (equiv n) = χ n
  param : Type t
  labels : I → param → ℂ

attribute [instance] SelectedSource.finite

namespace SelectedSource
variable {P} (S : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})

abbrev Y := fixedInduction S.par.P S.par.split.projection S.par.half S.ρ S.lift.levi.toMulEquiv

abbrev T (d : FixedClass S.ρ S.lift.levi.toMulEquiv) :=
  S.lift.selfMap (S.ρ.rep d.val) (S.intertwine d) (S.pairing d)

/-- Inputs for heredity and the action on the selected induction. The
Whittaker equation here is for the full table operators. -/
structure Conditions : Prop where
  closed : IsClosed (S.par.P : Set P.H)
  unipotent : IsClosed (S.U : Set P.H)
  compact : ∃ K : Set P.H, IsCompact K ∧ ∀ x : P.H,
    ∃ p : S.par.P, ∃ y ∈ K, (p : P.H) * y = x
  limit : Jacquet.Localization.IsLimitOfCompactSubgroups S.U
  kernel : IsOpen (S.χ.ker : Set S.U)
  geometry : HeredityGeometry S.par.P S.U S.par.split.projection S.par.half S.χ S.M S.ξ
  smooth : ∀ d, IsSmooth ((S.ρ.rep d).comp S.par.split.projection)
  multiplicity : ∀ d, Nontrivial (functionals S.M S.ξ (S.ρ.rep d)) →
    Module.finrank ℂ (functionals S.M S.ξ (S.ρ.rep d)) = 1
  strong : SmoothStrong S.M S.ξ S.ρ.rep S.labels
  fixed : ∀ d, Nontrivial (functionals S.M S.ξ (S.ρ.rep d)) →
    Nonempty ((S.lift.act (S.ρ.rep d)).Equiv (S.ρ.rep d))
  cofinal : ∀ K : OpenSubgroup (P.R.linear.Levi P.p),
    ∃ L : OpenSubgroup (P.R.linear.Levi P.p),
      IsCompact (L : Set (P.R.linear.Levi P.p)) ∧ L ≤ K
  selection : FiniteLocal.Selection.{u,v,w,i,g,r,o,a,b,l,q,j,max g x} P S.Y S.T
  equation : ∀ (c : P.p.Class) (ℓ : functionals S.N S.η (P.R.ind P.p c)) y,
    ℓ.val (P.R.selfMap P.p P.z c y) = ℓ.val y

end SelectedSource

/-- Ordered endoscopic packets with their actual charts and Haar measures. -/
structure SelectedTarget where
  F : Type
  [field : Field F]
  [charZero : CharZero F]
  [value : ValuativeRel F]
  [topology : TopologicalSpace F]
  [localField : IsNonarchimedeanLocalField F]
  left : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j',b',h,v',e'}
    F P.B.S P.pair.split.pos.param
  right : Generic.ClassicalPacket.{u,v,w,i,g,max g (r+1),o,j',b',h,v',e'}
    F P.B.S P.pair.split.neg.param
  pos : left.full left.w₀ = P.pair.posPacket
  neg : right.full right.w₀ = P.pair.negPacket
  product : ProductData left right
  first : Generic.TableChart P.B left left.w₀
  second : Generic.TableChart P.B right right.w₀
  B : Type p'
  [finite : Fintype B]
  U : B → Subgroup (left.G × right.G)
  χ : ∀ d, U d →* ℂˣ
  param : Type t'
  [one : One param]
  labels : B → left.Q.I × right.Q.I → param → ℂ
  weight : ∀ d j, labels d j 1 = 1
  strong : ∀ d, SmoothStrong (U d) (χ d) (product.characters left right).rep (labels d)

attribute [instance] SelectedTarget.field SelectedTarget.charZero SelectedTarget.value
  SelectedTarget.topology SelectedTarget.localField SelectedTarget.finite SelectedTarget.one

namespace SelectedTarget
variable {P} (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h,j',b',v',e',p',t'})

abbrev σ := X.product.characters X.left X.right
abbrev μ := X.left.μ.prod X.right.μ
abbrev matchTest := P.chartMatches (factorChart P.positiveGroup P.negativeGroup X.first.β X.second.β)
abbrev projected := P.projectedMatch X.first.c X.second.c X.matchTest
abbrev stable := X.σ.weighted X.μ (fun _ => 1)

end SelectedTarget

variable {P} (S : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})
    (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h,j',b',v',e',p',t'})

/-- The local comparison before averaging. -/
def SelectedTest : Prop :=
  ∃ (split : ∀ d, Splitting.{g,max g x,s,k} (S.Y d))
    (regular : RegularTest.{g,h,max j k,j',s,v',o',p',k',l'} P.haar X.μ
      (occurrenceFamily split) X.σ X.matchTest S.U S.χ X.U X.χ)
    (source : SchwartzBruhat regular.Y →ₗ[ℂ] SchwartzBruhat regular.Y)
    (left right : SchwartzBruhat regular.Z →ₗ[ℂ] SchwartzBruhat regular.Z),
    OuterCompatible regular.A P.c source ∧
    OuterCompatible regular.B (productAut X.first.c (.refl _)) left ∧
    OuterCompatible regular.B (productAut (.refl _) X.second.c) right

abbrev SelectedSource.op (adm : ∀ d, IsAdmissible (S.Y d)) := operatorSum P.haar S.Y adm S.T

/-- The two comparisons at the same scalar and with the ambient source index. -/
def SelectedWeak (adm : ∀ d, IsAdmissible (S.Y d)) (z : ℂ) : Prop :=
  Proportional X.projected (S.op adm) X.stable z ∧
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    ∀ f, P.B.S.Support (P.B.P P.x) s f → ∀ h, (P.D.E P.x s).Matches f h →
      (P.D.E P.x s).value h = z * P.R.value P.p P.z f

end TablePlace

/-- Remove the common scalar on the selected connected induction and on
the supported tests of the original table. -/
def SelectedSupportStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [LocallyCompactSpace P.H] [P.haar.IsHaarMeasure]
    [NonarchimedeanGroup P.H] (S : P.SelectedSource.{u,v,w,i,g,r,o,a,j,x,t})
    (X : P.SelectedTarget.{u,v,w,i,g,r,o,a,h,j',b',v',e',p',t'})
    (adm : ∀ d, IsAdmissible (S.Y d)),
    S.Conditions.{u,v,w,i,g,r,o,a,j,x,t,b,l,q} →
    TablePlace.SelectedTest.{u,v,w,i,g,r,o,a,j,x,k,s,t,h,j',b',v',e',p',o',k',l',t'} S X →
    ∀ z, TablePlace.SelectedWeak S X adm z →
      z = 1 ∧ (∀ f f', X.projected f f' → X.stable f' = S.op adm f) ∧
      (∃ f, f ≠ 0 ∧ S.op adm f = 1) ∧ InducedLabels.Supported P.R P.p P.z

end Langlands.Endoscopy.Tempered
