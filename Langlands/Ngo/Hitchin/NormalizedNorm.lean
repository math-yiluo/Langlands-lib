import Langlands.Ngo.Hitchin.RegularNorm

/-! # From the regular norm to the marked modification formula -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
universe u v w d e f r

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

open MarkedModification RegularTorusFrame

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {H : CommGroupScheme C.left}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B}
  {a : Parameter X C (Over.mk s)} {x : Over.mk s ⟶ X}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {Z : Scheme.{u}} {ν : Z ⟶ (splitCameralCover X P π a).left}
  {z : Spec (.of k) ⟶ Z}

/-- The map to the curve over the parameter field, for any scheme over
its split cameral cover. -/
abbrev splitCurveMap (ν : Z ⟶ (splitCameralCover X P π a).left) :
    Over.mk ((ν ≫ (splitCameralCover X P π a).hom) ≫ projection X (Over.mk s)) ⟶
      Over.mk (projection X (Over.mk s)) :=
  Over.homMk (ν ≫ (splitCameralCover X P π a).hom) rfl

variable {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {L : Type d} {M : Type e} [AddCommGroup M] {N : Type u} [AddCommGroup N]
  {W : Type f} [Group W] {Θ : Type r} [Group Θ] {φ : Θ →* MulAut W}
  {H' : GroupScheme X.left} (S : DeckSections P H' φ)
  (α : SchemeAction H' T) (hπ : α.IsInvariant π)
  (ι : G →* SemidirectProduct W Θ φ) (hι : Function.Injective ι)
  (τ : G →* Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hτ : ∀ g, (τ g).asIso.hom.left ≫ ν = ν ≫ (splitCameralAction X a π S α hπ (ι g)).asIso.hom.left)
  (hα : SimplyTransitiveOver X rs π α) (hS : S.IsSplitting)
  {J K : CommGroupScheme (family X (Over.mk s)).left}
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J)
  (D : PowerCoordinates J K I) (b : Module.Basis I ℤ N) (R : RootDatum L M N)
  (ρ : Representation ℤ G N) (F : RegularTorusChart rs π P H M)
  (q : K ⟶ centralizer X H a)
  (hq : (GroupScheme.baseChange (regularTest rs ν).hom).map (CommGroupScheme.groupHom q) =
    E.regularNormMap D b R ρ F τ)

/-- A lift of a refinement provides the identity sheet. Its deck translates
and the norm on the regular open give all the required overlap data. -/
def FramedModification.ComponentLift.normSheets
    {A : FramedModification X rs π P a x t r} (U : A.ComponentLift ν z) :
    E.NormSheets D b R ρ q U.refinement.square (A.refinedChart X F a x t r U.refinement) := by
  let l : U.refinement.square.K ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom) :=
    U.refinement.square.j ≫ Over.homMk U.lift U.base
  let A' := (A.E.restrict ((Over.map a.left).map A.Q.j)).restrict
    ((Over.map a.left).map U.refinement.overlapMap)
  refine ⟨U.lift, U.base, U.openSheet, deckSheet τ (V := U.refinement.square.K)
    (l := l.left) (Over.w l), deckSheet_fst _ _, deckSheet_one _ _, ?_, ?_⟩
  · exact split_deckSheet_disjoint S α hπ ι hι τ hτ hα hS A' (l := l.left) (Over.w l)
  · exact E.isNormChart_of_regular D b R ρ F q τ hq l A' U.overlap

include hι hτ hα hS hq in
/-- A single comparison on the regular locus suffices for every framed
modification at a mark lying on the chosen open part of the normalization. -/
theorem hasMarkedNorm_of_regular [Smooth X.hom] [IsSeparated X.hom]
    [Etale (π.left ∣_ rs)] [Etale P.hom] [IsNoetherian (splitCameralCover X P π a).left]
    {Y : Scheme.{u}} {ξ : Y ⟶ (splitCameralCover X P π a).left}
    (hξ : IsCurveNormalization ξ) (i : Z ⟶ Y) [IsOpenImmersion i] (hi : ν = i ≫ ξ)
    (hz : IsSplitMark X a π (𝟙 _) t r (z ≫ ν)) :
    HasMarkedNorm X R F a x t r (splitCurveMap ν) E D b ρ q := by
  subst ν
  intro A
  obtain ⟨U⟩ := A.lift_normalized hξ i z hz
  exact ⟨U.refinement, ⟨U.normSheets S α hπ ι hι τ hτ hα hS E D b R ρ F q hq⟩⟩

end Langlands.Ngo.Hitchin
