import Langlands.Endoscopy.Weighted.DiagramArcs

/-! # Comparison from translated rows on two split centers -/

noncomputable section
open Filter Topology CategoryTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.LocalField Langlands.CharZeroLocalField
namespace Langlands.Endoscopy.Weighted.Unramified
open LogGerm OrbitalGerm

universe t v w e l s k m x y z
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {I J : Type} [Fintype I] [Fintype J]
  {P : InducedRegular.{t,v,w,t,e,l} F}

/-- Compatibility of two translations on the full Levi rows and the class space.
The source arrangement controls the move to equisingular support. -/
structure ArcTranslations (H : InducedClasses.{t,v,w,t,e,l,s,k} P)
    (S : Finset (I → ℤ)) (D : J → I → ℤ) where
  a : Torus F I → OrbitalTranslation P.A
  b : Torus F J → OrbitalTranslation P.B
  σ : Torus F J → H.C → H.C
  rows : ∀ᶠ x in 𝓝 1, TranslatedRows P.L.allRows (a x) (b (torusMap D x)) 1
  continuous : ∀ x, Continuous (σ x)
  classes : ∀ x j, H.q ((b x).index j) = σ x (H.q j)
  geometric : ∃ inner : Torus F I → (H.G ≅ H.G),
    CentralTorusShifts H.emb H.M H.y inner S (fun x => σ (torusMap D x))

namespace ArcTranslations
variable [CharZero F] {H : InducedClasses.{t,v,w,t,e,l,s,k} P}
  {S : Finset (I → ℤ)} {S' : Finset (J → ℤ)} {D : J → I → ℤ}
  (U : ArcTranslations H S D)

/-- Restrict to the ambient regular locus for the local comparison. The
neighborhood of agreement can depend on the geometric distribution. -/
theorem shifted_eq (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : Dist P.B) (hδ : H.stable.OnFiniteOrbits δ) :
    GenericEq S (fun x => (distributionTower P.tower P.aux).rE P.root P.D.coefficient
        ((U.b (torusMap D x)).onDist δ))
      (fun x => P.R.r ((U.a x).onDist (P.L.T.dualMap δ))) := by
  obtain ⟨inner, act⟩ := U.geometric
  obtain ⟨h, hv, -⟩ := inducedRegular.{t,v,w,t,0,e,l}.2.2 F Unit (fun _ => P)
  let Q := P.toRegular (h ())
  have hreg : ∀ j : Q.h.regular, Q.endoscopic (Q.B.eval j.val) = Q.transferred (Q.B.eval j.val) :=
    fun j => (hv () j).1.trans ((hr j).trans (hv () j).2.symm)
  let C := H.toClassData (h ()) H.matchedInvariants
  let _ := C.topIndex
  have hm : MatchedInvariants Q.h C.p C.q C.d := C.restricts.matchedInvariants C.matched
  let L := C.germSupports (H.localExpansions (h ()) H.matchedInvariants hg) fun c =>
    ⟨rowsNear_of_invariants hm C.d_cont c,
      detects_of_invariants denseDetection Q.h C.q_cont C.eval_cont C.dense c⟩
  have hS := (shiftTransport.{t,v,s,s,t,k} denseDetection shiftCentralizer Q.A Q.B C.levi Q.T
    C.transfer (C.restricts.dense C.dense) C.eval_cont C.C C.Y C.p C.q C.d C.q_cont C.d_cont
    C.matched F I J S D U.a U.b U.σ 1 (IsLocallyConstant.const 1) U.rows
    U.continuous U.classes C.K C.emb C.G C.M C.closed C.y inner act.shiftWeights
    act.shiftRepresentatives).2
  filter_upwards [hS.eventually ((H.mem_stable_iff δ).mpr hδ)] with a ha hroot
  obtain ⟨hequi, hcomm⟩ := ha hroot
  exact (L.eq_of_regular regularComparison hreg _ hequi).trans (congrArg Q.R.r hcomm)

/-- At a single input it suffices to have the ordinary descent space contain
its transfer and to resolve its auxiliary shifts at each node. -/
theorem compare_at (T : PairedArcs F S S' D) (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : Dist P.B) (hδ : H.stable.OnFiniteOrbits δ)
    (W : WeightedDescent P.A S)
    (hw : W.Realizes P.R (fun x => (U.a x).onDist) coordinateRadius)
    (hm : P.L.T.dualMap δ ∈ W.space)
    (ha : ∀ n, (P.aux n).ShiftData S' coordinateRadius (fun x => (U.b x).onDist) δ) :
    (distributionTower P.tower P.aux).rE P.root P.D.coefficient δ =
      P.R.r (P.L.T.dualMap δ) := by
  obtain ⟨ho, hst⟩ := weightedShift.{t,v,w,t}
  exact T.constant_eq
    ((hst F J S' coordinateRadius isRadius_coordinateRadius P.B (distributionTower P.tower P.aux)
      (fun x => (U.b x).onDist) δ ha).2.2 P.D.inducedElliptic P.root P.D.coefficient)
    ((ho F I S coordinateRadius isRadius_coordinateRadius P.A P.R W
      (fun x => (U.a x).onDist) hw).2 _ hm) (U.shifted_eq hg hr δ hδ)

/-- Ordinary and auxiliary calculations can use smaller arrangements, one per
node. The two arcs give separation for enlargement on each side. -/
theorem eq_iff_regular (T : PairedArcs F S S' D)
    (ht : ∀ c, Tendsto (fun x => U.σ x c) (𝓝 1) (𝓝 c))
    (rows : ∀ n, AuxiliaryRows (P.aux n) H.q P.L.ambient)
    (hg : (∀ g, ‖(H.ordinary.ω g : ℂ)‖ = 1) →
      (∀ n g, ‖((rows n).O.ω g : ℂ)‖ = 1) → H.Germs)
    {R : Finset (I → ℤ)} {R' : P.Y → Finset (J → ℤ)}
    (hs : R ⊆ S) (hs' : ∀ n, R' n ⊆ S')
    (ha : UnitDescent.{t,v,t,e,s,m,x,y,z} P.R H.ordinary R U.a)
    (hb : ∀ n, (rows n).UnitMotion.{t,v,t,e,s,m,x,y,z} (R' n) U.b) :
    H.endoscopicUnit = H.transferredUnit ↔
      ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  refine ⟨H.regular_of_eq, fun hr => LinearMap.ext fun δ => ?_⟩
  let _ := H.topIndex
  obtain ⟨W, hw, cover⟩ := unitDescent_common T.source.separates hs ha
  have aux (n : P.Y) := (hb n).common T.target.separates (hs' n)
  have hm := (orbitalSupport.{t,v,s}.2.2 P.A H.Y H.p H.ordinary _).mp (H.geometricTransfer δ).prop
  refine U.compare_at T (hg ha.1 (fun n => (aux n).1)) hr δ.val
    ((H.mem_stable_iff δ.val).mp δ.prop) W hw (cover _ hm) ?_
  intro n
  obtain ⟨N⟩ := (aux n).2
  exact (auxiliaryRows.{t,v,t,s}.2 F J S' P.B H.C (P.aux n) H.q P.L.ambient (rows n) U.b U.σ
    N H.q_cont H.dense H.eval_cont U.continuous U.classes ht δ.val δ.prop).2

end ArcTranslations
end Langlands.Endoscopy.Weighted.Unramified
