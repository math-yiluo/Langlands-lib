import Langlands.Endoscopy.Weighted.PairedArcs

/-! # Comparing weighted unit forms along matched sequences -/

noncomputable section
open Filter Topology Langlands.LocalField Langlands.CharZeroLocalField
open scoped Polynomial
namespace Langlands.Endoscopy.Weighted
open LogGerm OrbitalGerm Langlands.Endoscopy.SimultaneousTransfer

universe t v w e l s k b
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace LogGerm.PairedArcs
variable {I J : Type} [Fintype I] [Fintype J] {S : Finset (I → ℤ)}
  {S' : Finset (J → ℤ)} {D : J → I → ℤ} (T : PairedArcs F S S' D)
  {V : Type b} [AddCommGroup V] [Module ℂ V]
  {f : Torus F J → Module.Dual ℂ V} {g : Torus F I → Module.Dual ℂ V}
  {c d : Module.Dual ℂ V} {p q : V →ₗ[ℂ] ℂ[X]}

/-- The neighborhood on which the shifted values agree may vary with the input. -/
theorem eq_of_generic [CharZero F] (hf : T.target.Recovers f c p) (hg : T.source.Recovers g d q)
    (he : ∀ δ, GenericEq S (fun a => f (torusMap D a) δ) (fun a => g a δ)) : p = q := by
  refine LinearMap.ext fun δ => ?_
  have ha : T.source.Approximates (fun a => f (torusMap D a) δ) (p δ) := by
    simpa only [ShiftArc.Approximates, T.map] using (hf δ).2
  apply T.source.unique ha (hg δ).2
  filter_upwards [T.source.near.eventually (he δ), T.source.regular] with n hn hr
  exact hn hr

end LogGerm.PairedArcs

namespace Unramified.InducedShifts
variable {P : InducedRegular.{t,v,w,t,e,l} F} {H : InducedClasses.{t,v,w,t,e,l,s,k} P}
  (U : InducedShifts H)

/-- Endoscopic evaluation after shifting directly on the stable torus. -/
def shiftedStable (b : Torus F U.J) : Module.Dual ℂ (geometric P.B (classFilter H.q)) :=
  ((distributionTower P.tower P.aux).rE P.root P.D.coefficient).comp
    ((U.b b).onDist.comp (geometric P.B (classFilter H.q)).subtype)

variable [CharZero F]

/-- Recover each form from its own shift expansion. -/
theorem pairedRecovery (T : PairedArcs F U.S U.S' U.D) :
    (∃ p, T.target.Recovers U.shiftedStable H.endoscopicUnit p) ∧
    (∃ q, T.source.Recovers U.shiftedTransferred H.transferredUnit q) := by
  obtain ⟨ho, hst⟩ := weightedShift.{t,v,w,t}
  constructor
  · apply T.target.exists_recovers
    intro δ
    exact (hst F U.J U.S' coordinateRadius isRadius_coordinateRadius P.B
      (distributionTower P.tower P.aux) (fun a => (U.b a).onDist) δ.val
      (U.auxiliary δ.val ((H.mem_stable_iff δ.val).mp δ.prop))).2.2
        P.D.inducedElliptic P.root P.D.coefficient
  · apply T.source.exists_recovers
    intro δ
    have hmem := (orbitalSupport.{t,v,s}.2.2 P.A H.Y H.p H.ordinary _).mp
      (H.geometricTransfer δ).prop
    exact (ho F U.I U.S coordinateRadius isRadius_coordinateRadius P.A P.R U.W
      (fun a => (U.a a).onDist) U.ordinary).2 _ (U.covers _ hmem)

/-- Transfer of the shifts uses the full Levi rows, whereas the local comparison
uses their restriction to the ambient regular locus. -/
theorem shifted_eq (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (δ : geometric P.B (classFilter H.q)) :
    GenericEq U.S (fun a => U.shiftedStable (torusMap U.D a) δ)
      (fun a => U.shiftedTransferred a δ) := by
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
    C.matched F U.I U.J U.S U.D U.a U.b U.σ 1 (IsLocallyConstant.const 1) U.translatedRows
    U.continuous U.classes C.K C.emb C.G C.M C.closed C.y U.inner U.geometricAction.shiftWeights
    U.geometricAction.shiftRepresentatives).2
  filter_upwards [hS.eventually δ.prop] with a ha hroot
  obtain ⟨hequi, hcomm⟩ := ha hroot
  exact (L.eq_of_regular regularComparison hreg _ hequi).trans (congrArg Q.R.r hcomm)

/-- The regular identity identifies all polynomial coefficients on every
matched pair of admissible sequences. -/
theorem common_on_pair (hg : H.Germs)
    (hr : ∀ j, (P.sums j).endoscopic = (P.sums j).transferred)
    (T : PairedArcs F U.S U.S' U.D) :
    ∃ p, T.target.Recovers U.shiftedStable H.endoscopicUnit p ∧
      T.source.Recovers U.shiftedTransferred H.transferredUnit p := by
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := U.pairedRecovery T
  have he := T.eq_of_generic hp hq (U.shifted_eq hg hr)
  exact ⟨p, hp, he.symm ▸ hq⟩

/-- With a symmetric source arrangement the dimension bound suffices at all
residue characteristics. -/
theorem paired_iff_regular (hs : 5 < residueChar F ∨ ∀ α ∈ U.S, -α ∈ U.S) (hg : H.Germs) :
    (∃ T : PairedArcs F U.S U.S' U.D, ∃ p, T.target.Recovers U.shiftedStable H.endoscopicUnit p ∧
      T.source.Recovers U.shiftedTransferred H.transferredUnit p) ↔
    ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  constructor
  · rintro ⟨T, p, he, ht⟩
    exact H.regular_of_eq (LinearMap.ext fun δ => (he δ).1.symm.trans (ht δ).1)
  · intro hr
    let T := U.restricted.pairedArcs ((Nat.add_le_add_right U.card 1).trans_lt
      P.bound.dim_add_one_lt) hs
    exact ⟨T, U.common_on_pair hg hr T⟩

theorem eq_iff_regular (hs : 5 < residueChar F ∨ ∀ α ∈ U.S, -α ∈ U.S) (hg : H.Germs) :
    H.endoscopicUnit = H.transferredUnit ↔
    ∀ j, (P.sums j).endoscopic = (P.sums j).transferred := by
  refine ⟨H.regular_of_eq, fun hr => ?_⟩
  obtain ⟨T, p, he, ht⟩ := (U.paired_iff_regular hs hg).mpr hr
  exact LinearMap.ext fun δ => (he δ).1.symm.trans (ht δ).1

end Unramified.InducedShifts
end Langlands.Endoscopy.Weighted
