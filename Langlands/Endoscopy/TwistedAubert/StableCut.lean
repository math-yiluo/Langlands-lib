import Langlands.Endoscopy.TwistedAubert.PairedInduction
import Langlands.Endoscopy.TwistedAubert.FlagQuotients

/-! # Paired Jacquet quotients at a stable cut of the GL complex -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear Geometric Aubert.ActualCutComplex Aubert.General.GroupTransport
open InductionTransport Induction

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
  {n k : ℕ} (X : GLComplex.{u,v} D n) {s : Cuts n}

private def identify (a b : Cuts n) (h : a = b) : letI := D.topology
    Change X.θ (half D a) (half D b) (inflated D X.A a) (inflated D X.A b) →
    Change X.θ (half D b) (half D b) (inflated D X.A b) (inflated D X.A b) := by
  subst a
  exact id

/-- Identify the source and target parabolics of the unsigned transport. -/
def stableChange (hs : reflect s = s) : letI := D.topology
    Change X.θ (half D s) (half D s) (inflated D X.A s) (inflated D X.A s) :=
  letI := D.topology
  X.identify _ _ hs (change D X.θ X.A X.T X.ht X.m X.c s)

private abbrev fiber (s : Cuts n) :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  SmoothFunctions ((shape s).parabolic E.Carrier) (twist (half D s).toMonoidHom (inflated D X.A s))

private theorem identify_apply (a b : Cuts n) (h : a = b) : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    ∀ (c : Change X.θ (half D a) (half D b) (inflated D X.A a) (inflated D X.A b))
      (x : X.fiber b),
      c.pullback.toLinearEquiv (Pi.single (M := X.fiber) b x a) =
      (X.identify a b h c).pullback.toLinearEquiv x := by
  subst a
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  intro c x
  exact congrArg c.pullback.toLinearEquiv (Pi.single_eq_same (M := X.fiber) b x)

set_option maxHeartbeats 650000 in
theorem termOp_stable (hs : reflect s = s) : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    X.termOp s = (X.stableChange hs).pullback.toLinearEquiv.toLinearMap := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  exact LinearMap.ext fun x => X.identify_apply _ _ hs (change D X.θ X.A X.T X.ht X.m X.c s) x

abbrev leviRep (s : Cuts n) := Rep.of (D.normalizedJacquet (shape s) (action D X.A))

theorem inflated_smooth (s : Cuts n) : letI := D.topology
    IsSmooth (inflated D X.A s) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  exact isSmooth_comp _ ((shape s).leviProjectionContinuous E.Carrier).continuous
    (((D.normalizedJacquetFunctor (shape s)).obj X.A).isSmooth)

abbrev stableValue (hs : reflect s = s) : Module.End ℂ (X.leviRep s) :=
  letI := D.topology
  (X.stableChange hs).value.toLinearMap

variable {X} {hs : reflect s = s} {F : ObjectRepFiltration (X.leviRep s) k}
  (Q : QuotientDomains F (X.stableValue hs))

/-- Inflate the actual grade actions along the Levi projection. -/
abbrev grade (F : ObjectRepFiltration (X.leviRep s) k) (i : Fin k) :=
  (F.gradedRepresentation i).ρ.comp ((shape s).leviProjection E.Carrier)

theorem inflated_actions (Q : QuotientDomains F (X.stableValue hs)) :
    Q.flag.Actions (inflated D X.A s) (grade F) := by
  let := D.topology
  let c := X.stableChange hs
  let θ' (m : (shape s).Levi E.Carrier) := (shape s).leviProjection E.Carrier
    (subgroupEquiv X.θ c.carries ((shape s).leviInParabolic E.Carrier m))
  have ht (m : (shape s).Levi E.Carrier) (x : X.leviRep s) :
      c.value.toLinearMap ((X.leviRep s).ρ m x) = (X.leviRep s).ρ (θ' m) (c.value.toLinearMap x) := by
    have h := c.intertwines ((shape s).leviInParabolic E.Carrier m) x
    change c.value ((X.leviRep s).ρ ((shape s).leviProjection E.Carrier
      ((shape s).leviInParabolic E.Carrier m)) x) = _ at h
    rw [BlockShape.leviProjection_section] at h
    exact h
  have H := Q.actions θ' ht
  exact ⟨fun a g => H.stable a ((shape s).leviProjection E.Carrier g),
    fun a g => H.twice a ((shape s).leviProjection E.Carrier g),
    fun i g => H.quotient i ((shape s).leviProjection E.Carrier g)⟩

abbrev piece (F : ObjectRepFiltration (X.leviRep s) k) (i : Fin k) :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  Rep.of (normalizedSmoothInduced ((shape s).parabolic E.Carrier) (half D s) (grade F i))

private theorem cofinal (D : E.TopologicalData) (n : ℕ) : letI := D.topology
    ∀ K : OpenSubgroup (GeneralLinear n E.Carrier), ∃ L : OpenSubgroup (GeneralLinear n E.Carrier),
      IsCompact (L : Set (GeneralLinear n E.Carrier)) ∧ L.toSubgroup ≤ K.toSubgroup := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro K
  let L := D.generalLinearCompactOpen n K (K.isOpen.mem_nhds K.one_mem)
  exact ⟨L.1,L.2.1,L.2.2⟩

def paired (Q : QuotientDomains F (X.stableValue hs)) : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    PairedFlag (X.stableChange hs).pullback.toLinearEquiv.toLinearMap (fun i => ↥(piece F i)) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearTopologicalGroup n
  let := D.generalLinearT2Space n
  exact (inflated_actions Q).induce (X.stableChange hs) rfl (cofinal D n)
    ((shape s).isClosed_parabolic E.Carrier) (X.inflated_smooth s)

theorem paired_actions (Q : QuotientDomains F (X.stableValue hs)) : letI := D.topology
    letI := D.generalLinearTopologicalGroup n
    (paired Q).Actions (X.termRep s) (fun i => (piece F i).ρ) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let := D.generalLinearTopologicalGroup n
  let := D.generalLinearT2Space n
  exact (inflated_actions Q).induce_actions (X.stableChange hs) rfl (cofinal D n)
    ((shape s).isClosed_parabolic E.Carrier) (X.inflated_smooth s)

theorem piece_zero (F : ObjectRepFiltration (X.leviRep s) k) (i : Fin k)
    (hz : Subsingleton (F.gradedRepresentation i)) : Subsingleton (piece F i) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  exact ⟨fun f g => smoothFunctions_ext _ _ (fun _ => hz.elim _ _)⟩

/-- Comparison with the original twisted representation is required only for
fixed cells whose source intersection is full. -/
def FixedPieces (Q : QuotientDomains F (X.stableValue hs)) {B : BlockShape n}
    (e : Fin k ≃ MinimalRepresentatives B (shape s)) : Prop :=
  letI := D.topology
  letI := D.generalLinearTopologicalGroup n
  ∀ i : (paired Q).Fixed, whole (e i.val) → CommonFactors (piece F i.val)
    ((paired Q).fixedAction i) (Rep.of (action D X.A)) X.T.toLinearMap

set_option maxHeartbeats 900000 in
theorem weylFlag_of_domains (Q : QuotientDomains F (X.stableValue hs)) {B : BlockShape n}
    (e : Fin k ≃ MinimalRepresentatives B (shape s)) (u₀ : Equiv.Perm (Fin n))
    (he : ∀ i, weylDoubleCoset B (shape s) (e (Q.partner i)) =
      DoubleCoset.mk (blockWeyl (shape s)) (blockWeyl B) (Fin.revPerm * (e i).val * u₀⁻¹))
    (hz : ∀ i, ¬whole (e i) → Subsingleton (F.gradedRepresentation i))
    (hf : FixedPieces Q e) :
    Nonempty (WeylFlag (Rep.of (X.termRep s)) (X.termOp s)
      (Rep.of (action D X.A)) X.T.toLinearMap B (shape s) u₀) := by
  let := D.topology
  let := D.generalLinearTopologicalGroup n
  rw [X.termOp_stable hs]
  exact ⟨⟨k,piece F,paired Q,paired_actions Q,e,he,fun i hi => piece_zero F i (hz i hi),hf⟩⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex
