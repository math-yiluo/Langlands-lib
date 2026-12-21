import Langlands.Endoscopy.TwistedAubert.WhittakerEmbedding
import Langlands.Representation.Classification.ZelevinskySocleGenericityProof
import Langlands.Representation.Classification.TadicSocleIndependence
import Langlands.Representation.Classification.MultisegmentSocleExhaustionProof

/-! # The generic input as the socle of its ordered cuspidal induction -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
open GeneralLinear HarmonicAnalysis Whittaker SmoothRep
open PadicField.TopologicalData Aubert Aubert.SegmentPolynomialSurjectivity

universe u v
variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
  {n : ℕ} {X Y : GLComplex.{u,v} D n}

private theorem recover (a : D.Multisegment.{max u v,u})
    (ha : ∀ Δ ∈ a, Δ.length = 1) :
    a.cuspidalContent.map D.singletonSegment = a := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons Δ a ih =>
    have h := ha Δ (Multiset.mem_cons_self _ _)
    have hΔ : D.singletonSegment Δ.base = Δ := by
      obtain ⟨ρ,k,hk⟩ := Δ
      change k = 1 at h
      subst k
      rfl
    rw [Multisegment.cuspidalContent_cons,Δ.cuspidalContent_of_length_one h,
      Multiset.map_add,Multiset.map_singleton,hΔ,ih (fun δ hd => ha δ (Multiset.mem_cons_of_mem hd))]
    exact Multiset.singleton_add _ _

variable (L : Y.Columns)

theorem singletons : ∀ Δ ∈ L.datum.multisegment, Δ.length = 1 := by
  intro Δ h
  obtain ⟨i,rfl⟩ : ∃ i, L.datum.segments i = Δ := by
    simpa only [SegmentProductDatum.multisegment,Multiset.mem_coe,List.mem_ofFn] using h
  rfl

/-- The input has exactly the cuspidal support of the proposed induction. -/
def SameSupport (X : GLComplex.{u,v} D n) (hi : (action D X.A).IsIrreducible) : Prop :=
  letI := D.topology
  SupportGrading.classSupport E D n (GeneralLinear.irreducibleIsoClass n E.Carrier X.A hi) =
    L.datum.multisegment.cuspidalContent

theorem sameSupport_of_subquotient (hi : (action D X.A).IsIrreducible)
    (h : letI := D.topology; IsSubquotient X.A Y.A) : L.SameSupport X hi := by
  let := D.topology
  exact classSupport_of_isSubquotient.{u,v} E D L.datum
    (SegmentProductDatum.ofCuspidals_hasSegmentSocles D L.ρ L.sum L.A L.represents)
    X.A hi (h.of_iso_right (SmoothRep.mkIso L.comparison))

set_option maxHeartbeats 1000000 in
theorem ordinary_embedding (hn : 0 < n)
    (ψ : letI := D.topology; UnitaryAdditiveCharacter E.Carrier)
    (hi : (action D X.A).IsIrreducible) (hs : L.SameSupport X hi)
    (hg : letI := D.topology
      HasFunctional (N := upperUnipotent n E.Carrier) (θ := entrywiseCharacter ψ.complex n)
        (action D X.A)) :
    ∃ i : (action D X.A).IntertwiningMap (action D Y.A), Function.Injective i := by
  let := D.topology
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [entrywiseCharacter_eq_standardCharacter ψ t] at hg
  have generic : IsGeneric ψ t X.A.representation :=
    ⟨hi,glFiniteLengthAdmissibility E D _ X.A X.finite,hg⟩
  obtain ⟨a,_,ha⟩ := Langlands.Classification.multisegmentSocleExhaustion.{u,v} E D _ X.A hi
  have hlen := (Langlands.Classification.zelevinskySocleGenericity.{u,max u v} E D ψ t a X.A
    ha).mp generic
  obtain ⟨d,rfl,hd⟩ := ha
  have label : IsLabel E D d.multisegment (t+1)
      (GeneralLinear.irreducibleIsoClass (t+1) E.Carrier X.A hi) :=
    ⟨X.A,hi,rfl,d,rfl,hd.isZelevinskySubrepresentation⟩
  have he : d.multisegment.cuspidalContent = L.datum.multisegment.cuspidalContent :=
    (label.classSupport E D).symm.trans hs
  have hm : d.multisegment = L.datum.multisegment := by
    rw [← recover _ hlen,he,recover _ L.singletons]
  obtain ⟨e⟩ := Langlands.Classification.orderedSegmentSocleProductIndependence.{u,v} E D d
    L.datum hd.1 L.ordered hd.2.1
    (SegmentProductDatum.ofCuspidals_hasSegmentSocles D L.ρ L.sum L.A L.represents) hm
  obtain ⟨_,_,_,i,hj⟩ := hd.isZelevinskySubrepresentation
  let f := (equivOfIso e).trans L.comparison.symm
  exact ⟨f.toIntertwiningMap.comp i,f.injective.comp hj⟩

variable {U V : GLComplex.{u,v} E.canonicalTopologicalData n}

set_option maxHeartbeats 800000 in
/-- Obtain the twisted embedding from the common support and two normalized operators. -/
theorem embedding (C : V.Columns) (hn : 0 < n)
    (ψ : letI := E.canonicalTopologicalData.topology; UnitaryAdditiveCharacter E.Carrier)
    (hi : (action E.canonicalTopologicalData U.A).IsIrreducible)
    (hs : C.SameSupport U hi) (ht : U.θ = V.θ)
    (hu : letI := E.canonicalTopologicalData.topology
      U.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n))
    (hv : letI := E.canonicalTopologicalData.topology
      V.FixesFunctional (upperUnipotent n E.Carrier) (entrywiseCharacter ψ.complex n)) :
    Nonempty (U.Embedding V) := by
  obtain ⟨ℓ,hℓ,hfix⟩ := hu
  obtain ⟨i,hj⟩ := C.ordinary_embedding hn ψ hi hs ⟨ℓ,fun h => hℓ (Subtype.ext h)⟩
  exact ⟨Embedding.ofWhittaker C hn ψ ⟨ℓ,hℓ,hfix⟩ hv hi ht i hj⟩

end Langlands.Endoscopy.TwistedAubert.GLComplex.Columns
