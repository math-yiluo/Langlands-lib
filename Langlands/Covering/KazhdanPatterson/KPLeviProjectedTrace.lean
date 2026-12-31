import Langlands.Covering.KazhdanPatterson.KPLeviAdelicTrace
import Langlands.BushnellKutzko.TypeHeckeJacquet
import Langlands.TraceFormula.RestrictedTensor.Projection

/-! # Passing from algebraic sections to traces on the outside fixed space -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open Langlands.Compact ClosedSemidirect TraceFormula.RestrictedTensor
open NormalizedTwoCocycle.Extension (projection)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace KPSectionRealization
variable {A Z : Type} [Group A] [AddCommGroup Z] [Module ℂ Z]
  {π : A →* (H →L[ℂ] H)} (P : KPSectionRealization π Z) (U : Subgroup A)

/-- On a finite orbit the Hilbert projection is realized by the algebraic mean. -/
theorem project [CompleteSpace H] (hi : ∀ g y, ‖π g y‖ = ‖y‖) (x : P.space)
    (hf : Finite (orbit (P.action.comp U.subtype) x)) :
    ∃ z ∈ fixedVectors P.action U, P.realize z = fixedProjection (π.comp U.subtype) (P.realize x) := by
  let τ := P.action.comp U.subtype
  have : Finite (orbit τ x) := hf
  let R := π.comp U.subtype
  let L := fixedProjection R
  let z := orbitMean τ x
  have hz : z ∈ fixedVectors P.action U := fun u => orbitMean_invariant τ x u
  have hm : P.realize z ∈ fixedSubspace R := by
    intro u
    have hu : P.action u.val z = z := hz u
    change π u.val (P.realize z) = P.realize z
    rw [← P.equivariant, hu]
  refine ⟨z,hz,?_⟩
  have hL : L (P.realize z) = L (P.realize x) := by
    apply BushnellKutzko.TypeHeckeJacquet.map_orbitMean_of_forall_eq τ
      (L.toLinearMap.comp P.realize) x (L (P.realize x))
    intro u
    change L (P.realize (P.action u.val x)) = L (P.realize x)
    rw [P.equivariant]
    exact DFunLike.congr_fun (fixedProjection_act (τ := R) (fun k y => hi k.val y) u) (P.realize x)
  exact (fixedProjection_eq_self R hm).symm.trans hL

attribute [local instance] trivialCoefficientAction
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n r : ℕ} {σ : CentralTwoCocycle (GeneralLinear (r+1) F) (rootsOfUnity n F)}
  (j : σ.Extension →* A) (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (B : GeneralLinear.BlockShape (r+1)) (ρ : Representation ℂ (leviPreimage B σ) Z)

/-- The evaluation functional intertwines the local parabolic action with
the normalized inducing action. -/
def Covariant : Prop :=
  letI := D.topology
  haveI := D.isTopologicalGroup
  haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  haveI := D.locallyCompactSpace
  let T := kpParabolicTriple σ D hn B
  ∀ (p : T.P) (x : P.space), P.eval (P.action (j p.val) x) =
    (trivialRadicalCharacter T).inducingRepresentation ρ p (P.eval x)

theorem fixedSection (hl : ∀ k ∈ D.lift.range, j k ∈ U)
    (hc : P.Covariant j D hn B ρ) {z : P.space} (hz : z ∈ fixedVectors P.action U)
    (a : A) (ha : ∀ g, Commute a (j g)) :
    IsKPLeviFixedSection D hn B ρ (P.slice j z a) := by
  constructor
  · intro p g
    have he : a * j (p.val * g) = j p.val * (a * j g) := by
      rw [map_mul,← mul_assoc,(ha p.val).eq,mul_assoc]
    unfold slice
    rw [he,map_mul,Module.End.mul_apply]
    exact hc p _
  · intro k g
    have hk : P.action (j k.val) z = z := hz ⟨j k.val,hl k.val k.property⟩
    have he : a * j (g * k.val) = (a * j g) * j k.val := by rw [map_mul,mul_assoc]
    unfold slice
    rw [he,map_mul,Module.End.mul_apply,hk]

end KPSectionRealization

namespace KPTraceCoverData.AdelicUnitaryAction
open Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)}
  (π : C.AdelicUnitaryAction H) (hV : C.IsUniformOutside V) (U : Subgroup C.datum.cocycle.Extension)
local notation "Good" => {v // v ∉ V}

/-- Realized sections with finite orbit under `U` and the normalized evaluation
law at all the good places. No right invariance of the section is imposed. -/
def inducingVectors : Set H :=
  {y | ∃ (D : C.LeviSectionFamily) (_ : D.IsDiscreteProper)
      (P : KPSectionRealization π.action D.space) (x : P.space),
    P.realize x = y ∧ Finite (orbit (P.action.comp U.subtype) x) ∧
      ∀ v : Good, P.Covariant (C.twistedEmbedding v.val) (C.tameSplit v.val (hV v).1)
        (kpFinitePlace_natCast_ne_zero (n := n) v.val) D.shape (D.action v.val)}

variable [CompleteSpace H]
  (hU : ∀ v : {w // w ∉ V}, ∀ k ∈ (C.tameSplit v.val (hV v).1).lift.range, C.twistedEmbedding v.val k ∈ U)
local notation "L" => fixedProjection (π.action.comp U.subtype)

include hU in
theorem project_inducingVectors {y : H} (hy : y ∈ π.inducingVectors hV U) :
    L y ∈ π.sectionVectors hV := by
  obtain ⟨D,hD,P,x,hxy,hf,hc⟩ := hy
  obtain ⟨z,hz,he⟩ := P.project U π.isometry x hf
  rw [← hxy]
  refine ⟨D,hD,P,z,he,?_⟩
  intro v a ha
  exact P.fixedSection U (C.twistedEmbedding v.val) (C.tameSplit v.val (hV v).1)
    (kpFinitePlace_natCast_ne_zero (n := n) v.val) D.shape (D.action v.val) (hU v) (hc v) hz a ha

include hU in
/-- Projection carries the closed span into the closed span of the fixed sections. -/
theorem project_closedSpan {y : H}
    (hy : y ∈ (Submodule.span ℂ (π.inducingVectors hV U)).topologicalClosure) :
    L y ∈ (Submodule.span ℂ (π.sectionVectors hV)).topologicalClosure := by
  let D := Submodule.span ℂ (π.inducingVectors hV U)
  let E := Submodule.span ℂ (π.sectionVectors hV)
  have hle : D ≤ E.topologicalClosure.comap (L).toLinearMap := by
    refine Submodule.span_le.mpr fun x hx => ?_
    exact E.le_topologicalClosure (Submodule.subset_span (π.project_inducingVectors hV U hU hx))
  exact D.topologicalClosure_minimal hle (E.isClosed_topologicalClosure.preimage (L).continuous) hy

include hU in
/-- The outside projection can be inserted after the intertwiner. -/
theorem projectedLeviTraceTerm [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (I T : H →L[ℂ] H) (ht : IsTraceClass T)
    (hspan : ∀ x, I (T x) ∈ (Submodule.span ℂ (π.inducingVectors hV U)).topologicalClosure) :
    KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r
      (kpLeviWordTrace (((L) ∘L I) ∘L T) (π.uniformLetters hV)) :=
  π.leviTraceTerm hV h1 hr e he ((L) ∘L I) T ht
    (fun x => π.project_closedSpan hV U hU (hspan x))

end KPTraceCoverData.AdelicUnitaryAction
end Langlands.KazhdanPatterson
