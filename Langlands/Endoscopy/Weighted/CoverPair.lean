import Langlands.Endoscopy.Weighted.CoverOriginal
import Langlands.Endoscopy.Weighted.CoverAgreement
import Langlands.Endoscopy.Weighted.CoverJordanInclusions

/-! # Normalized orbit pairs for an intermediate Levi centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d s

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace CentralizerArrangement.CoverCells.Heights.Measures

open Langlands.Endoscopy.Weighted.Unramified ActionOrbital
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {X₀ : Cv.Representatives.{u,v,w,k}} {n : ℕ} {J : Fin n → Type s}
  {Q : InducedRegular.{a,b,d,u,w',u} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

namespace OrbitPair

/-- A topological identification of stabilizers realizing the connected
subgroup used in the component index. -/
structure Transport (S : SurvivingClasses Q q J) (E : TwistChart U V)
    (R : ClassChart B₀ y x) where
  e : stabilizer (rationalPoints P.D) R.Y ≃ₜ* S.moved ⟨y,x⟩
  value : ∀ t, (e t).val = E.ambient (rationalPoints.map P.incl t)
  closed : IsClosed (S.moved ⟨y,x⟩ : Set Q.R.G)

namespace Transport
variable (d : Transport S E R)

include d in
theorem closed_original : IsClosed (S.original ⟨y,x⟩ : Set Q.R.G) := by
  let g := S.g ⟨y,x⟩
  have he : (S.original ⟨y,x⟩ : Set Q.R.G) =
      (fun t => g⁻¹ * t * g) ⁻¹' (S.moved ⟨y,x⟩ : Set Q.R.G) := by
    ext t
    refine ⟨fun ht => (S.shift ⟨y,x⟩ ⟨t,ht⟩).property, fun ht => ?_⟩
    have hm := ((S.shift ⟨y,x⟩).symm ⟨_, ht⟩).property
    change g * (g⁻¹ * t * g) * g⁻¹ ∈ S.original ⟨y,x⟩ at hm
    rwa [← mul_assoc, mul_inv_cancel_left, mul_inv_cancel_right] at hm
  rw [he]
  exact d.closed.preimage (by fun_prop)

include T E in
private theorem quotient (K : Subgroup Q.R.G) (hK : IsClosed (K : Set Q.R.G))
    (m : Measure K) [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ∃ n : OrbitMeasure Q.R.measure.μ K, n.dh = m := by
  have := Q.top.t2
  have := Q.top.lc
  have := Q.top.sc
  have := Q.R.measure.haar
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := E.ambient.symm.isHaarMeasure_map Q.R.measure.μ
  have := haar_right T.isConnectedReductive_ambient (Q.R.measure.μ.map E.ambient.symm)
  have hi := isMulRightInvariant_map E.ambient (Q.R.measure.μ.map E.ambient.symm)
  have hf : Measurable E.ambient := E.ambient.continuous.measurable
  have hg : Measurable E.ambient.symm := E.ambient.symm.continuous.measurable
  rw [Measure.map_map hf hg, show E.ambient ∘ E.ambient.symm = id from
    funext E.ambient.apply_symm_apply, Measure.map_id] at hi
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology K := hK.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have : Q.R.measure.μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : m.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν, hh⟩ := compatibleMeasureExists K hK Q.R.measure.μ m
  exact ⟨⟨hK, m, ν, hh⟩, rfl⟩

include d in
set_option maxHeartbeats 900000 in
theorem exists_pair : ∃ O : OrbitPair S E R, O.moved.dh = R.orbit.dh.map d.e := by
  have := d.e.isHaarMeasure_map R.orbit.dh
  have := isMulRightInvariant_map d.e R.orbit.dh
  obtain ⟨m, hm⟩ := quotient (T := T) (E := E) _ d.closed (R.orbit.dh.map d.e)
  let f := S.shift ⟨y,x⟩
  have := f.symm.isHaarMeasure_map m.dh
  have := isMulRightInvariant_map f.symm m.dh
  obtain ⟨n, hn⟩ := quotient (T := T) (E := E) _ d.closed_original (m.dh.map f.symm)
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable f.symm := f.symm.continuous.measurable
  have he : Measurable d.e := d.e.continuous.measurable
  refine ⟨⟨n, m, ⟨hf, ?_⟩, ?_⟩, hm⟩
  · rw [hn, Measure.map_map hf hg,
      show f ∘ f.symm = id from funext f.apply_symm_apply, Measure.map_id]
  · rw [hm, Measure.map_map measurable_subtype_coe he]
    exact congrArg (fun e => R.orbit.dh.map e) (funext d.value)

include d in
theorem standard (O : OrbitPair S E R) (h : CompactUnit R.orbit.dh) :
    CompactUnit O.original.dh ∧ CompactUnit O.moved.dh := by
  obtain ⟨O', h'⟩ := d.exists_pair
  have hm : CompactUnit O.moved.dh := by rw [O.unique O', h']; exact h.map d.e
  refine ⟨?_, hm⟩
  let f := S.shift ⟨y,x⟩
  have hf : O.original.dh.map f = O.moved.dh := O.transport.map_eq
  have h₀ := hm.map f.symm
  have hg : Measurable f := f.continuous.measurable
  have hk : Measurable f.symm := f.symm.continuous.measurable
  rwa [← hf, Measure.map_map hk hg,
    show f.symm ∘ f = id from funext f.symm_apply_apply, Measure.map_id] at h₀

end Transport
end OrbitPair

namespace JordanPointWithInclusions

variable (Y : JordanPointWithInclusions S E R) (h : HasExponentialDecomposition T i j)
  (A : CentralizerArrangement.{u,v,w,w'} L)

include Y h A in
set_option maxHeartbeats 800000 in
theorem transport : Nonempty (OrbitPair.Transport S E R) := by
  let f := rationalPoints.map P.incl
  let I := (stabilizer (rationalPoints P.D) R.Y).map f
  have hi : I.map E.ambient.toMonoidHom = S.moved ⟨y,x⟩ :=
    (Subgroup.map_map _ _ _).trans (Y.moved h A).symm
  have hc : IsClosed (I : Set (rationalPoints G)) := P.closed_embedding.isClosedMap _ R.orbit.closed
  have ht (g : rationalPoints G) : E.ambient g ∈ S.moved ⟨y,x⟩ ↔ g ∈ I := by
    rw [← hi]
    exact ⟨fun ⟨t, ht, he⟩ => E.ambient.injective he ▸ ht, fun hg => ⟨g, hg, rfl⟩⟩
  let k : stabilizer (rationalPoints P.D) R.Y ≃ₜ* I :=
    subgroupEquiv f P.closed_embedding.isEmbedding rfl
  refine ⟨k.trans (subgroupContinuousMulEquiv E.ambient I _ ht), fun _ => rfl, ?_⟩
  rw [← hi]
  exact E.ambient.toHomeomorph.isClosedMap _ hc

include Y h A in
theorem exists_pair : Nonempty (OrbitPair S E R) := by
  obtain ⟨d⟩ := Y.transport h A
  exact ⟨d.exists_pair.choose⟩

end JordanPointWithInclusions
end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
