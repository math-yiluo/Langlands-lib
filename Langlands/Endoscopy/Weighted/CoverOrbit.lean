import Langlands.Endoscopy.Weighted.CoverJordan

/-! # Group orbit measures attached to a Lie class chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie CentralProjection
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer _root_.Topology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k a b d e l s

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
  {Q : InducedRegular.{a,b,d,u,e,l} F} {B₀ : Alignment X₀ (Q := Q) (J := J)}
  {q : Q.L.rows.regular} {S : SurvivingClasses Q q J} {y : Fin n} {x : J y}

open CharZeroLocalField
attribute [local instance] centralizerFinite centralizerTopGroup centralizerMeasurable centralizerBorel

variable {V : TwistedUnit Q.R.space} {E : TwistChart U V} {R : ClassChart B₀ y x}

/-- Original and conjugated group orbit measures, with the latter normalized
by the Lie stabilizer in the centralizer of the prime-to-residue-characteristic part. -/
structure OrbitPair (S : SurvivingClasses Q q J) (E : TwistChart U V)
    (R : ClassChart B₀ y x) where
  original : OrbitMeasure Q.R.measure.μ (S.original ⟨y,x⟩)
  moved : OrbitMeasure Q.R.measure.μ (S.moved ⟨y,x⟩)
  transport : MeasurePreserving (S.shift ⟨y,x⟩) original.dh moved.dh
  push : moved.dh.map Subtype.val = R.orbit.dh.map
    (fun t : stabilizer (rationalPoints P.D) R.Y => E.ambient (rationalPoints.map P.incl t))

namespace OrbitPair

private theorem map_inverse {K K' : Type*} [Group K] [Group K']
    [TopologicalSpace K] [TopologicalSpace K'] [MeasurableSpace K] [MeasurableSpace K']
    [BorelSpace K] [BorelSpace K'] (f : K ≃ₜ* K') (m : Measure K') :
    (m.map f.symm).map f = m := by
  have hf : Measurable f := f.continuous.measurable
  have hg : Measurable f.symm := f.symm.continuous.measurable
  rw [Measure.map_map hf hg,
    show f ∘ f.symm = id from funext f.apply_symm_apply, Measure.map_id]

include T E in
private theorem right : Q.R.measure.μ.IsMulRightInvariant := by
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := Q.R.measure.haar
  have := E.ambient.symm.isHaarMeasure_map Q.R.measure.μ
  have := haar_right T.isConnectedReductive_ambient (Q.R.measure.μ.map E.ambient.symm)
  have hh := isMulRightInvariant_map E.ambient (Q.R.measure.μ.map E.ambient.symm)
  rwa [map_inverse] at hh

private theorem fromSubgroup {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [BorelSpace K] (H : Subgroup Q.R.G) (hc : IsClosed (H : Set Q.R.G))
    (hr : Q.R.measure.μ.IsMulRightInvariant) (f : K ≃ₜ* H) (m : Measure K) [m.IsHaarMeasure]
    [m.IsMulRightInvariant] : ∃ n : OrbitMeasure Q.R.measure.μ H, n.dh = m.map f := by
  have := Q.top.t2
  have := Q.top.lc
  have := Q.top.sc
  have := Q.R.measure.haar
  have : LocallyCompactSpace H := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology H := hc.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  have := f.isHaarMeasure_map m
  have := isMulRightInvariant_map f m
  have : Q.R.measure.μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  have : (m.map f).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  obtain ⟨ν, hh⟩ := compatibleMeasureExists H hc Q.R.measure.μ (m.map f)
  exact ⟨⟨hc, m.map f, ν, hh⟩, rfl⟩

private theorem original_closed (z : Σ y, J y) (hc : IsClosed (S.moved z : Set Q.R.G)) :
    IsClosed (S.original z : Set Q.R.G) := by
  have he : (S.original z : Set Q.R.G) =
      (fun t => (S.g z)⁻¹ * t * S.g z) ⁻¹' (S.moved z : Set Q.R.G) := by
    ext g
    constructor
    · intro hg
      exact (S.shift z ⟨g,hg⟩).property
    · intro hg
      have ht := ((S.shift z).symm ⟨_, hg⟩).property
      change S.g z * ((S.g z)⁻¹ * g * S.g z) * (S.g z)⁻¹ ∈ S.original z at ht
      rwa [← mul_assoc, mul_inv_cancel_right, mul_inv_cancel_left] at ht
  rw [he]
  exact hc.preimage (by fun_prop)

private theorem atMoved (he : S.moved ⟨y,x⟩ = (stabilizer (rationalPoints P.D) R.Y).map
    (E.ambient.toMonoidHom.comp (rationalPoints.map P.incl))) :
    ∃ n : OrbitMeasure Q.R.measure.μ (S.moved ⟨y,x⟩), n.dh.map Subtype.val = R.orbit.dh.map
      (fun t : stabilizer (rationalPoints P.D) R.Y => E.ambient (rationalPoints.map P.incl t)) := by
  let f := rationalPoints.map P.incl
  let I := (stabilizer (rationalPoints P.D) R.Y).map f
  have hi : I.map E.ambient.toMonoidHom = S.moved ⟨y,x⟩ := (Subgroup.map_map _ _ _).trans he.symm
  have hc : IsClosed (I : Set (rationalPoints G)) := P.closed_embedding.isClosedMap _ R.orbit.closed
  have hc' : IsClosed (S.moved ⟨y,x⟩ : Set Q.R.G) := by
    rw [← hi]
    exact E.ambient.toHomeomorph.isClosedMap _ hc
  let k : stabilizer (rationalPoints P.D) R.Y ≃ₜ* I :=
    subgroupEquiv f P.closed_embedding.isEmbedding rfl
  have ht (g : rationalPoints G) : E.ambient g ∈ S.moved ⟨y,x⟩ ↔ g ∈ I := by
    rw [← hi]
    constructor
    · rintro ⟨t, ht, heq⟩
      exact E.ambient.injective heq ▸ ht
    · exact fun hg => ⟨g, hg, rfl⟩
  let b := k.trans (subgroupContinuousMulEquiv E.ambient I _ ht)
  obtain ⟨n, hn⟩ := fromSubgroup _ hc' (right (E := E) (T := T)) b R.orbit.dh
  refine ⟨n, ?_⟩
  have hb : Measurable b := b.continuous.measurable
  rw [hn, Measure.map_map measurable_subtype_coe hb]
  rfl

end OrbitPair

include E in
set_option maxHeartbeats 750000 in
/-- Both quotient measures can be taken from the Lie orbit used by the class chart. -/
theorem JordanPoint.exists_pair (D : JordanPoint S E R) (h : HasExponentialDecomposition T i j)
    (A : CentralizerArrangement.{u,v,w,w'} L) : Nonempty (OrbitPair S E R) := by
  obtain ⟨m, hm⟩ := OrbitPair.atMoved (E := E) (R := R) (S := S) (D.moved h A)
  let f := S.shift ⟨y,x⟩
  have hc := OrbitPair.original_closed (S := S) _ m.closed
  obtain ⟨n, hn⟩ := OrbitPair.fromSubgroup _ hc (OrbitPair.right (E := E) (T := T)) f.symm m.dh
  refine ⟨⟨n, m, ⟨f.continuous.measurable, ?_⟩, hm⟩⟩
  rw [hn]
  exact OrbitPair.map_inverse f m.dh

end CentralizerArrangement.CoverCells.Heights.Measures
end Langlands.Endoscopy.Weighted
