import Langlands.Endoscopy.Weighted.CommonPresentation
import Langlands.Endoscopy.Weighted.DiagramIntegralWeylProof
import Langlands.Endoscopy.Weighted.GeometricTwistCentralizerProof

/-! # The character restrictions in the common descent -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 1600000

open CentralizerArrangement.CoverCells.Heights.Measures
attribute [local instance] twistedLeviTopology

open CentralizerArrangement.CoverCells.Heights
open scoped GroupScheme.Lie.FieldLie RationalLie
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096


/-- The coefficient uses rational points of the geometric torus part
at each matching pair. -/
def GeometricNeutral (M : DiagramLeviModel C) : Prop :=
  ∀ k y x, P.L.U.diagram k y x → ∃ T, IsGeometricTorusPart B (C.coordinates.geometric x) T ∧
    P.L.U.neutral (P.L.P.ad x) = (T.comap (twistRationalMap F D.G)).map M.f.toMonoidHom

namespace GeometricNeutral
variable (hN : GeometricNeutral M)

include hN in
theorem at_match {k y x} (hx : P.L.U.diagram k y x) :
    ∃ T, IsGeometricTorusPart B (C.coordinates.geometric x) T ∧
      P.L.U.neutral (P.L.P.ad x) = T.comap C.coordinates.f := by
  obtain ⟨T, ht, he⟩ := hN k y x hx
  refine ⟨T, ht, he.trans ?_⟩
  ext a
  obtain ⟨b, rfl⟩ := M.f.surjective a
  rw [Subgroup.mem_comap, M.geometric]
  exact ⟨fun ⟨c, hc, he⟩ => M.f.injective he ▸ (show twistRationalMap F D.G c ∈ T from hc),
    fun hb => ⟨b, hb, rfl⟩⟩

include hN in
/-- Conjugation of the neutral subgroup follows from uniqueness of the
geometric torus part on the two matching pairs. -/
theorem conjugacy : P.L.NeutralConjugacy := by
  intro k y x hx a
  have hh := (P.L.U.value_ne_zero_iff y x).mpr ⟨k, hx⟩
  obtain ⟨l, hl⟩ := (P.L.U.value_ne_zero_iff y (P.L.P.conj a x)).mp (by
    rw [P.L.U.conjugate]
    exact mul_ne_zero (Units.ne_zero _) hh)
  obtain ⟨T, ht, he⟩ := hN.at_match hx
  obtain ⟨U, hu, hf⟩ := hN.at_match hl
  have heq : C.coordinates.geometric (P.L.P.conj a x) =
      B.conj (C.coordinates.f a) (C.coordinates.geometric x) := by
    rw [TwistedSpace.conj, C.coordinates.right, C.coordinates.left, map_inv]
    rfl
  rw [heq] at hu
  rw [he, hf, hu.unique (ht.conj (C.coordinates.f a))]
  ext b
  rw [Subgroup.mem_comap, geometricTwist_mem_map_conj_iff, geometricTwist_mem_map_conj_iff,
    Subgroup.mem_comap, map_mul, map_mul, map_inv, map_inv]

end GeometricNeutral

omit [CharZero F] in
/-- Nonvanishing and equivariance of a matched coefficient force
triviality on the connected subgroup in the original integral. -/
theorem InducedRegular.trivial_connected (ω : P.R.G →* ℂˣ) (hω : ω.comp P.M.subtype = P.L.ω)
    (r : P.Rep j) (t : (P.sums j).connected r) : ω t = 1 := by
  obtain ⟨_, he, k, hk, _⟩ := (P.diagrams j).2 r
  obtain ⟨b, hb, hbt⟩ := he.le t.property
  have hfix : P.L.P.conj b (P.L.p (P.index j r)) = P.L.p (P.index j r) :=
    (P.L.U.index_spec _ _ _ hk).1 hb
  have hn := (P.L.U.value_ne_zero_iff _ _).mpr ⟨k, hk⟩
  have hv := P.L.U.conjugate (P.L.q j.val) (P.L.p (P.index j r)) b
  rw [hfix] at hv
  rw [← hbt, ← MonoidHom.comp_apply, hω]
  apply Units.ext
  exact mul_right_cancel₀ hn (hv.symm.trans (one_mul _).symm)

namespace CommonTwists
universe w
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y₀ : Type w} {A₀ : TwistedSpace (rationalPoints G) Y₀} {U₀ : TwistedUnit A₀}
  {f : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {M₀ : TwistedLeviModel A₀ U₀ f} {E : TwistChart U₀ V}

/-- The ambient character agrees with the matching character on the
Levi and kills the hyperspecial subgroup and the rational image of the
simply connected cover of the derived group. -/
structure AmbientWeight (E : TwistChart U₀ V) (ω : P.R.G →* ℂˣ) : Prop where
  restrict : ω.comp P.M.subtype = P.L.ω
  compact : V.K = P.R.measure.K
  unit : ∀ k ∈ V.K, ω k = 1
  derived : ∃ (Gd Gs : GroupScheme (Spec (CommRingCat.of F))) (d : Gd ⟶ G) (π : Gs ⟶ Gd),
    IsSimplyConnectedDerivedCover d π ∧ ∀ z, ω (E.ambient (rationalPoints.map (π ≫ d) z)) = 1

namespace AmbientWeight
variable {D₀} {ω : P.R.G →* ℂˣ} (hω : AmbientWeight E ω)

include hω in
omit [CharZero F] in
theorem on_cover {K : GroupScheme (Spec (CommRingCat.of F))} (hK : IsSimplyConnected K)
    (b : K ⟶ G) (x : rationalPoints K) : ω (E.ambient (rationalPoints.map b x)) = 1 := by
  obtain ⟨_, _, d, π, hc, ht⟩ := hω.derived
  obtain ⟨g, hg⟩ := DiagramIntegralWeylProof.exists_coverLift hK b hc
  rw [← hg]
  simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using ht (rationalPoints.map g x)

include hω in
/-- A single restriction to the ambient derived cover suffices at all
twists, including when their centralizers differ. -/
theorem levelData {i : D₀.Twists} {N : D₀.Attached M₀ E i} (U₁ : N.CoverMap) :
    U₁.LevelData ω where
  compact := hω.compact
  trivial q t := InducedRegular.trivial_connected ω hω.restrict (D₀.family.classes.label ⟨i,q⟩) t
  unit := hω.unit
  cover z := by
    have h := hω.on_cover U₁.cv.isCover.isSimplyConnectedCover.isSimplyConnected
      ((U₁.cv.πD ≫ U₁.cv.d) ≫ N.point.incl) z
    change ω (E.ambient (rationalPoints.map N.point.incl (rationalPoints.map (U₁.cv.πD ≫ U₁.cv.d) z))) = 1
    simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h

end AmbientWeight
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
