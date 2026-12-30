import Langlands.Endoscopy.Nonstandard.GivenLaurentFamilies
import Langlands.Endoscopy.Weighted.OrdinaryAmbientCenter
import Langlands.Endoscopy.Weighted.LieSectionCentralizer
import Langlands.Endoscopy.Weighted.LieSectionIntegralProof
import Langlands.Ngo.LieSectionCoordinatesProof
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # The unit sum of a Levi family as an ambient stable Lie integral -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Topology MulAction
open Langlands.GroupScheme Langlands.GroupScheme.Lie Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.GaloisCocycle
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration Langlands.Ngo
open Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
open Langlands.Endoscopy.Weighted
open StableOrbit TwistedConjugacy ActionOrbital GeometricLie RationalLie LocalGalois.Separable

set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] RelativeVector.affine

private theorem compatible_congr {R : Type*} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [MeasurableSpace R] [BorelSpace R] {H : Subgroup R} [MeasurableSpace H] [BorelSpace H]
    [MeasurableMul H] {dg : Measure R} {ds dt : Measure H} [ds.IsMulRightInvariant]
    [dt.IsMulRightInvariant] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    {ν : Measure (LeftQuotient H)} (hm : IsCompatible H dg ds ν) (he : ds = dt) :
    IsCompatible H dg dt ν := by
  subst dt
  exact hm

private theorem map_transport {A B H : Type*} [Group A] [Group B] [Group H]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace H]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace H]
    [BorelSpace A] [BorelSpace B] [BorelSpace H] (e : A ≃ₜ* B) (f : A ≃ₜ* H)
    (dt : Measure A) : dt.map f = (dt.map e).map (e.symm.trans f) := by
  have he : Measurable (e : A → B) := e.continuous.measurable
  have hf : Measurable (e.symm.trans f : B → H) := (e.symm.trans f).continuous.measurable
  rw [Measure.map_map hf he]
  exact congrArg (fun g => dt.map g) (funext fun t => by
    simp only [Function.comp_apply, ContinuousMulEquiv.trans_apply, e.symm_apply_apply])

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {J : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine J.X.left]

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
local instance : MeasurableSpace (rationalPoints G) := borel _
local instance : BorelSpace (rationalPoints G) := ⟨rfl⟩
local instance : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
local instance : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology F J.X
local instance : MeasurableSpace (rationalPoints J.toGrp) := borel _
local instance : BorelSpace (rationalPoints J.toGrp) := ⟨rfl⟩
local instance [LocallyOfFiniteType J.X.hom] : IsTopologicalGroup (rationalPoints J.toGrp) :=
  rationalPoint_isTopologicalGroup F J.toGrp

/-- Abstract the family of representatives so that replacing all of them
at once also replaces the dependent family of quotient spaces. -/
private def UnitFormula [LocallyOfFiniteType J.X.hom] (B : IntegralModel ↥𝒪[F] F G)
    {C : Type} [Finite C] (p : C → Space G)
    (dt : pointMeasure J) [dt.IsHaarMeasure] (z : ℂ) : Prop :=
  let H := fun c => stabilizer (rationalPoints G) (p c)
  letI : ∀ c, MeasurableSpace (LeftQuotient (H c)) := fun _ => borel _
  letI : ∀ c, BorelSpace (LeftQuotient (H c)) := fun _ => ⟨rfl⟩
  ∀ (ν : ∀ c, Measure (LeftQuotient (H c))),
    (∀ c, ∃ e : rationalPoints J.toGrp ≃ₜ* H c,
      letI := isMulRightInvariant_map e dt
      IsCompatible (H c) (groupHaar B) (dt.map e) (ν c)) →
    letI := Fintype.ofFinite C
    (∑ c, orbitalIntegral (rationalPoints G) (p c) (ν c) (unitTest (lattice B))) = z

private def pointEquiv {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine T.X.left]
    (a : T.toGrp ≅ J.toGrp) : rationalPoints T.toGrp ≃ₜ* rationalPoints J.toGrp where
  toMulEquiv := rationalPoints.mapEquiv a
  continuous_toFun := continuous_rationalPointMap F a.hom.hom.hom
  continuous_invFun := continuous_rationalPointMap F a.inv.hom.hom

private theorem reindex [LocallyOfFiniteType J.X.hom] (B : IntegralModel ↥𝒪[F] F G)
    {C C' : Type} [Finite C] [Finite C'] (e : C' ≃ C) (p : C → Space G)
    {dt : pointMeasure J} [dt.IsHaarMeasure] {z : ℂ}
    (h : UnitFormula (J := J) B (fun c => p (e c)) dt z) : UnitFormula (J := J) B p dt z := by
  intro ν hν
  let : ∀ c, MeasurableSpace (LeftQuotient (stabilizer (rationalPoints G) (p c))) :=
    fun _ => borel _
  let : ∀ c, BorelSpace (LeftQuotient (stabilizer (rationalPoints G) (p c))) :=
    fun _ => ⟨rfl⟩
  have he := h (fun c => ν (e c)) (fun c => hν (e c))
  let := Fintype.ofFinite C
  let := Fintype.ofFinite C'
  exact (Equiv.sum_comp e (fun c => orbitalIntegral (rationalPoints G) (p c)
    (ν c) (unitTest (lattice B)))).symm.trans he

section
local notation "K" => SeparableClosure F

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Use the actual endpoints of the Levi representatives to choose the
transporters in the ambient group. -/
private theorem ambientClasses {C : Type} (x : Space G) (p : C → Space G)
    (hp : LieOrbitRepresentatives (rationalPoints G) (rationalStableOrbit (extend K G x)) p) :
    ∃ (E : RationalClasses (Points K G) (extend K G x) ≃ C)
      (A : LieClassPoints (Points K G) (extend K G x)),
      ∀ c, endpoint K G x (A.repr c) = p (E c) := by
  have hex (c : C) : ∃ t : Transporter (Points K G) (extend K G x), endpoint K G x t = p c := by
    obtain ⟨g, hg⟩ := hp.mem c
    change g • (extend K G x).val = (extend K G (p c)).val at hg
    let t : Transporter (Points K G) (extend K G x) :=
      ⟨g, by rw [hg]; exact (extend K G (p c)).property⟩
    refine ⟨t, (fixedEquiv K G).injective (Subtype.ext ?_)⟩
    exact (extend_endpoint K G x t).trans hg
  choose t ht using hex
  let f := fun c => rationalClass (Points K G) (extend K G x) (t c)
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      obtain ⟨m, hm⟩ := (rationalClass_eq_iff K G x (t c) (t d)).mp h
      rw [ht, ht] at hm
      exact (hp.separates d c ⟨m, hm⟩).symm
    · intro z
      let a := classTransporter (Points K G) (extend K G x) z
      have hmem : endpoint K G x a ∈ rationalStableOrbit (extend K G x) :=
        ⟨a.val, (extend_endpoint K G x a).symm⟩
      obtain ⟨c, m, hm⟩ := hp.covers _ hmem
      refine ⟨c, Eq.trans ?_ (rationalClass_classTransporter z)⟩
      symm
      exact (rationalClass_eq_iff K G x a (t c)).mpr ⟨m, by rw [ht]; exact hm⟩
  let e := Equiv.ofBijective f hf
  exact ⟨e.symm, ⟨fun z => t (e.symm z), fun z => e.apply_symm_apply z⟩, fun z => ht _⟩

end

/-- Compare the ordinary unit sum in the actual Levi embedding by indexing
ambient section classes with the Levi representatives. -/
theorem ambientUnitSection : AmbientUnitSectionStatement := by
  intro F _ _ _ _ Γ _ _ D π ρ S C V _ _ _ l U I Z b X A J _ _ hJ φ y dt hdt hu
  obtain ⟨f, hm⟩ := hu
  let : TopologicalSpace (rationalPoints A.T.toGrp) := rationalPointTopology F A.T.X
  let : MeasurableSpace (rationalPoints A.T.toGrp) := borel _
  let : BorelSpace (rationalPoints A.T.toGrp) := ⟨rfl⟩
  let a : A.T.toGrp ≅ J.toGrp := ⟨CommGroupScheme.groupHom φ.hom, CommGroupScheme.groupHom φ.inv,
    congrArg Additive.toMul φ.hom_inv_id, congrArg Additive.toMul φ.inv_hom_id⟩
  let j := a.symm ≪≫ LieSection.fibreIso Z y A.ambient A.ambient_represents
  let K := SeparableClosure F
  let : TopologicalSpace K := sepClosureTopology F
  let : IsTopologicalRing K := by let := sepClosureNormedField F; exact inferInstance
  let : T2Space K := by let := sepClosureNormedField F; exact inferInstance
  have hind : IsInducing (algebraMap F K) := by
    let := LocalGalois.localNormedField F
    let := LocalGalois.localNormedField_ultrametric F
    let := LocalGalois.localNormedField_complete F
    let := sepClosureNormedField F
    let := spectralNorm.normedAlgebra F K
    exact (algebraMap_isometry F K).isEmbedding.isInducing
  obtain ⟨E, R, hR⟩ := ambientClasses y _ (U.ambientBase_representatives b)
  let := Finite.of_injective E E.injective
  have h := lieSectionIntegral lieSectionCoordinates C.redG C.B I Z K hind y hJ j R
  let e := pointEquiv (T := A.T) (J := J) a
  have : IsTopologicalGroup (rationalPoints A.T.toGrp) :=
    IsInducing.isTopologicalGroup e.toMulEquiv e.toHomeomorph.isInducing
  have he := e.isHaarMeasure_map dt
  refine ⟨j, h.1, dt.map e, he, rfl, ?_⟩
  let s := LieSection.ofTangent (J := J) C.redG C.B I Z y j h.1
  have hsum : UnitFormula (J := J) C.B (U.family.data b).point (dt.map e)
      (s.orbital (dt.map e)) := by
    apply reindex C.B E
    rw [← funext hR]
    exact @h.2 h.1 (dt.map e) he
  let m := U.family.measures b
  refine hsum m.ν fun c => ⟨e.symm.trans (f c), ?_⟩
  let H := stabilizer (rationalPoints C.G) (show Space C.G from (U.family.data b).point c)
  let : MeasurableSpace (LeftQuotient H) := borel _
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  let := isMulRightInvariant_map (e.symm.trans (f c)) (dt.map e)
  let := m.right c
  exact compatible_congr (H := H) (m.compatible c) ((hm c).trans (map_transport e (f c) dt))

end
end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures
