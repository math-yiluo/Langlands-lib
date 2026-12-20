import Langlands.Endoscopy.Weighted.CoverComparison
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.GroupScheme.Dynamic.CentralizerReductiveProof
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GMFamily MeasureTheory QuotientIntegration MulAction RationalLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u v w w' k

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieMeasurable
  actualDescentLieBorel actualDescentLieContinuousAdd
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

open SimultaneousTransfer _root_.Topology

namespace RationalLie

section Subgroups

variable {G J : Type u} [Group G] [Group J] [TopologicalSpace G] [TopologicalSpace J]
  (f : G →* J) {S : Subgroup G} {T : Subgroup J}

/-- Restriction of an embedding to a subgroup mapped onto the given subgroup. -/
def subgroupEquiv (hf : IsEmbedding f) (he : S.map f = T) : S ≃ₜ* T := by
  let g : S →* T := (f.comp S.subtype).codRestrict T (fun s => he.le ⟨s, s.2, rfl⟩)
  have hg : Function.Bijective g := by
    constructor
    · exact fun _ _ h => Subtype.ext (hf.injective (congrArg Subtype.val h))
    · intro y
      obtain ⟨x, hx, hxy⟩ := he.ge y.2
      exact ⟨⟨x,hx⟩, Subtype.ext hxy⟩
  let e := MulEquiv.ofBijective g hg
  refine { e with
    continuous_toFun := (hf.continuous.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := ?_ }
  apply IsEmbedding.subtypeVal.continuous_iff.mpr
  apply hf.continuous_iff.mpr
  have h : f ∘ (Subtype.val ∘ e.symm) = (Subtype.val : T → J) := by
    funext t
    exact congrArg Subtype.val (e.apply_symm_apply t)
  change Continuous (f ∘ (Subtype.val ∘ e.symm))
  rw [h]
  exact continuous_subtype_val

variable [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace J] [BorelSpace J]

theorem subgroupEquiv_push (hf : IsEmbedding f) (he : S.map f = T) (m : Measure T) :
    (m.map (subgroupEquiv f hf he).symm).map
      (fun h : S => (⟨f h, he.le ⟨h, h.2, rfl⟩⟩ : T)) = m := by
  let e := subgroupEquiv f hf he
  change (m.map e.symm).map e = m
  have h : Measurable (e : S → T) := e.continuous.measurable
  have k : Measurable (e.symm : T → S) := e.symm.continuous.measurable
  rw [Measure.map_map h k,
    show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]

end Subgroups

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Langlands.Aubert.General Langlands.Aubert.General.RationalPointFamily in
/-- Right invariance of rational Haar measure via the determinant of the adjoint action. -/
theorem haar_right (hG : IsConnectedReductive G) (dg : Measure (rationalPoints G))
    [dg.IsHaarMeasure] : dg.IsMulRightInvariant := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
  intro g
  let : TopologicalSpace (G.affinePoints (CommAlgCat.of F F)) := G.affinePointsTopologicalSpace _
  let : IsTopologicalGroup (G.affinePoints (CommAlgCat.of F F)) := G.affinePointsIsTopologicalGroup _
  let e : rationalPoints G ≃ₜ* G.affinePoints (CommAlgCat.of F F) := rationalPointContinuousMulEquiv F G
  have : LocallyCompactSpace (G.affinePoints (CommAlgCat.of F F)) :=
    e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : T2Space (G.affinePoints (CommAlgCat.of F F)) := e.symm.toHomeomorph.isEmbedding.t2Space
  have hdet : Lie.adjointDeterminantCharacter G = 0 :=
    Lie.connectedReductiveAdjointDeterminant_of_centralDerivedProduct
      reductiveCentralDerivedProduct F G hG
  rw [← modularCharacter_continuousMulEquiv e g]
  exact affinePoints_modularCharacter_eq_one F G hG.smooth hdet (e g)

/-- The quotient measure is determined relative to the supplied stabilizer Haar measure. -/
theorem quotient_exists (hG : IsConnectedReductive G) (dg : Measure (rationalPoints G))
    [dg.IsHaarMeasure] (x : Space G) (m : Measure (stabilizer (rationalPoints G) x))
    [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    CompatibleMeasureExists (stabilizer (rationalPoints G) x) dg m := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_t2Space F G
  let := rationalPoint_locallyCompactSpace F G
  let := rationalPoint_secondCountableTopology F G
  let := haar_right hG dg
  have hx := (stabilizerStatement G x).1
  have : SecondCountableTopology (stabilizer (rationalPoints G) x) :=
    hx.isClosedEmbedding_subtypeVal.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace (stabilizer (rationalPoints G) x) :=
    hx.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : m.Regular := by
    obtain ⟨K,hK,h1⟩ := exists_compact_mem_nhds (1 : stabilizer (rationalPoints G) x)
    exact Measure.regular_of_isMulLeftInvariant hK ⟨1, mem_interior_iff_mem_nhds.mpr h1⟩
      hK.measure_lt_top.ne
  have : dg.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure dg
  exact compatibleMeasureExists _ hx dg m

variable {M : IntegralModel ↥𝒪[F] F G}

/-- Reinterpret a cover orbit measure at an equal vector. -/
def orbitAt {z y : Space G} (e : y = z)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) :
    OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) y) := by
  subst z
  exact m

theorem orbitAt_quotient {z y : Space G} (e : y = z)
    (m : OrbitMeasure (groupHaar M) (stabilizer (rationalPoints G) z)) :
    (orbitAt e m).ν = measureAt e m.ν := by
  subst z
  rfl

namespace CellRow

variable {χ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
  [IsAffine (M.cellLevi χ).X.left] [IsAffineHom (M.cellLevi χ).X.hom]
  [LocallyOfFiniteType (M.cellLevi χ).X.hom]
  (B : CellRow.{u,v,w,k} M χ)

set_option maxHeartbeats 900000 in
/-- Pull back the stabilizer measures on the cover and construct the
corresponding quotients on the Levi with its normalized Haar measure. -/
theorem exists_comparison (hG : IsConnectedReductive G) (hM : IsReductive M.group)
    (hr : ∀ c, lieDiscriminant F (B.image c) ≠ 0)
    (hl : ∀ c, ∀ z : Space G, ⁅B.image c, z⁆ = 0 →
      z ∈ LinearMap.range (Lie.targetMapLinear (M.cellLeviHom χ) F))
    (hs : ∀ c, (B.S c).map (rationalPoints.map (M.cellLeviHom χ)) = B.T c)
    (m : ∀ c, OrbitMeasure (groupHaar M) (B.T c)) :
    ∃ n : B.row.Measures, ∀ c, Nonempty (B.Comparison c n (m c).ν) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsClosedImmersion (M.cellLeviHom χ).hom.hom.left := M.cellLeviHom_closed χ
  have hf : IsEmbedding (rationalPoints.map (M.cellLeviHom χ)) :=
    (isClosedEmbedding_rationalPointMap F (M.cellLeviHom χ).hom.hom).isEmbedding
  have hL := dynamicCentralizerReductive F G hG (M.genericCocharacter χ) (M.cellLevi χ)
    (M.cellLeviHom χ) (M.cellLeviHom_closed χ) (M.isRepresentedBy_cellLeviHom χ)
  let e (c : B.C) : B.S c ≃ₜ* B.T c := subgroupEquiv _ hf (hs c)
  let dt (c : B.C) : Measure (B.S c) := (m c).dh.map (e c).symm
  have ht (c : B.C) : (dt c).IsHaarMeasure := (e c).symm.isHaarMeasure_map (m c).dh
  have hu (c : B.C) : (dt c).IsMulRightInvariant := isMulRightInvariant_map (e c).symm (m c).dh
  have hq (c : B.C) := quotient_exists hL B.dl (B.point c) (dt c)
  let n : B.row.Measures := {
    dt := dt
    haar := ht
    right := hu
    ν c := (hq c).choose
    compatible c := (hq c).choose_spec }
  refine ⟨n, fun c => ⟨?_⟩⟩
  exact {
    group := hG
    special := hM.isConnectedReductive_algebraMap _
    regular := hr c
    centralizer := hl c
    closed := (m c).closed
    stabilizer_eq := hs c
    dg := groupHaar M
    mass := groupHaar_self M
    dh := (m c).dh
    push := (subgroupEquiv_push _ hf (hs c) (m c).dh).symm
    compatible := (m c).compat }

end CellRow
end RationalLie

namespace CentralizerArrangement.CoverCells.Heights

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [IsAffineHom M.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m₀ : M ⟶ G} {T : TwistedLeviModel B U m₀} {H : Type w} [Group H]
  [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H} {P : CentralizerPoint T i j}
  {C : CentralizerModel P} {L : CentralizerLevi C} {Cv : CentralizerCover L}
  {A : CentralizerArrangement.{u,v,w,w'} L} {D : Cv.TorusModel} {Z : A.CoverCells D}
  (W : Z.Heights) (X₀ : Cv.Representatives.{u,v,w,k})

/-- Every face uses the same index and the inclusion from the same common Levi. -/
abbrev rows := W.row (fun s => (Z.cell s).points X₀) (fun s => (Z.cell s).points_inLevi X₀)

omit [IsAffineHom M.X.hom] in
theorem image (s : A.faceIndices) (c : X₀.I) : (W.rows X₀ s).image c = X₀.image c :=
  (Z.cell s).points_image X₀ c

variable (m : ∀ c, OrbitMeasure (groupHaar D.S) (stabilizer (rationalPoints Cv.cover) (X₀.image c)))

/-- Simultaneous quotient measures on the faces, all induced by one family of
orbit measures on the cover. -/
structure Measures where
  row : ∀ s, (W.rows X₀ s).row.Measures
  comparison : ∀ s, ∀ c : X₀.I, (W.rows X₀ s).Comparison c (row s)
    (measureAt (W.image X₀ s c) (m c).ν)

omit [IsAffineHom M.X.hom] in
set_option maxHeartbeats 1200000 in
theorem exists_measures : Nonempty (W.Measures X₀ m) := by
  have h (s : A.faceIndices) : ∃ n : (W.rows X₀ s).row.Measures, ∀ c : X₀.I,
      Nonempty ((W.rows X₀ s).Comparison c n (measureAt (W.image X₀ s c) (m c).ν)) := by
    have hr (c : X₀.I) : lieDiscriminant F ((W.rows X₀ s).image c) ≠ 0 := by
      rw [W.image X₀ s c]
      exact X₀.regular c
    have hl (c : X₀.I) : ∀ z : Space Cv.cover, ⁅(W.rows X₀ s).image c, z⁆ = 0 →
        z ∈ LinearMap.range (Lie.targetMapLinear (D.S.cellLeviHom (Z.cell s).χ) F) := by
      rw [W.image X₀ s c]
      exact (Z.cell s).points_centralizer X₀ c
    obtain ⟨n,hn⟩ := (W.rows X₀ s).exists_comparison Cv.group D.reductive hr hl
      ((Z.cell s).stabilizer_eq _ ((Z.cell s).points_inLevi X₀))
      (fun c => orbitAt (W.image X₀ s c) (m c))
    refine ⟨n, fun c => ?_⟩
    rw [← orbitAt_quotient _ (m c)]
    exact hn c
  exact ⟨⟨fun s => (h s).choose, fun s c => Classical.choice ((h s).choose_spec c)⟩⟩

namespace Measures

variable {W X₀ m} (N : W.Measures X₀ m) (δ : A.faceIndices → X₀.I → ℂ)

/-- The Lie rows with the geometric descent coefficients and prescribed factors. -/
def family := W.family (fun s => (Z.cell s).points X₀)
  (fun s => (Z.cell s).points_inLevi X₀) N.row δ

variable [CharZero F] [ContinuousSMul (rationalPoints Cv.cover) (Space Cv.cover)]
  (hf : CellFaceStatement.{u,w',w',k}) (c : X₀.I)
  (hc : IsClosed (orbit (rationalPoints Cv.cover) (X₀.image c)))

include hf hc in
set_option maxHeartbeats 1400000 in
/-- Obtain the full family of weighted faces at the given cover orbit. -/
theorem faces :
    ∃ S : LieDescentRow.Faces (N.family δ).W (fun _ => c) (X₀.image c) (m c).ν (lattice D.S),
      ∀ g, S.weight (Quotient.mk _ g) = Z.weight (rationalPoints.map (Cv.πD ≫ Cv.d) g) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  let := rationalPoint_locallyCompactSpace F Cv.cover
  let := leftQuotient_locallyCompactSpace (stabilizer (rationalPoints Cv.cover) (X₀.image c))
  have := (m c).compat.regular
  exact W.faces _ _ N.row δ hf (fun _ => c) (X₀.image c) (m c).ν hc
    (fun s => W.image X₀ s c) (fun s => N.comparison s c)

end Measures
end CentralizerArrangement.CoverCells.Heights
end Langlands.Endoscopy.Weighted
