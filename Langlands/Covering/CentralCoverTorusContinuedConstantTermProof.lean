import Langlands.Covering.CentralCoverConstantTermOrbitBound
import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverParabolicConstantTermInvariance
import Langlands.Covering.CentralCoverStabilizerInvariance
import Langlands.Covering.CentralCoverTorusConstantTermCriterionReduction
import Langlands.Covering.CentralCoverTorusContinuedConstantTerm
import Langlands.Covering.CentralCoverTorusFunctionalEquation
import Langlands.Global.AdelicEisensteinDoubleCosetsProof
import Langlands.Global.AdelicEisensteinRegularComparisonPassage
import Langlands.Global.AdelicIntertwiningParameterShift
import Langlands.Global.AdelicRootHyperplaneReduction
import Langlands.Global.AdelicStandardWeylSteps
import Langlands.Global.AdelicTwistedConvolution
import Langlands.Global.AdelicWavePacketRationalInvariance
import Langlands.Global.AdelicWeilPointTransport
import Langlands.Global.EisensteinConstantTerm.UnfoldingStructureProof
import Langlands.Global.IntertwiningDifference.IdentityDatum
import Langlands.GroupScheme.Rational.BruhatContractionReduction
import Langlands.GroupScheme.Rational.LeviRetraction
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Rational.RationalBruhatProof
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # The continued constant term of split torus Eisenstein series on a finite central covering

The Bruhat decomposition gives the formula in the convergence chamber. Fréchet-valued
continuation and continuous linear constant-term evaluation extend it to the common
holomorphy domain of the supplied continuations.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct Manifold

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

open Langlands.Analysis.Meromorphic Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
  Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme.GaloisPointComparison
  Langlands.Global.EisensteinConstantTerm

section WeylRepresentatives

variable {F : Type u} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : P ⟶ G} {l : M ⟶ P} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)

omit [NumberField F] in
private theorem isIso_splitComponent_of_splitTorus (ha : IsSplitComponent a)
    (hM : IsSplitTorus M) : IsIso a := by
  let T : CommGroupScheme (Spec (CommRingCat.of F)) := { M with comm := hM.isCommMonObj }
  apply ha.2 T (𝟙 M) ?_ a (Category.comp_id a)
  refine ⟨⟨hM, IsClosedSubgroup.of_iso (Iso.refl M)⟩, ?_⟩
  intro X x
  apply mem_center.mpr
  intro Y f y
  let : IsMulCommutative (Y ⟶ M.X) :=
    (isCommMonObj_iff_isMulCommutative M.X).mp hM.isCommMonObj Y
  change Commute (f ≫ (x : X ⟶ M.X) ≫ 𝟙 M.X) y
  rw [Category.comp_id]
  exact mul_comm' _ _

omit [NumberField F] in
private theorem splitLevi_bruhatData (hM : IsSplitTorus M) :
    ∃ ζ : cocharacterLattice r.data.T,
      SubgroupFunctor.range p = Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ r.data.i) ∧
      SubgroupFunctor.range (l ≫ p) = torusCentralizer r.data.i ∧
      Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ r.data.i) = torusCentralizer r.data.i := by
  obtain ⟨ζ, -, hP, hMζ⟩ := r.isCompatible.realization
  let := isIso_splitComponent_of_splitTorus r.isCompatible.splitComponent hM
  have hMle : SubgroupFunctor.range (l ≫ p) ≤ SubgroupFunctor.range r.data.i := by
    rw [← SubgroupFunctor.range_iso_comp (asIso a) (l ≫ p)]
    change SubgroupFunctor.range (a ≫ l ≫ p) ≤ _
    rw [← r.isCompatible.factor_comp]
    intro T x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact SubgroupFunctor.mem_range.mpr
      ⟨y ≫ (CommGroupScheme.groupHom r.data.f).hom.hom, by
        rw [Grp.comp_hom_hom, Category.assoc]⟩
  have hTZ : torusCentralizer r.data.i =
      Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ r.data.i) := by
    apply le_antisymm (torusCentralizer_le_dynamicCentralizer r.data.i
      (CommGroupScheme.groupHom ζ))
    rw [← hMζ]
    exact hMle.trans (range_le_torusCentralizer r.data.i)
  exact ⟨ζ, hP, hMζ.trans hTZ.symm, hTZ.symm⟩

private theorem exists_splitLevi_weylRepresentatives
    [LocallyOfFiniteType G.X.hom] [Fintype (relativeWeylGroup r.data.i)]
    (hG : IsConnectedReductive G) (hM : IsSplitTorus M) :
    ∃ (k : ℕ) (w : Fin k → rationalPoints G) (c : Fin k → (M ⟶ M)),
      IsDoubleCosetRepresentatives F p p w ∧
      (∀ j, IsWeylConjugation p l p l (w j) (c j)) := by
  classical
  let := hG.smooth
  obtain ⟨ζ, hP, hMZ, hZ⟩ := splitLevi_bruhatData r hM
  have hB := hasRationalBruhatDecomposition_of_parabolicCovering r.data.i ζ hZ
    (exists_bruhat_factorization hG r.isCompatible.maximalSplit ζ hZ)
  let W := relativeWeylGroup r.data.i
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let n (j : Fin (Fintype.card W)) : normalizerPoints r.data.i :=
    (QuotientGroup.mk_surjective (e.symm j)).choose
  have hn (j : Fin (Fintype.card W)) : (QuotientGroup.mk (n j) : W) = e.symm j :=
    (QuotientGroup.mk_surjective (e.symm j)).choose_spec
  let w (j : Fin (Fintype.card W)) : rationalPoints G := (n j).val
  have hR (j : Fin (Fintype.card W)) :
      SubgroupFunctor.range ((l ≫ p) ≫ (G.innerIso (w j)).inv) =
        SubgroupFunctor.range (l ≫ p) := by
    change SubgroupFunctor.range ((l ≫ p) ≫ (G.innerIso (w j)).symm.hom) = _
    rw [range_comp_iso_hom_eq_comap_inv]
    change (SubgroupFunctor.range (l ≫ p)).comap (G.innerIso (w j)).hom = _
    rw [hMZ]
    exact torusCentralizer_comap_innerIso_normalizer r.data.i (n j)
  have hL : IsClosedSubgroup (l ≫ p) :=
    r.isCompatible.levi.isClosedSubgroup.comp r.isCompatible.parabolic.isClosedSubgroup
  have hLw (j : Fin (Fintype.card W)) : IsClosedSubgroup ((l ≫ p) ≫ (G.innerIso (w j)).inv) :=
    hL.comp (IsClosedSubgroup.of_iso (G.innerIso (w j)).symm)
  let c (j : Fin (Fintype.card W)) := ((hLw j).sourceIsoOfRangeEq hL (hR j)).hom
  refine ⟨_, w, c, ?_, ?_⟩
  · intro z hz
    obtain ⟨q, rfl⟩ := hz
    obtain ⟨g, rfl⟩ := (rationalCoeffEquiv F G).surjective q
    change ∃! j, ∃ x ∈ rationalImage F p, ∃ y ∈ rationalImage F p,
      principalPoint F G g = x * innerAdelicPoint F G (w j) * y
    let B := (Dynamic.parabolic (CommGroupScheme.groupHom ζ ≫ r.data.i)).carrier (Over.mk (𝟙 _))
    have hp : rationalImage F p = B.map (principalPoint F G) := by
      rw [rationalImage_eq_map_range, hP]
    have hrep (j : Fin (Fintype.card W)) :
        (∃ x ∈ rationalImage F p, ∃ y ∈ rationalImage F p,
          principalPoint F G g = x * innerAdelicPoint F G (w j) * y) ↔
        ∃ x ∈ B, ∃ y ∈ B, g = x * w j * y := by
      rw [hp, ← principalPoint_eq_innerAdelicPoint]
      have hinj : Function.Injective (principalPoint F G) :=
        (rational_injective F G).comp (rationalCoeffEquiv F G).injective
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, heq⟩
        exact ⟨x, hx, y, hy, hinj (by simpa only [map_mul] using heq)⟩
      · rintro ⟨x, hx, y, hy, heq⟩
        exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, by rw [heq, map_mul, map_mul]⟩
    obtain ⟨n₀, hn₀, x, hx, y, hy, hg⟩ := hB.1 g
    let m : normalizerPoints r.data.i := ⟨n₀, hn₀⟩
    let j := e (QuotientGroup.mk m)
    have hj : (QuotientGroup.mk (n j) : W) = QuotientGroup.mk m := by simp [hn, j]
    obtain ⟨v, hv, t, ht, hm⟩ := (hB.2 (n j) m).mpr hj
    have hgj : g = (x * v) * w j * (t * y) := by
      rw [hg, show n₀ = v * w j * t from hm]
      simp only [mul_assoc]
    refine ⟨j, (hrep j).mpr ⟨_, B.mul_mem hx hv, _, B.mul_mem ht hy, hgj⟩, ?_⟩
    intro j' hj'
    obtain ⟨x', hx', y', hy', hg'⟩ := (hrep j').mp hj'
    apply e.symm.injective
    rw [← hn, ← hn]
    apply (hB.2 (n j') (n j)).mp
    refine ⟨(x * v)⁻¹ * x', B.mul_mem (B.inv_mem (B.mul_mem hx hv)) hx',
      y' * (t * y)⁻¹, B.mul_mem hy' (B.inv_mem (B.mul_mem ht hy)), ?_⟩
    change w j = ((x * v)⁻¹ * x') * w j' * (y' * (t * y)⁻¹)
    calc
      w j = (x * v)⁻¹ * g * (t * y)⁻¹ := by rw [hgj]; group
      _ = _ := by rw [hg']; group
  · intro j
    exact ⟨by dsimp only [c]; infer_instance,
      (hLw j).sourceIsoOfRangeEq_hom_comp hL (hR j)⟩

end WeylRepresentatives

section RegularConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [IsAffine U.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {l : M ⟶ P} {iU : U ⟶ P}
  [IsClosedImmersion (iU ≫ p).hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "Rad" => AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p))
local notation "ΓU" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range (iU ≫ p))

set_option backward.isDefEq.respectTransparency false in
private theorem stabilizerRationalSubgroup_eq_intertwining
    (hG : IsConnectedReductive G) (hP : IsParabolicSubgroup p)
    (hl : IsRationalLeviSubgroup l) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hmul : IsIso (subgroupMultiplication l iU))
    {w : rationalPoints G} {c : M ⟶ M} (hw : IsWeylConjugation p l p l w c) :
    stabilizerRationalSubgroup F p (iU ≫ p) (innerAdelicPoint F G w) =
      intertwiningRationalSubgroup F p iU (iU ≫ p) (innerAdelicPoint F G w) := by
  let : IsClosedImmersion ((𝟙 P) ≫ p).hom.hom.left := by rw [Category.id_comp]; infer_instance
  let : IsClosedImmersion (iU ≫ (𝟙 P) ≫ p).hom.hom.left := by
    rw [Category.id_comp]
    infer_instance
  have hS := unfoldingSubgroupStructure_of_datum F p iU p iU w (𝟙 P) iU (𝟙 P) iU
    hG hP hU hP hU (by simpa only [Category.id_comp] using hP) hU
    (by simpa only [Category.id_comp] using hP) hU (hw.isGeometricLemmaDatum_id hl hU hmul)
  let wA := innerAdelicPoint F G w
  ext z
  rw [mem_stabilizerRationalSubgroup_iff, mem_intertwiningRationalSubgroup_iff]
  have hwA : wA ∈ rationalSubgroup F G := (rationalInnerPoint F G w).property
  have hr {z : Rad} (hz : z ∈ ΓU) : z.val ∈ rationalSubgroup F G := by
    rw [rationalSubgroup_range_eq_latticeOf _ (inferInstance :
      IsClosedImmersion (iU ≫ p).hom.hom.left)] at hz
    exact hz
  constructor
  · intro ⟨hz, hzw⟩
    refine ⟨hz, adelicPoints_range_le_parabolicUnipotentImage F p iU ?_⟩
    simpa only [Category.id_comp] using hS.1 z.val z.property (hr hz) hzw
  · intro ⟨hz, hzw⟩
    have hR := (rationalSubgroup F G).mul_mem
      ((rationalSubgroup F G).mul_mem ((rationalSubgroup F G).inv_mem hwA) (hr hz)) hwA
    let b : Rad := ⟨wA⁻¹ * z.val * wA, hzw⟩
    have hb : b ∈ ΓU := by
      rw [rationalSubgroup_range_eq_latticeOf _ (inferInstance :
        IsClosedImmersion (iU ≫ p).hom.hom.left)]
      exact hR
    exact ⟨hz, rationalImage_comp_le iU p ((mem_rationalSubgroup_range_iff _ b).mp hb)⟩

omit [IsAffineHom G.X.hom] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
  [IsTopologicalGroup E] [TopologicalSpace E] in
set_option backward.isDefEq.respectTransparency false in
private theorem coverStabilizerIntegral_eq_intertwiningIntegral (w : rationalPoints G)
    (hΓ : stabilizerRationalSubgroup F p (iU ≫ p) (innerAdelicPoint F G w) =
      intertwiningRationalSubgroup F p iU (iU ≫ p) (innerAdelicPoint F G w))
    (φ : E → ℂ) (lam : ComplexCharacterParameter F P) (x : E) :
    coverStabilizerIntegral p p iU w (σ := σ) (jV := coverRepresentedRadicalLift iU jU)
        (parameterTwist hK π φ lam) x =
      intertwiningIntegral hK π σ iU (iU ≫ p) (coverRepresentedRadicalLift iU jU) w φ lam x := by
  let := AdelicSubgroupPoints.isClosed_adelicPoints_range F G (iU ≫ p)
  let DiscreteSubgroup := {S : Subgroup Rad // IsDiscrete (S : Set Rad)}
  let I (D : DiscreteSubgroup) : ℂ :=
    ∫ y : LeftCosetSpace D.val,
      parameterTwist hK π φ lam
        ((σ (rationalInnerPoint F G w))⁻¹ * coverRepresentedRadicalLift iU jU (Quotient.out y) * x)
      ∂LeftCosetSpace.discreteQuotientMeasure D.val D.property
        (AdelicSubgroupPoints.normalizedHaarMeasure F G (SubgroupFunctor.range (iU ≫ p)))
  let wA := innerAdelicPoint F G w
  let D₁ : DiscreteSubgroup :=
    ⟨_, isDiscrete_stabilizerRationalSubgroup F p (iU ≫ p) wA⟩
  let D₂ : DiscreteSubgroup :=
    ⟨_, isDiscrete_intertwiningRationalSubgroup F p iU (iU ≫ p) wA⟩
  change I D₁ = I D₂
  exact congrArg I (Subtype.ext (show D₁.val = D₂.val from hΓ))

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem coverTorusRegularConstantTerm
    {A : CommGroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M}
    (r : ParabolicRootPresentation p l a)
    [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
    [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
    (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU)
    {k : ℕ} (w : Fin k → rationalPoints G) (c : Fin k → (M ⟶ M)) (π' : P ⟶ M)
    (hw : IsDoubleCosetRepresentatives F p p w)
    (hc : ∀ i, IsWeylConjugation p l p l (w i) (c i))
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (φ : E → ℂ) (hφc : Continuous φ)
    (hφinv : IsLeftInvariantUnder (parabolicCoverSubgroup σ iU l jU) φ)
    (hφgrowth : HasModerateGrowth rho π φ) :
    ∃ R : ℝ, ∀ lam, r.IsRegularParameter hA hT R lam → ∀ x : E,
      coverParabolicConstantTerm iU hU jU (eisensteinSeries hK π σ φ lam) x =
        ∑ i, hK.heightPower (weylParameter l (c i) π' lam) (π x) *
          intertwiningOperator hK hK π σ iU l iU jU (c i) π' (w i) φ lam x := by
  classical
  have hmul := r.isIso_subgroupMultiplication hG hU
  have houter (i : Fin k) := (hc i).isGeometricLemmaDatum_id r.isCompatible.levi hU hmul
  have hpieces (i : Fin k) : rationalImage F p =
      (rationalImage F p ⊓ (rationalImage F p).map
        (MulAut.conj (innerAdelicPoint F G (w i))).toMonoidHom) ⊔ rationalImage F (iU ≫ p) := by
    simpa only [Category.id_comp] using (houter i).rationalImage_right
  have hΓ (i : Fin k) := stabilizerRationalSubgroup_eq_intertwining hG r.isCompatible.parabolic
    r.isCompatible.levi hU hmul (hc i)
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G (SubgroupFunctor.range (iU ≫ p))) :=
    AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p)
      hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  let lift := coverRepresentedRadicalLift iU jU
  have hlift : IsUnipotentLift π σ Rad lift := isUnipotentLift_coverRepresentedRadicalLift iU jU hjU
  obtain ⟨R, hR⟩ := coverConstantTermOrbitBound F G P M U A p iU l a r hA hT hG hU
    E π σ jU hπ hσ hjU K hK rho φ hφinv hφgrowth
  refine ⟨R, fun lam hlam x => ?_⟩
  obtain ⟨B, hB, hsum⟩ := hR lam hlam U (iU ≫ p) lift hlift x
  let Φ := parameterTwist hK π φ lam
  have hΦc : Continuous Φ :=
    hφc.mul ((hK.continuous_heightPower lam).comp hπ.isCoveringMap.continuous)
  have hΦP (z : rationalSubgroup F G) (hz : z.val ∈ rationalImage F p) (y : E) :
      Φ (σ z * y) = Φ y :=
    parameterTwist_rational_mul hK hσ hjU hφinv r.isCompatible.levi hU lam z hz y
  obtain ⟨_, _, hCT⟩ := coverConstantTermBruhat F G P P U p p iU hU (Fin k) w hw
    (fun _ => rationalImage F p) hpieces E π σ hπ hσ lift hlift Φ hΦc hΦP x B hB hsum
  change coverParabolicConstantTerm iU hU jU (eisensteinSeries hK π σ φ lam) x =
    ∑ i : Fin k, ∑' b : OuterCosets (rationalImage F p) (rationalImage F p),
      coverStabilizerIntegral p p iU (w i) (σ := σ) (jV := lift) Φ
        (rationalImageLift p σ b.out * x) at hCT
  rw [hCT]
  apply Finset.sum_congr rfl
  intro i _
  let b₀ : OuterCosets (rationalImage F p) (rationalImage F p) := Quotient.mk _ 1
  have hs : Subsingleton (OuterCosets (rationalImage F p) (rationalImage F p)) :=
    ⟨fun b₁ b₂ => Quotient.inductionOn₂ b₁ b₂ fun y z => Quotient.sound (by
      show QuotientGroup.rightRel _ y z
      rw [QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf]
      exact Subgroup.mul_mem _ z.property (Subgroup.inv_mem _ y.property))⟩
  rw [tsum_eq_single b₀ (fun b hb => (hb (Subsingleton.elim _ _)).elim)]
  have hshift := coverStabilizerInvariance p p iU (w i) hU hlift Φ hΦP hπ hσ
    (Subgroup.inclusion (rationalImage_le_rationalSubgroup p) b₀.out)
    ((hpieces i).le b₀.out.property) x
  change coverStabilizerIntegral p p iU (w i) (σ := σ) (jV := lift) Φ
    (rationalImageLift p σ b₀.out * x) = _ at hshift
  rw [hshift, coverStabilizerIntegral_eq_intertwiningIntegral hK (w i) (hΓ i)]
  unfold intertwiningOperator
  rw [← mul_assoc, mul_comm (hK.heightPower _ _), hK.heightPower_neg_mul_self, one_mul]
  rfl

end RegularConstantTerm

section WeylCharacter

variable {F : Type u} [Field F] [NumberField F]
  {G P M : GroupScheme (Spec (CommRingCat.of F))}
  {p : P ⟶ G} {l : M ⟶ P} {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}

set_option backward.isDefEq.respectTransparency false in
private theorem exists_conjugateTorusInducingCharacter
    (hσ : IsRationalLift π σ) {w : rationalPoints G} {c : M ⟶ M}
    (hw : IsWeylConjugation p l p l w c) {H : Subgroup E} {χ : H →* ℂˣ}
    (hχ : IsCoverTorusInducingCharacter π p l σ H χ) :
    ∃ (H' : Subgroup E) (χ' : H' →* ℂˣ),
      IsCoverTorusInducingCharacter π p l σ H' χ' ∧
      H' = H.map (MulAut.conj (σ (rationalInnerPoint F G w))).toMonoidHom ∧
      ∀ (h : H) (h' : H'), (h' : E) = σ (rationalInnerPoint F G w) * h *
        (σ (rationalInnerPoint F G w))⁻¹ → χ' h' = χ h := by
  obtain ⟨hM, hH, hker, hlevi, hcont, htriv, hinj⟩ := hχ
  let wR := rationalInnerPoint F G w
  let wA := innerAdelicPoint F G w
  let g := σ wR
  let t := MulAut.conj g
  let H' := H.map t.toMonoidHom
  let e : H ≃* H' := t.subgroupMap H
  let χ' := χ.comp e.symm.toMonoidHom
  let mG := map F M G (l ≫ p)
  let D := mG.toMonoidHom.range.comap π
  let L := ((parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G)).map σ
  have hπinv (z : E) : π (t.symm z) = wA⁻¹ * π z * wA := by
    change π (g⁻¹ * z * g) = _
    simp only [map_mul, map_inv, g, hσ wR]
    rfl
  have hD (z : E) : t.symm z ∈ D ↔ z ∈ D := by
    change π (t.symm z) ∈ mG.toMonoidHom.range ↔ π z ∈ mG.toMonoidHom.range
    rw [hπinv]
    let := hw.isIso
    let ec := adelicPointsIso F (asIso c)
    have hcomp (m : AdelicGroupPoints F M) :
        mG (ec m) = wA⁻¹ * mG m * wA := by
      simpa only [mG, wA, ec, adelicPointsIso_apply, asIso_hom, map_comp_apply_of_hom]
        using hw.adelic_comp_eq m
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨ec.symm m, ?_⟩
      apply mul_left_cancel (a := wA⁻¹)
      apply mul_right_cancel (b := wA)
      change wA⁻¹ * mG (ec.symm m) * wA = _
      rw [← hcomp, ec.apply_symm_apply]
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨ec m, (hcomp m).trans (congrArg (fun z => wA⁻¹ * z * wA) hm)⟩
  have hC (z : E) : t.symm z ∈ Subgroup.centralizer (H : Set E) ↔
      z ∈ Subgroup.centralizer (H' : Set E) := by
    rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
    constructor
    · rintro hz _ ⟨y, hy, rfl⟩
      change t y * z = z * t y
      simpa only [map_mul, MulEquiv.apply_symm_apply] using congrArg t (hz y hy)
    · intro hz y hy
      have h := hz (t y) ⟨y, hy, rfl⟩
      simpa only [map_mul, MulEquiv.symm_apply_apply] using congrArg t.symm h
  have hkerInv {z : E} (hz : z ∈ π.ker) : t.symm z ∈ π.ker := by
    rw [MonoidHom.mem_ker, hπinv, MonoidHom.mem_ker.mp hz, mul_one, inv_mul_cancel]
  have hLinv {z : E} (hz : z ∈ L) : t.symm z ∈ L := by
    obtain ⟨m, hm, rfl⟩ := hz
    have hmem : wR⁻¹ * m * wR ∈
        (parabolicLeviRationalImage F p l).subgroupOf (rationalSubgroup F G) :=
      hw.conj_inv_mem_rationalImage hm
    refine ⟨_, hmem, ?_⟩
    change σ (wR⁻¹ * m * wR) = g⁻¹ * σ m * g
    simp only [map_mul, map_inv, g]
  have he : Continuous (e.symm : H' → H) :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  refine ⟨H', χ', ⟨hM, ?_, ?_, ?_, hcont.comp he, ?_, ?_⟩, rfl, ?_⟩
  · change D ⊓ Subgroup.centralizer (H' : Set E) = H'
    ext z
    rw [Subgroup.mem_inf, ← hD z, ← hC z, ← Subgroup.mem_inf]
    rw [show D ⊓ Subgroup.centralizer (H : Set E) = H from hH, Subgroup.mem_map_equiv]
  · intro z hz
    exact Subgroup.mem_map_equiv.mpr (hker (hkerInv hz))
  · intro z hz
    exact Subgroup.mem_map_equiv.mpr (hlevi (hLinv hz))
  · intro z hz
    exact htriv (e.symm z) (hLinv hz)
  · intro z hz y hy heq
    exact e.symm.injective (hinj (hkerInv hz) (hkerInv hy) heq)
  · intro h h' hh'
    change χ (e.symm h') = χ h
    apply congrArg χ
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    exact Subtype.ext hh'

end WeylCharacter

section Continuation

variable {F : Type u} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  {A : CommGroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {iU : U ⟶ P} {l : M ⟶ P}
  {a : A.toGrp ⟶ M} (r : ParabolicRootPresentation p l a)
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus A.toGrp) (hT : IsSplitTorus r.data.T.toGrp)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {σ : rationalSubgroup F G →* E}
  {jU : parabolicUnipotentImage F p iU →* E}
  {K : Subgroup (AdelicGroupPoints F G)} {hK : IsIwasawaCompact p K}

set_option maxHeartbeats 1200000 in
private theorem isMeromorphicInCoordinatesOn_coverParabolicConstantTerm
    (hE : CoverEisensteinMeromorphicContinuationStatement.{u, v})
    (hG : IsConnectedReductive G) (hU : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
    (hjU : IsUnipotentLift π σ _ jU) (hKmax : IsMaximalCompactSubgroup F G K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N) (hrho : IsClosedSubgroup rho)
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) {φ : E → ℂ}
    (hφ : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ)
    {Ec : ComplexCharacterParameter F P → E → ℂ} {Dc : Set (ComplexCharacterParameter F P)}
    (hEc : IsCoverMeromorphicContinuationOn (r.IsRegularParameter hA hT)
      (eisensteinSeries hK π σ φ) Ec Dc) (x : E) :
    IsMeromorphicInCoordinatesOn (fun t => coverParabolicConstantTerm iU hU jU (Ec t) x) Dc := by
  classical
  let : IsClosedImmersion (iU ≫ p).hom.hom.left :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := (hEc.1 1).1
  obtain ⟨Ea, hEaReg, hEaLoc⟩ := hE F G P M U A p iU l a r hA hT hG hU E π σ jU hπ hσ hjU
    K hK rho hN hrho hsmooth hcalc φ hKmax hφ
  obtain ⟨Da, _, _, hEaGerm⟩ :=
    exists_frechetGerms_on_commonDomain hπ _ hEaLoc
  obtain ⟨Ra, hRa⟩ := hEaReg
  obtain ⟨Rc, hRc⟩ := hEc.2
  have hAgree (y : E) : Set.EqOn (fun t => Ea t y) (fun t => Ec t y) (Da ∩ Dc) := by
    refine r.eqOn_of_regularParameter hA hT hG
      (isMeromorphicInCoordinatesOn_of_frechetGerms hEaGerm y) (hEc.1 y) (max Ra Rc) ?_
    intro t ht
    rw [hRa t (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_left _ _) ht),
      hRc t (ParabolicRootPresentation.IsRegularParameter.mono r hA hT (le_max_right _ _) ht)]
  let := AdelicSubgroupPoints.compactSpace_rationalQuotient_range_unipotent F (iU ≫ p)
    hU.1.smooth hU.1.connectedSpace hU.1.isUnipotent
  refine isMeromorphicInCoordinatesOn_observation_of_frechetGerms (π := π) σ hsmooth hcalc rho hN hrho
    ?_ (fun f => coverParabolicConstantTerm iU hU jU f x) ?_
  · intro n e s₀
    obtain ⟨W, hs₀, R, L, hL, f, hf, hfeq⟩ := hEaGerm n e s₀
    have hmer (y : E) := (hEc.1 y).2 n e
    let obs := UniformGrowthFrechetSpace.evalCLM hsmooth hcalc rho π σ hN hrho R L
    obtain ⟨f', hf', hf'obs, -⟩ :=
      Langlands.Analysis.IsMeromorphicOn.exists_isMeromorphicOn_of_observations
        (coverUniformGrowthTaylor F G E hsmooth hcalc rho hN hrho π σ R L hπ hL)
        obs (fun w hw => UniformGrowthFrechetSpace.toFun_injective hsmooth hcalc rho π σ hN hrho
          R L (funext fun y => hw y)) hf (hmer 1).1 (hmer 1).2.1
        (Φ := fun s y => Ec (e s) y)
        (fun y => differentiableOn_of_isHolomorphicOn (hmer y).2.2.1)
        (fun t ht ht' y => (congrFun (hfeq t ht) y).trans (hAgree y ⟨ht, ht'⟩))
    exact ⟨W, hs₀, R, L, hL, f', hf', fun s hs => funext (hf'obs s hs)⟩
  · intro R L
    let hj := isUnipotentLift_coverRepresentedRadicalLift iU jU hjU
    exact ⟨UniformGrowthFrechetSpace.constantTermEvaluation (iU ≫ p)
        hsmooth hcalc rho hN hrho R L hπ.isCoveringMap hj x,
      UniformGrowthFrechetSpace.constantTermEvaluation_apply (iU ≫ p)
        hsmooth hcalc rho hN hrho R L hπ.isCoveringMap hj x⟩

omit [IsAffine G.X.left] [IsAffine P.X.left] [IsClosedImmersion p.hom.hom.left]
  [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem eq_twistedSum_of_regularParameter
    (hG : IsConnectedReductive G) {k : ℕ}
    (b : Fin k → ComplexCharacterParameter F P →ₗ[ℂ] ComplexCharacterParameter F P)
    {f : ComplexCharacterParameter F P → ℂ} {D : Set (ComplexCharacterParameter F P)}
    {m : Fin k → ComplexCharacterParameter F P → ℂ} {DM : Fin k → Set (ComplexCharacterParameter F P)}
    (hf : IsMeromorphicInCoordinatesOn f D)
    (hm : ∀ i, IsMeromorphicInCoordinatesOn (m i) (DM i)) (x : E)
    (R : ℝ) (hReg : ∀ t, r.IsRegularParameter hA hT R t →
      f t = ∑ i, hK.heightPower (b i t) (π x) * m i t) :
    ∀ t ∈ D, (∀ i, t ∈ DM i) → f t = ∑ i, hK.heightPower (b i t) (π x) * m i t := by
  let : FiniteDimensional ℂ (ComplexCharacterParameter F P) := hf.1
  have hD' : IsOpenDenseInCoordinates (⋂ i, DM i) :=
    isOpenDenseInCoordinates_iInter (fun i => (hm i).isOpenDenseInCoordinates)
  let summand (i : Fin k) (t : ComplexCharacterParameter F P) :=
    hK.heightPower (b i t) (π x) * m i t
  have hSummand (i : Fin k) : IsMeromorphicInCoordinatesOn (summand i) (DM i) := by
    have hHeight : IsMeromorphicInCoordinatesOn
        (fun t => hK.heightPower (b i t) (π x)) Set.univ :=
      isMeromorphicInCoordinatesOn_univ (fun _ e =>
        hK.differentiable_heightPower ((b i).comp e.toLinearMap) (π x))
    change IsMeromorphicInCoordinatesOn
      ((fun t => hK.heightPower (b i t) (π x)) * m i) (DM i)
    simpa only [Set.univ_inter] using hHeight.mul (hm i)
  have hSum : IsMeromorphicInCoordinatesOn (∑ i, summand i) (⋂ i, DM i) :=
    IsMeromorphicInCoordinatesOn.sum Finset.univ hD' (fun i _ =>
      (hSummand i).congr_mono hD' (Set.iInter_subset _ i) (fun _ _ => rfl))
  intro t ht htM
  have heq := r.eqOn_of_regularParameter hA hT hG hf hSum R (by
    intro s hs
    simpa only [Finset.sum_apply, summand] using hReg s hs)
  simpa only [Finset.sum_apply, summand] using heq ⟨ht, Set.mem_iInter.mpr htM⟩

end Continuation

set_option maxHeartbeats 1500000 in
/-- The Weyl sum gives the constant term of any continuation of a compact-finite split torus
Eisenstein section at every parameter in the common holomorphy domain. -/
theorem coverTorusContinuedConstantTerm : CoverTorusContinuedConstantTermStatement.{u, v} := by
  intro F _ _ G P M U A _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU E _ _ _
    π σ jU hπ hσ hjU K hK N d rho hN hrho hsmooth hcalc hKmax H χ hχ φ hφ
  classical
  let : IsClosedImmersion (iU ≫ p).hom.hom.left :=
    hU.1.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : IsAffine U.X.left := isAffine_of_isAffineHom (iU ≫ p).hom.hom.left
  let := r.isIso_subgroupMultiplication hG hU
  let π' := leviRetraction l iU hU.1.isNormal
  obtain ⟨k, w, c, hw, hc⟩ := exists_splitLevi_weylRepresentatives r hG hχ.1
  choose H' χ' hχ' hH' htransport using
    fun i => exists_conjugateTorusInducingCharacter hσ (hc i) hχ
  refine ⟨k, π', w, c, H', χ', inferInstance, levi_comp_leviRetraction l iU hU.1.isNormal,
    hc, hχ', hH', htransport, ?_⟩
  intro Ec Dc hEc Mc DM hMc lam hlam hlamM x
  have hφsm := hφ.1.1
  have hφaut : IsCoverAutomorphicFunctionOn hsmooth hcalc π (parabolicCoverSubgroup σ iU l jU)
      (K.comap (ofInfinite F G).toMonoidHom) rho φ :=
    ⟨hφsm.1, hφsm.2.1, hφ.2, hφsm.2.2.1, hφsm.2.2.2⟩
  have hCt := isMeromorphicInCoordinatesOn_coverParabolicConstantTerm r hA hT
    coverEisensteinMeromorphicContinuation hG hU hπ hσ hjU hKmax rho hN hrho hsmooth hcalc
    hφaut hEc x
  obtain ⟨Rct, hRct⟩ := coverTorusRegularConstantTerm (hK := hK) r hA hT hG hU hπ hσ hjU
    w c π' hw hc rho φ hφsm.2.1.1 hφsm.1 hφsm.2.2.2
  obtain ⟨Re, hRe⟩ := hEc.2
  choose RM hRM using fun i => (hMc i).2
  let bound : Option (Fin k) → ℝ
    | none => max Rct Re
    | some i => RM i
  let R := Finset.univ.sup' ⟨none, Finset.mem_univ _⟩ bound
  have hR : max Rct Re ≤ R := Finset.le_sup' bound (Finset.mem_univ none)
  have hRi (i : Fin k) : RM i ≤ R := Finset.le_sup' bound (Finset.mem_univ (some i))
  refine eq_twistedSum_of_regularParameter (hK := hK) (π := π) r hA hT hG
    (fun i => weylParameter l (c i) π') hCt (fun i => (hMc i).1 x) x R ?_ lam hlam hlamM
  intro t ht
  have hmono := fun {R'} (h : R' ≤ R) =>
    ParabolicRootPresentation.IsRegularParameter.mono r hA hT h ht
  rw [hRe t (hmono ((le_max_right _ _).trans hR)),
    hRct t (hmono ((le_max_left _ _).trans hR)) x]
  simp only [fun i => hRM i t (hmono (hRi i))]

end Langlands.Covering.CentralCover
