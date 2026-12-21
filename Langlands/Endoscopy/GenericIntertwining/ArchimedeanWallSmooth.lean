import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallAction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallValue
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests
import Langlands.Representation.RealReductive.SmoothInductionTopology

/-! # Regular special values on smooth induced representations -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean
open Filter Function _root_.Topology
open scoped _root_.Topology ComplexConjugate Uniformity _root_.InnerProductSpace

universe u v b c

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,c} Q.zeroLeviSubgroup}

attribute [local instance high] ParabolicPair.smoothInductionUniformSpace
  ParabolicPair.smoothInductionTopology

section Topology

variable (σ) (x : P.ComplexDual)

/-- Hilbert embedding equipped with its continuity for the smooth topology. -/
def embed : P.normalizedInductionSmooth σ x →L[ℂ] P.normalizedInductionSpace σ x :=
  ⟨P.normalizedInductionEmbed σ x, P.continuous_normalizedInductionEmbed σ x⟩

theorem polynormable_smooth : PolynormableSpace ℂ (P.normalizedInductionSmooth σ x) := by
  let : CompactSpace ↥(R.coverMaximalCompact (MonoidHom.id G)) :=
    inferInstanceAs (CompactSpace ↥R.maximalCompact)
  exact _root_.Topology.IsInducing.polynormableSpace
    (f := coverInducedSectionWordMap (MonoidHom.id G) P (P.idCoverRep σ) x)
    (isInducing_coverInducedSectionWordMap (MonoidHom.id G) P (P.idCoverRep σ) x)

theorem baire_smooth (hσ : σ.IsUnitary) : BaireSpace (P.normalizedInductionSmooth σ x) := by
  let := P.isUniformAddGroup_smoothInduction σ x
  let := P.completeSpace_smoothInduction σ x hσ
  let := P.firstCountableTopology_smoothInduction σ x
  let : (𝓤 (P.normalizedInductionSmooth σ x)).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    infer_instance
  infer_instance

end Topology

set_option maxHeartbeats 600000 in
theorem continuous_smooth_isometry (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    {x : P.ComplexDual} {y : Q.ComplexDual}
    (S : P.normalizedInductionSmooth σ x →ₗ[ℂ] Q.normalizedInductionSmooth τ y)
    (hn : ∀ F, ‖embed τ y (S F)‖ = ‖embed σ x F‖) : Continuous S := by
  let := P.isUniformAddGroup_smoothInduction σ x
  let := Q.isUniformAddGroup_smoothInduction τ y
  let := P.completeSpace_smoothInduction σ x hσ
  let := Q.completeSpace_smoothInduction τ y hτ
  let := P.firstCountableTopology_smoothInduction σ x
  let := Q.firstCountableTopology_smoothInduction τ y
  let := P.continuousSMul_smoothInduction σ x
  let := Q.continuousSMul_smoothInduction τ y
  let : ContinuousSMul ℝ (P.normalizedInductionSmooth σ x) := IsScalarTower.continuousSMul ℂ
  let : ContinuousSMul ℝ (Q.normalizedInductionSmooth τ y) := IsScalarTower.continuousSMul ℂ
  let := P.locallyConvexSpace_smoothInduction σ x
  let := Q.locallyConvexSpace_smoothInduction τ y
  let := P.t2Space_smoothInduction σ x
  let := baire_smooth σ x hσ
  exact continuous_of_isometry (j := embed σ x) (k := embed τ y) (S := S)
    (embed_injective τ y) hn

variable {a : ℂ} {l : Filter ℂ} {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {c d m : ℂ → ℂ}

/-- A pole bound tested on each fixed smooth section in the pictures at `a`. -/
def Poles (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) (a : ℂ) : Prop :=
  ∀ F, HasPoleBound (fun z => inPicture (p a) (q a) (A z) F) a

/-- The limiting smooth intertwiner is continuous and isometric for the Hilbert
norms, with both weak and Hilbert regularity at the center. -/
def SpecialValue (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) (c : ℂ → ℂ)
    (a : ℂ) (S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))) : Prop :=
  Regular (embed τ (q a)) (c • fun z => inPicture (p a) (q a) (A z)) a S.toLinearMap ∧
    Continuous S ∧ ∀ F, ‖Q.normalizedInductionEmbed τ (q a) (S F)‖ =
      ‖P.normalizedInductionEmbed σ (p a) F‖

/-- Insert the regular value in the family between the varying spaces. -/
def normalized (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) (c : ℂ → ℂ)
    (a : ℂ) (S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))) :
    ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)) :=
  update (fun z => c z • A z) a S

@[simp] theorem normalized_same
    (S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))) : normalized A c a S a = S :=
  update_self _ _ _

theorem normalized_ne (S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))) {z : ℂ}
    (hz : z ≠ a) : normalized A c a S z = c z • A z :=
  update_of_ne hz _ _

theorem SpecialValue.analyticAt {S : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a))}
    (h : SpecialValue A c a S) (F : P.normalizedInductionSmooth σ (p a))
    (L : Q.normalizedInductionSpace τ (q a) →L[ℂ] ℂ) :
    AnalyticAt ℂ (pictureCoefficient (p a) (q a) (normalized A c a S) F L) a := by
  apply (L.analyticAt _ |>.comp (h.1 F).1).congr
  apply Eventually.of_forall
  intro z
  change L (embed τ (q a)
    (fill (c • fun t => inPicture (p a) (q a) (A t)) a S.toLinearMap z F)) =
    L (embed τ (q a) (inPicture (p a) (q a) (normalized A c a S z) F))
  by_cases hz : z = a
  · subst z
    rw [fill_same, normalized_same, inPicture_base]
    rfl
  rw [fill_ne _ hz, normalized_ne _ hz, inPicture_smul]
  rfl

private theorem exists_specialValue [l.NeBot] (hl : l ≤ 𝓝[≠] a) (hσ : σ.IsUnitary)
    (hτ : τ.IsUnitary) (hp : Tendsto p l (𝓝 (p a))) (hq : Tendsto q l (𝓝 (q a)))
    (S : P.normalizedInductionSmooth σ (p a) →ₗ[ℂ] Q.normalizedInductionSmooth τ (q a))
    (hr : Regular (embed τ (q a)) (c • fun z => inPicture (p a) (q a) (A z)) a S)
    (hi : ∀ᶠ z in l, ∀ F, ‖embed τ (q a) (c z • inPicture (p a) (q a) (A z) F)‖ =
      ‖embed σ (p a) F‖)
    (hn : ∀ F, ‖embed τ (q a) (S F)‖ = ‖embed σ (p a) F‖) :
    ∃ D, SpecialValue A c a D ∧ D.toLinearMap = S := by
  have h := intertwines_of_picture_limit hp hq (fun z => c z • A z) S
  have hinter : ∀ g F, S (Ind P σ (p a) g F) = Ind Q τ (q a) g (S F) := by
    apply h
    intro f F hf
    simp only [inPicture_smul]
    exact hr.vary (j := embed σ (p a)) hl hi (u := f) (v := F) hf
  let D : (Ind P σ (p a)).IntertwiningMap (Ind Q τ (q a)) :=
    ⟨S, fun g => LinearMap.ext (hinter g)⟩
  exact ⟨D, ⟨hr, continuous_smooth_isometry hσ hτ S hn, hn⟩, rfl⟩

section Transport

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {x ν : P.ComplexDual} {y μ : Q.ComplexDual}
  {U : (Ind P σ ν).IntertwiningMap (Ind Q τ μ)}
  {V : (Ind Q τ μ).IntertwiningMap (Ind P σ ν)}

theorem embed_flatTransport (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (x ν : P.ComplexDual) (F : P.normalizedInductionSmooth σ x) :
    (P.normalizedInductionEmbed σ ν (flatTransport σ x ν F) :
      MeasureTheory.Lp σ.Space 2 R.maximalCompactHaar) = P.normalizedInductionEmbed σ x F := by
  change ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
      (P.normalizedInductionCompactRestriction σ ν (flatTransport σ x ν F)) =
    ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.normalizedInductionCompactRestriction σ x F)
  exact congrArg (ContinuousMap.toLp 2 R.maximalCompactHaar ℂ)
    (ContinuousMap.ext (flatTransport_compact σ x ν F))

theorem paired_inPicture (x : P.ComplexDual) (y : Q.ComplexDual)
    (h : Paired (P.normalizedInductionEmbed σ ν) (Q.normalizedInductionEmbed τ μ)
      U.toLinearMap V.toLinearMap) :
    Paired (embed σ x).toLinearMap (embed τ y).toLinearMap (inPicture x y U) (inPicture y x V) := by
  intro F D
  let f := flatTransport σ x ν F
  let d := flatTransport τ y μ D
  have ht := h f d
  change ⟪(Q.normalizedInductionEmbed τ μ (U f) : MeasureTheory.Lp τ.Space 2 R.maximalCompactHaar),
      (Q.normalizedInductionEmbed τ μ d : MeasureTheory.Lp τ.Space 2 R.maximalCompactHaar)⟫_ℂ =
    ⟪(P.normalizedInductionEmbed σ ν f : MeasureTheory.Lp σ.Space 2 R.maximalCompactHaar),
      (P.normalizedInductionEmbed σ ν (V d) : MeasureTheory.Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ at ht
  change ⟪(Q.normalizedInductionEmbed τ y (flatTransport τ μ y (U f)) :
      MeasureTheory.Lp τ.Space 2 R.maximalCompactHaar),
      (Q.normalizedInductionEmbed τ y D : MeasureTheory.Lp τ.Space 2 R.maximalCompactHaar)⟫_ℂ =
    ⟪(P.normalizedInductionEmbed σ x F : MeasureTheory.Lp σ.Space 2 R.maximalCompactHaar),
      (P.normalizedInductionEmbed σ x (flatTransport σ ν x (V d)) :
        MeasureTheory.Lp σ.Space 2 R.maximalCompactHaar)⟫_ℂ
  rw [embed_flatTransport, embed_flatTransport, ← embed_flatTransport τ y μ D,
    ← embed_flatTransport σ x ν F]
  exact ht

private theorem product_inPicture (x : P.ComplexDual) (y : Q.ComplexDual) {r : ℂ}
    (h : ∀ F, V (U F) = r • F) (F : P.normalizedInductionSmooth σ x) :
    inPicture y x V (inPicture x y U F) = r • F := by
  simp only [inPicture_apply, flatTransport_trans, flatTransport_self, h, map_smul]

end Transport

set_option maxHeartbeats 1000000 in
/-- Smooth specialization for a single complex wall variable. The two product
identities and adjointness concern the original maps between the moving fibers. -/
theorem specialize_smooth [l.NeBot] (hl : l ≤ 𝓝[≠] a) (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (hp : Tendsto p l (𝓝 (p a))) (hq : Tendsto q l (𝓝 (q a)))
    (hA : Poles A a) (hB : Poles B a) (hc : MeromorphicAt c a) (hd : MeromorphicAt d a)
    (hprod : ∀ᶠ z in 𝓝[≠] a, ProductScalar (A z).toLinearMap (B z).toLinearMap (m z))
    (hn : ∀ᶠ z in 𝓝[≠] a, c z * d z * m z = 1)
    (hadj : ∀ᶠ z in l, Paired (P.normalizedInductionEmbed σ (p z))
      (Q.normalizedInductionEmbed τ (q z)) (A z).toLinearMap (B z).toLinearMap)
    (hconj : ∀ᶠ z in l, d z = conj (c z)) :
    ∃ S T, SpecialValue A c a S ∧ SpecialValue B d a T ∧
      LeftInverse T S ∧ RightInverse T S ∧
      ∀ᶠ z in 𝓝 a, LeftInverse (normalized B d a T z) (normalized A c a S z) ∧
        RightInverse (normalized B d a T z) (normalized A c a S z) := by
  let x := p a
  let y := q a
  let j := embed σ x
  let k := embed τ y
  let U := fun z => inPicture x y (A z)
  let V := fun z => inPicture y x (B z)
  have hpr : ∀ᶠ z in 𝓝[≠] a, ProductScalar (U z) (V z) (m z) := by
    filter_upwards [hprod] with z hz
    exact ⟨product_inPicture x y (U := A z) (V := B z) hz.1,
      product_inPicture y x (U := B z) (V := A z) hz.2⟩
  have ha : ∀ᶠ z in l, Paired j.toLinearMap k.toLinearMap (U z) (V z) :=
    hadj.mono fun z hz => paired_inPicture x y (U := A z) (V := B z) hz
  let := P.isUniformAddGroup_smoothInduction σ x
  let := Q.isUniformAddGroup_smoothInduction τ y
  let := P.completeSpace_smoothInduction σ x hσ
  let := Q.completeSpace_smoothInduction τ y hτ
  let := polynormable_smooth σ x
  let := polynormable_smooth τ y
  obtain ⟨hi, e, he, he', he₁, he₂⟩ := specialize (j := j) (k := k) (A := U) (B := V)
    (embed_injective σ x) (embed_injective τ y) hl hA hB hc hd hpr hn ha hconj
  have hiso : ∀ᶠ z in l, (∀ F, ‖k ((c • U) z F)‖ = ‖j F‖) ∧
      (∀ D, ‖j ((d • V) z D)‖ = ‖k D‖) := by
    filter_upwards [hi.filter_mono hl, ha, hconj] with z hz hz' hz''
    have h := hz'.rescale hz''
    exact ⟨h.isometry hz.1, h.symm.isometry hz.2⟩
  obtain ⟨S, hS, hSe⟩ := exists_specialValue (A := A) (c := c) hl hσ hτ hp hq
    e.toLinearMap he (hiso.mono fun _ h => h.1) he₁
  obtain ⟨T, hT, hTe⟩ := exists_specialValue (A := B) (c := d) hl hτ hσ hq hp
    e.symm.toLinearMap he' (hiso.mono fun _ h => h.2) he₂
  have hst : LeftInverse T S ∧ RightInverse T S := by
    change LeftInverse T.toLinearMap S.toLinearMap ∧ RightInverse T.toLinearMap S.toLinearMap
    rw [hSe, hTe]
    exact ⟨e.left_inv, e.right_inv⟩
  refine ⟨S, T, hS, hT, hst.1, hst.2, ?_⟩
  apply (eventually_nhdsWithin_iff.mp (hprod.and hn)).mono
  intro z hz
  by_cases heq : z = a
  · subst z
    rw [normalized_same, normalized_same]
    exact hst
  rw [normalized_ne _ heq, normalized_ne _ heq]
  exact (hz heq).1.rescale (hz heq).2

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
