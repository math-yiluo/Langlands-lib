import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlatDerivative
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTests
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Analysis.CompactFunctionalFactorization

/-! # Passing from Hilbert tests to continuous tests on smooth induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.RealReductive.ParabolicPair Module
open scoped _root_.Topology
open private exists_extend_bounded from Langlands.Analysis.CompactFunctionalFactorization
open private scalarRep exists_spherical from Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlat

universe u v b i

private theorem exists_coordinates_dual {E B ι : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace E] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (e : E →ₗ[ℂ] (ι → B)) (he : Topology.IsInducing e)
    (L : E →ₗ[ℂ] ℂ) (hL : Continuous L) :
    ∃ (I : Finset ι) (T : I → B →L[ℂ] ℂ), ∀ F, L F = ∑ i, T i (e F i.val) := by
  classical
  let s := SeminormFamily.sigma
    (fun w : ι => fun _ : Unit => (normSeminorm ℂ B).comp (LinearMap.proj w))
  have hs : WithSeminorms s := withSeminorms_pi (fun _ : ι => norm_withSeminorms ℂ B)
  obtain ⟨t, C, hC, hbound⟩ := Seminorm.bound_comp_of_isInducing
    (p := (normSeminorm ℂ ℂ).comp L) hL.norm hs he
  let I : Finset ι := t.image Sigma.fst
  let r : E →ₗ[ℂ] (I → B) := LinearMap.pi fun i => (LinearMap.proj i.val).comp e
  have hr (F : E) : ‖L F‖ ≤ (C : ℝ) * ‖r F‖ := by
    refine (hbound F).trans ?_
    change (C : ℝ) * ((t.sup s) (e F)) ≤ (C : ℝ) * ‖r F‖
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    apply Seminorm.finset_sup_apply_le (norm_nonneg _)
    intro j hj
    exact norm_le_pi_norm (r F) ⟨j.1, Finset.mem_image.mpr ⟨j, hj, rfl⟩⟩
  obtain ⟨Λ, _, hΛ⟩ := exists_extend_bounded r L C C.coe_nonneg hr
  refine ⟨I, fun i => Λ.comp (ContinuousLinearMap.single ℂ (fun _ : I => B) i), fun F => ?_⟩
  rw [← hΛ]
  change Λ (r F) = ∑ i : I, Λ (Pi.single i (r F i))
  rw [← map_sum, Finset.univ_sum_single]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup}
  {Z : Type i} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
  {p : Z → P.ComplexDual} {q : Z → Q.ComplexDual} {U : Set Z}

section Word

variable (τ) (y : Q.ComplexDual) (hτ : τ.IsUnitary)
local notation "π" => Q.normalizedInduction τ y
local notation "T" => Q.smoothInductionToHilbert τ y hτ

/-- Every continuous scalar test of a smooth induced section is a finite sum of
Hilbert tests after word differentiation. -/
theorem exists_smoothTest_expansion (L : Q.normalizedInductionSmooth τ y →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology τ y, inferInstance] L) :
    ∃ (I : Finset (List ↥R.lieAlgebra)) (D : I → Q.normalizedInductionSpace τ y →L[ℂ] ℂ),
      ∀ F, L F = ∑ i, D i (HilbertSmooth.derivative R π i.val (T F)) := by
  let : TopologicalSpace ↥(Q.normalizedInductionSmooth τ y) := Q.smoothInductionTopology τ y
  let e := Q.smoothInductionHilbertEquiv τ y hτ
  exact exists_coordinates_dual ((HilbertSmooth.coordinates R π).comp e.toLinearEquiv.toLinearMap)
    ((HilbertSmooth.isEmbedding_coordinates R π).isInducing.comp e.toHomeomorph.isInducing)
    L hL

end Word

namespace SmoothTest

variable (τ) (y : Q.ComplexDual)

private def scalarExponent (ν : Q.ComplexDual) : Q.ComplexDual :=
  y - ν - ComplexDual.ofReal (P := Q) Q.rho

local notation "S" => Q.normalizedInductionSmooth (scalarRep Q)

private def scalarValue {η : Q.ComplexDual} (a : S η) (g : G) : ℂ := a.val g

/-- A scalar induced multiplier takes a section at `ν` into the fixed exponent `y`. -/
private def product {ν : Q.ComplexDual} (a : S (scalarExponent y ν))
    (F : Q.normalizedInductionSmooth τ ν) : Q.normalizedInductionSmooth τ y :=
  ⟨fun g => scalarValue a g • F.val g, by
    refine ⟨IsSmoothAlong.smul (c := scalarValue a) a.property.1 F.property.1, ?_⟩
    intro g m X n
    have hac : scalarValue a (g * m * Q.coverA (MonoidHom.id G) X * n) =
        Complex.exp (-(y X - ν X - (Q.rho X : ℂ) + (Q.rho X : ℂ))) * scalarValue a g :=
      a.property.2 g m X n
    dsimp only
    rw [hac, F.property.2, map_smul]
    rw [smul_smul, smul_smul, mul_right_comm, ← Complex.exp_add]
    congr 3
    ring⟩

private def scalarCompact {η : Q.ComplexDual} (a : S η) : Q.compactInvariant :=
  ⟨Q.normalizedInductionCompactRestriction (scalarRep Q) η a, by
    intro k m hm
    exact isCompactCovariant_normalizedInductionCompactRestriction a k m m.property hm⟩

private def scalarCompactLinear (η : Q.ComplexDual) : S η →ₗ[ℂ] Q.compactInvariant where
  toFun := scalarCompact
  map_add' a b := by ext k; rfl
  map_smul' c a := by ext k; rfl

private theorem scalarCompact_flat {η ξ : Q.ComplexDual} (a : S η) :
    scalarCompactLinear ξ (flatTransport (scalarRep Q) η ξ a) = scalarCompact a := by
  ext k
  exact flatTransport_compact (scalarRep Q) η ξ a k

private theorem embed_product {ν : Q.ComplexDual} (a : S (scalarExponent y ν))
    (F : Q.normalizedInductionSmooth τ ν) :
    Q.normalizedInductionEmbed τ y (product τ y a F) =
      inductionMul τ y y (scalarCompact a)
        (Q.normalizedInductionEmbed τ y (flatTransport τ ν y F)) := by
  rw [normalizedInductionEmbed_eq_compactPictureVector,
    normalizedInductionEmbed_eq_compactPictureVector, inductionMul_compactPictureVector]
  apply Q.compactPictureVector_congr
  ext k
  change scalarValue a k • F.val k = scalarValue a k • (flatTransport τ ν y F).val k
  rw [flatTransport_compact]

private theorem derivative_product {ν : Q.ComplexDual} (X : R.lieAlgebra)
    (a : S (scalarExponent y ν)) (F : Q.normalizedInductionSmooth τ ν) :
    indDerivative τ y X (product τ y a F) =
      product τ y a (indDerivative τ ν X F) +
        product τ y (indDerivative (scalarRep Q) (scalarExponent y ν) X a) F := by
  apply ext_compact
  intro k
  have ha : HasDerivAt (fun t : ℝ => scalarValue a ((R.exp (t • X))⁻¹ * k))
      (scalarValue (indDerivative (scalarRep Q) _ X a) k) 0 :=
    hasDerivAt_ind_compact (scalarRep Q) _ X a k
  have h := ha.fun_smul (hasDerivAt_ind_compact τ ν X F k)
  simp only [zero_smul, R.exp_zero, inv_one, one_mul] at h
  exact (hasDerivAt_ind_compact τ y X (product τ y a F) k).unique h

variable {τ y}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}

private theorem differentiableOn_product
    (h : ∀ {x} (H : P.normalizedInductionSmooth σ x) (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ),
      DifferentiableOn ℂ (pictureCoefficient x y A H L) U)
    {a} (ha : FlatCombination (scalarRep Q) (fun z => scalarExponent y (q z)) a)
    {F} (hF : FlatCombination σ p F)
    (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ) :
    DifferentiableOn ℂ
      (fun z => L (Q.normalizedInductionEmbed τ y (product τ y (a z) (A z (F z))))) U := by
  simp only [embed_product]
  let V z := Q.normalizedInductionEmbed τ y (flatTransport τ (q z) y (A z (F z)))
  let M (z : Z) : S (scalarExponent y (q z)) →ₗ[ℂ] ℂ :=
    L.toLinearMap.comp ((ContinuousLinearMap.apply ℂ (Q.normalizedInductionSpace τ y) (V z)).toLinearMap.comp
      ((inductionMul τ y y).comp (scalarCompactLinear _)))
  refine ha.differentiableOn M ?_
  intro η b
  change DifferentiableOn ℂ (fun z => L (inductionMul τ y y
    (scalarCompactLinear _ (flatTransport (scalarRep Q) η (scalarExponent y (q z)) b)) (V z))) U
  simp only [scalarCompact_flat]
  let L' := L.comp (inductionMul τ y y (scalarCompact b))
  let N (z : Z) := L'.toLinearMap.comp ((Q.normalizedInductionEmbed τ y).comp
    ((flatTransport τ (q z) y).toLinearMap.comp (A z).toLinearMap))
  exact hF.differentiableOn N (fun H => h H L')

private theorem differentiableOn_word (hσ : σ.IsUnitary) (hτ : τ.IsUnitary)
    (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hA : ∀ z ∈ U, Continuous[P.smoothInductionTopology σ (p z),
      Q.smoothInductionTopology τ (q z)] (A z))
    (h : ∀ {x} (H : P.normalizedInductionSmooth σ x) (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ),
      DifferentiableOn ℂ (pictureCoefficient x y A H L) U)
    (w : List ↥R.lieAlgebra)
    {a} (ha : FlatCombination (scalarRep Q) (fun z => scalarExponent y (q z)) a)
    {F} (hF : FlatCombination σ p F)
    (L : Q.normalizedInductionSpace τ y →L[ℂ] ℂ) :
    DifferentiableOn ℂ (fun z => L (HilbertSmooth.derivative R (Q.normalizedInduction τ y) w
      (Q.smoothInductionToHilbert τ y hτ (product τ y (a z) (A z (F z)))))) U := by
  induction w using List.reverseRecOn generalizing a F with
  | nil => exact differentiableOn_product h ha hF L
  | append_singleton w X ih =>
    have hs : Differentiable ℂ (fun z => scalarExponent y (q z)) :=
      ((differentiable_const _).sub hq).sub (differentiable_const _)
    refine ((ih ha (hF.derivative hp X)).add (ih (ha.derivative hs X) hF)).congr ?_
    intro z hz
    rw [← HilbertSmooth.derivative_operator, Q.operator_smoothInductionToHilbert]
    change L (HilbertSmooth.derivative R (Q.normalizedInduction τ y) w
      (Q.smoothInductionToHilbert τ y hτ (indDerivative τ y X (product τ y (a z) (A z (F z)))))) = _
    rw [derivative_product, ← map_indDerivative σ _ τ _ hσ hτ (A z) (hA z hz)]
    simp only [map_add, Pi.add_apply]
    exact map_add L _ _

end SmoothTest

/-- Test in a fixed smooth model of the target by a linear functional. -/
def smoothPictureCoefficient (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSmooth τ y →ₗ[ℂ] ℂ) (z : Z) : ℂ :=
  L (inPicture x y (A z) F)

open SmoothTest in
/-- Holomorphy on all flat inputs against Hilbert tests implies holomorphy
against every continuous linear functional for the smooth induction topology. -/
theorem differentiableOn_smoothPictureCoefficient {x : P.ComplexDual} {y : Q.ComplexDual}
    {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
    (hσ : σ.IsUnitary) (hτ : τ.IsUnitary) (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hA : ∀ z ∈ U, Continuous[P.smoothInductionTopology σ (p z),
      Q.smoothInductionTopology τ (q z)] (A z))
    (h : ∀ {r} (H : P.normalizedInductionSmooth σ r) (D : Q.normalizedInductionSpace τ y →L[ℂ] ℂ),
      DifferentiableOn ℂ (pictureCoefficient r y A H D) U)
    (F : P.normalizedInductionSmooth σ x)
    (L : Q.normalizedInductionSmooth τ y →ₗ[ℂ] ℂ)
    (hL : Continuous[Q.smoothInductionTopology τ y, inferInstance] L) :
    DifferentiableOn ℂ (smoothPictureCoefficient x y A F L) U := by
  obtain ⟨I, D, hD⟩ := exists_smoothTest_expansion τ y hτ L hL
  obtain ⟨b, hb⟩ := exists_spherical (P := Q) 0
  let a (z : Z) := flatTransport (scalarRep Q) 0 (scalarExponent y (q z)) b
  have he (z : Z) (H : Q.normalizedInductionSmooth τ (q z)) :
      product τ y (a z) H = flatTransport τ (q z) y H := by
    apply ext_compact
    intro k
    change scalarValue (a z) k • H.val k = _
    have hak : scalarValue (a z) k = 1 :=
      (flatTransport_compact (scalarRep Q) _ _ b k).trans (hb k)
    rw [hak, one_smul, flatTransport_compact]
  unfold smoothPictureCoefficient
  simp only [hD, inPicture_apply, ← he]
  exact DifferentiableOn.fun_sum (fun i _ =>
    differentiableOn_word hσ hτ hp hq hA h i.val (.flat b) (.flat F) (D i))

end Langlands.Endoscopy.GenericIntertwining.SmoothModel
