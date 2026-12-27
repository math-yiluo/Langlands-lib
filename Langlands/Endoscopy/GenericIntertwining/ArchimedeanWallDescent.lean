import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallLineTests

/-! # Descent of the unnormalized product along compact-picture embeddings -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Filter Set Function
open scoped _root_.Topology
open private continue_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests

universe u v b d e f

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {δ : HilbertRepresentation.{v,e} S.zeroLeviSubgroup}
  {υ : HilbertRepresentation.{v,f} T.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {r : ℂ → S.ComplexDual} {s : ℂ → T.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {U : ∀ z, (Ind S δ (r z)).IntertwiningMap (Ind T υ (s z))}
  {V : ∀ z, (Ind T υ (s z)).IntertwiningMap (Ind S δ (r z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {a : S.ComplexDual} {b' : T.ComplexDual}
  {z : ℂ} {D : WallSpectrum}

/-- Scalar tests on compact-finite inputs in one pair of pictures. -/
structure CompactCurve (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))) : Prop where
  mero : Tested x y A (fun f => MeromorphicOn f univ)
  regular : ∀ t, ∀ᶠ z in 𝓝[≠] t, Tested x y A (fun f => ContinuousAt f z)

theorem CurveRegularity.compactCurve (h : CurveRegularity A) (x : P.ComplexDual)
    (y : Q.ComplexDual) : CompactCurve x y A := by
  refine ⟨fun F _ L t _ => h.1 x y F L t, fun t => ?_⟩
  filter_upwards [h.2.1 t] with w hw
  exact fun F _ L => hw x y F L

theorem CompactCurve.comp {C : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind S δ (r z))}
    (hC : CompactCurve y a C) (hA : CompactCurve x y A)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) :
    CompactCurve x a (fun t => (C t).comp (A t)) := by
  refine ⟨hC.mero.comp_line hA.mero ha, fun t => ?_⟩
  filter_upwards [hC.regular t, hA.regular t] with w hc hw
  exact Tested.comp_limit (l := 𝓝 w) (s := w) hc hw ha

private theorem linear_test (hA : CompactCurve x y A)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hc : Tested x y A (fun f => ContinuousAt f z))
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (L : Module.Dual ℂ (Q.normalizedInductionSmooth τ y)) :
    MeromorphicOn (fun w => L (inPicture x y (A w) F)) univ ∧
    ContinuousAt (fun w => L (inPicture x y (A w) F)) z := by
  obtain ⟨n, Z, M, _, he⟩ := inPicture_expansion x y A ha hF
  have h (w : ℂ) : L (inPicture x y (A w) F) =
      ∑ j, pictureCoefficient x y A F (M j) w * L (Z j) := by
    rw [he w, map_sum]
    simp only [map_smul, smul_eq_mul, pictureCoefficient]
  simp only [h]
  exact ⟨MeromorphicOn.fun_sum fun j _ => fun w hw =>
    (hA.mero F hF (M j) w hw).mul (MeromorphicAt.const _ _),
    tendsto_finsetSum (f := fun j w => pictureCoefficient x y A F (M j) w * L (Z j))
      (a := fun j => pictureCoefficient x y A F (M j) z * L (Z j)) _ fun j _ =>
        ((hc F hF (M j)).mul continuousAt_const).tendsto⟩

/-- A linear embedding in fixed pictures preserving compact-finite vectors. -/
structure PictureEmbedding (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (δ : HilbertRepresentation.{v,e} S.zeroLeviSubgroup) (x : P.ComplexDual) (a : S.ComplexDual) where
  lift : P.normalizedInductionSmooth σ x →ₗ[ℂ] S.normalizedInductionSmooth δ a
  inj : Injective lift
  finite : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    lift F ∈ kFiniteVectors (Ind S δ a) R.maximalCompact

namespace PictureEmbedding

variable (X : PictureEmbedding σ δ x a) (Y : PictureEmbedding τ υ y b')

/-- The square commutes on accumulating sets which may depend on the input. -/
def Matches (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (U : ∀ z, (Ind S δ (r z)).IntertwiningMap (Ind T υ (s z))) : Prop :=
  ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, ∃ t : ℂ, ∃ᶠ z in 𝓝[≠] t,
    Y.lift (inPicture x y (A z) F) = inPicture a b' (U z) (X.lift F)

variable {X Y}

set_option maxHeartbeats 600000 in
theorem Matches.propagate (h : X.Matches Y A U)
    (hA : CompactCurve x y A) (hU : CompactCurve a b' U)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact) (t : ℂ) :
    ∀ᶠ z in 𝓝[≠] t, ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      Y.lift (inPicture x y (A z) F) = inPicture a b' (U z) (X.lift F) := by
  filter_upwards [hA.regular t, hU.regular t] with w hc hd
  intro F hF
  apply embed_injective υ b'
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro L
  let M := L.toLinearMap.comp ((T.normalizedInductionEmbed υ b').comp Y.lift)
  obtain ⟨hm, ht⟩ := linear_test hA ha hc hF M
  obtain ⟨v, hv⟩ := h F hF
  refine continue_eq hm (hU.mero _ (X.finite F hF) L) (a := v) ?_ ht (hd _ (X.finite F hF) L)
  exact hv.mono fun z hz => congrArg (fun D => L (T.normalizedInductionEmbed υ b' D)) hz

set_option maxHeartbeats 800000 in
theorem Matches.productTests (h : X.Matches Y A U) (h' : Y.Matches X B V)
    (hA : CompactCurve x y A) (hB : CompactCurve y x B)
    (hU : CompactCurve a b' U) (hV : CompactCurve b' a V)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    {t : ℂ} (hp : ∀ᶠ z in 𝓝[≠] t, ∀ F, V z (U z F) = (D.density z)⁻¹ • F) :
    ProductTests D x A B := by
  intro F hF L
  refine ⟨t, Filter.Eventually.frequently ?_⟩
  filter_upwards [h.propagate hA hU ha t, h'.propagate hB hV hb t, hp] with w hu hv he
  have hs : inPicture x x ((B w).comp (A w)) F = (D.density w)⁻¹ • F := by
    apply X.inj
    rw [inPicture_comp x y, hv _ (inPicture_kFinite x y _ hF), hu F hF, map_smul,
      inPicture_apply, inPicture_apply, flatTransport_trans, flatTransport_self, he, map_smul,
      flatTransport_trans, flatTransport_self]
  rw [pictureCoefficient, hs, map_smul, map_smul, smul_eq_mul]

end PictureEmbedding
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
