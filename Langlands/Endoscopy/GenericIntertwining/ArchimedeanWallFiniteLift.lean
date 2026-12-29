import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDescent

/-! # Product descent using only compact-finite injectivity -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Filter Set Function
open scoped _root_.Topology
open private continue_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests

open private linear_test from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallDescent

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

/-- A linear map in compact pictures whose restriction to compact-finite vectors
is an injection into the compact-finite vectors. -/
structure FiniteLift (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup)
    (δ : HilbertRepresentation.{v,e} S.zeroLeviSubgroup) (x : P.ComplexDual) (a : S.ComplexDual) where
  lift : P.normalizedInductionSmooth σ x →ₗ[ℂ] S.normalizedInductionSmooth δ a
  inj : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    ∀ H ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, lift F = lift H → F = H
  finite : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    lift F ∈ kFiniteVectors (Ind S δ a) R.maximalCompact

namespace FiniteLift

variable (X : FiniteLift σ δ x a) (Y : FiniteLift τ υ y b')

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
    refine X.inj _ (inPicture_kFinite x x _ hF) _
      ((kFiniteVectors (Ind P σ x) R.maximalCompact).smul_mem _ hF) ?_
    rw [inPicture_comp x y, hv _ (inPicture_kFinite x y _ hF), hu F hF, map_smul,
      inPicture_apply, inPicture_apply, flatTransport_trans, flatTransport_self, he, map_smul,
      flatTransport_trans, flatTransport_self]
  rw [pictureCoefficient, hs, map_smul, map_smul, smul_eq_mul]

end FiniteLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
