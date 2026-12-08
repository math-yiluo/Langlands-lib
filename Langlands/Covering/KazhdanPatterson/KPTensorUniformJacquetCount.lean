import Langlands.Covering.KazhdanPatterson.KPUniformJacquetInductionLength
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalWeakSupport
import Langlands.Covering.KazhdanPatterson.RefinedCoveredTensorQuotient
import Langlands.Covering.KazhdanPatterson.RefinedCoverLeviFunctorIsos
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Representation.Clifford.CoinductionDescent

/-! # Uniform Jacquet counts from the cuspidal range of a refinement -/

noncomputable section

namespace Langlands

universe u v w

/-- Pullback along a surjective homomorphism preserves composition length. -/
theorem repLength_comp_surjective {G : Type u} {H : Type v} [Group G] [Group H]
    {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (φ : H →* G) (hφ : Function.Surjective φ) : repLength (ρ.comp φ) = repLength ρ := by
  let e := (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ.comp φ)).symm.trans
    ((Clifford.subrepresentationCompSurjectiveOrderIso φ hφ ρ).trans
      (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := ρ)))
  unfold repLength
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  exact Order.krullDim_eq_of_orderIso e

namespace KazhdanPatterson

open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The inducing representation embeds into the relative normalized induction of a
quasicuspidal representation from the covered Levi of a refinement. -/
def KPRefinementCuspidalRange (B : BlockShape r) (S : BlockRefinement B)
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) : Prop :=
  letI := D.topology
  ∃ X : SmoothRep.{0, u, u} ℂ (leviPreimage (B.flatten S) σ),
    IsKPLeviQuasicuspidal σ D hn (B.flatten S) X.representation ∧
      τ.IsSubrepresentation ((refinedCoveredInductionFunctor B S σ D hn).obj X)

/-- A relative cuspidal embedding gives the corresponding embedding in the standard
covered Levi family. -/
theorem KPRefinementCuspidalRange.exists_standardEmbedding
    {B : BlockShape r} {S : BlockRefinement B} {I J : Finset (Fin (r - 1))}
    (hIJ : I ⊆ J) (hI : kpRootShape r I = B.flatten S) (hJ : kpRootShape r J = B)
    {τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)}
    (hτ : KPRefinementCuspidalRange σ D hn B S τ) :
    letI := D.topology
    ∃ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I),
      IsKPStandardCuspidal σ D hn I A ∧
        (SmoothRep.pullback (kpShapeLeviEquiv σ D J hJ) τ).IsSubrepresentation
          ((kpLeviInduction σ D hn hIJ).obj A) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  obtain ⟨X, hX, f, hf⟩ := hτ
  let e := kpShapeLeviEquiv σ D J hJ
  let E := refinedCoveredInductionKPLeviIso σ D hn B S hIJ hI hJ X
  exact ⟨SmoothRep.pullback (kpShapeLeviEquiv σ D I hI) X,
    isKPStandardCuspidal_of_shape σ D hn I hI X hX,
    (SmoothRep.pullbackFunctor e).map f ≫ E.hom,
    (SmoothRep.hom_hom_injective E).comp hf⟩

set_option maxHeartbeats 1300000 in
/-- The uniform Jacquet count, expressed for induction and Jacquet restriction on actual
block shapes, follows from a relative cuspidal embedding and irreducible relative Jacquet
module. -/
theorem KPRefinementCuspidalRange.repLength_uniformJacquet_induction
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    {B : BlockShape r} {S : BlockRefinement B} {d : ℕ} (hd : 0 < d)
    (hC : ∀ i, (B.flatten S).size i = d)
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B)
    (hτ : KPRefinementCuspidalRange σ D hn B S τ.obj)
    (hR : letI := D.topology; ((refinedCoveredFineJacquetFunctor B S σ D hn).obj τ.obj).IsIrreducible) :
    letI := D.topology
    repLength ((kpNormalizedJacquet σ D hn ε (B.flatten S)).obj
      ((kpNormalizedInduction σ D hn ε B).obj τ)).obj.representation =
      (Nat.card (KPWholeTargetRepresentatives (BlockShape.leviRootSubsetEquiv r (B.flatten S))
        (BlockShape.leviRootSubsetEquiv r B) Finset.univ) : ℕ∞) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let I := BlockShape.leviRootSubsetEquiv r (B.flatten S)
  let J := BlockShape.leviRootSubsetEquiv r B
  have hI : kpRootShape r I = B.flatten S := kpRootShape_leviRootSubsetEquiv _ _
  have hJ : kpRootShape r J = B := kpRootShape_leviRootSubsetEquiv _ _
  have hIJ : I ⊆ J := leviRootSubsetEquiv_flatten_subset B S
  let τ' := SmoothRep.pullback (kpShapeLeviEquiv σ D J hJ) τ.obj
  obtain ⟨A, hA, hf⟩ := hτ.exists_standardEmbedding σ D hn hIJ hI hJ
  let E := refinedCoveredFineJacquetKPLeviIso σ D hn B S hIJ hI hJ τ.obj
  have hirr : ((kpLeviJacquet σ D hn hIJ).obj τ').IsIrreducible :=
    SmoothRep.isIrreducible_of_iso E ((smoothPullback_isIrreducible_iff _ _).mpr hR)
  have hu : ∀ i, (kpRootShape r I).size i = d := by rw [hI]; exact hC
  have hc := kpLeviJacquet_induction_uniform_length σ D hn hIJ (Finset.subset_univ J) hd hu
    A hA τ' hf.isSubquotient hirr
  let P := (kpNormalizedInduction σ D hn ε B).obj τ
  let R := (kpNormalizedJacquet σ D hn ε (B.flatten S)).obj P
  let iP := kpNormalizedInductionShapeIso σ D hn ε J hJ τ
  let jP := kpNormalizedJacquetShapeIso σ D hn ε I hI P
  let eP := jP ≪≫ (kpLeviJacquet σ D hn (Finset.subset_univ I)).mapIso iP
  exact (repLength_comp_surjective R.obj.representation
    (kpShapeLeviEquiv σ D I hI).toMonoidHom (kpShapeLeviEquiv σ D I hI).surjective).symm.trans
      ((repLength_congr (SmoothRep.equivOfIso eP)).trans hc)

end Cover

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option maxHeartbeats 1300000 in
/-- For irreducible coarse factors, the coarse tensor lies in the cuspidal range when the
factor Jacquet modules are tensors of quasicuspidal fine factors and the coarse, inner,
and flattened block comparison cochains are identically one. -/
theorem KPRefinementCuspidalRange.of_tensor {r : ℕ} {B : BlockShape r} {S : BlockRefinement B}
    (hB : 0 < B.length) (hS : ∀ i, 0 < (S i).length) (hC : 0 < (B.flatten S).length)
    {m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id _) (B.leviEmbedding F)}
    {mᵢ : ∀ i, NormalizedTwoCocycle.MapData (blockLeviCocycle (S i) (fun j => K ((S i).size j)) H c)
      (𝒢 (B.size i)) (MonoidHom.id _) ((S i).leviEmbedding F)}
    {m₀ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (B.flatten S) (fun k => K ((B.flatten S).size k)) H c)
      (𝒢 r) (MonoidHom.id _) ((B.flatten S).leviEmbedding F)}
    (hm : ∀ g, m.cochain g = 1) (hmᵢ : ∀ i g, (mᵢ i).cochain g = 1) (hm₀ : ∀ g, m₀.cochain g = 1)
    {π : ∀ i : Fin B.length, 𝓡 (B.size i)}
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    {ω : Subgroup.center (𝒢 r).Extension →* ℂˣ}
    {τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B}
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m hA
      (fun i => D (B.size i)) hB π ω τ)
    {α : ∀ k : Fin (B.flatten S).length, 𝓡 ((B.flatten S).size k)}
    (hα : ∀ k, letI := (D ((B.flatten S).size k)).topology
      IsKPQuasicuspidal (𝒢 ((B.flatten S).size k)) (D ((B.flatten S).size k)) hn (α k).obj.representation)
    (ωᵢ : ∀ i, Subgroup.center (𝒢 (B.size i)).Extension →* ℂˣ)
    (hInner : ∀ i, IsGenuineMetaplecticTensorProduct (S i) n (𝒢 (B.size i)) hn (D (B.size i)) ε
      (fun j => K ((S i).size j)) H c (mᵢ i) hA (fun j => D ((S i).size j)) (hS i)
      (nestedRankRep B S K H c ε D α i) (ωᵢ i)
      ((kpNormalizedJacquet (𝒢 (B.size i)) (D (B.size i)) hn ε (S i)).obj (π i))) :
    KPRefinementCuspidalRange (𝒢 r) (D r) hn B S τ.obj := by
  let _ : TopologicalSpace (𝒢 r).Extension := (D r).topology
  obtain ⟨X, f, hX, hf⟩ := exists_refinedCoveredInduction_tensor_embedding B S K hn H c ε D m mᵢ m₀
    hB hS hC π τ α hm hmᵢ hm₀ ω hπ hτ ωᵢ hInner
  exact ⟨X.obj, isKPLeviQuasicuspidal_of_isGenuineMetaplecticTensorProduct (𝒢 r) (D r) hn ε
    (B.flatten S) hC (fun k => K ((B.flatten S).size k)) H c m₀ hA
    (fun k => D ((B.flatten S).size k)) α hα ω X hX, f, hf⟩

end Family

end KazhdanPatterson

end Langlands
