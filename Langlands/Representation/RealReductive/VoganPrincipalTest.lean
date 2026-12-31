import Langlands.Representation.RealReductive.VoganCompactEvaluation
import Langlands.Representation.RealReductive.HarishChandraHilbertIrreducibility
import Langlands.Representation.RealReductive.HilbertOrthogonalQuotient
import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof

/-! # A highest-weight criterion for irreducibility of a compact picture -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
open scoped _root_.InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Two compact Cartan directions for comparing candidate highest weights
with the weight `δ` of evaluation. The regular direction `Y` resolves ties
in the ordering given by `Z`. -/
structure PrincipalSeriesHighestTest (H : LieSubalgebra ℂ R.kAlgebra) where
  split : IsSplitCartan H
  δ : Module.Dual ℂ H
  Y : H
  Z : H
  regular : IsRealRegular H Y
  refines : ∀ χ : H → ℂ, LieModule.weightSpace R.kAlgebra χ ≠ ⊥ → (χ Y).re < 0 → (χ Z).re ≤ 0

namespace PrincipalSeriesHighestTest
variable {H : LieSubalgebra ℂ R.kAlgebra} (D : PrincipalSeriesHighestTest H)
  {π : HilbertRepresentation.{v,w} G}

/-- The weak comparison at `Z` must force the opposite comparison at `Y`. -/
def Accepts (μ : Module.Dual ℂ H) : Prop :=
  (D.δ D.Z).re ≤ (μ D.Z).re → (μ D.Y).re ≤ (D.δ D.Y).re

/-- A highest vector with a weight satisfying the two comparisons. -/
def HasVector (τ : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ μ x, IsHighest ((hilbertPairModule R τ).lieAction.comp R.kAlgebra.incl) D.Y μ x ∧ D.Accepts μ

private theorem exists_mem
    (h : ∀ (τ : HilbertRepresentation.{v,w} G) (T : τ.Space →ₗᵢ[ℂ] π.Space),
      (∀ g x, T (τ.action g x) = π.action g (T x)) → Nontrivial τ.Space → D.HasVector τ)
    (S : Submodule ℂ π.Space) [CompleteSpace S]
    (hs : ∀ g x, x ∈ S → π.action g x ∈ S) (hne : S ≠ ⊥) :
    ∃ (μ : Module.Dual ℂ H) (x : harishChandraSpace R π.toFrechet),
      IsHighest ((hilbertPairModule R π).lieAction.comp R.kAlgebra.incl) D.Y μ x ∧
      D.Accepts μ ∧ x.val ∈ S := by
  let τ := π.invariantSubspace S hs
  obtain ⟨μ,x,hx,hμ⟩ := h τ S.subtypeₗᵢ (fun _ _ => rfl) (Submodule.nontrivial_iff_ne_bot.mpr hne)
  have ht (g : G) (y : τ.toFrechet.Space) :
      S.subtypeL (τ.toFrechet.action g y) = π.toFrechet.action g (S.subtypeL y) := rfl
  let j := harishChandraMapOfIntertwiner R (π := τ.toFrechet) (σ := π.toFrechet) S.subtypeL ht
  have hj := harishChandraMapOfIntertwiner_lie R (π := τ.toFrechet) (σ := π.toFrechet) S.subtypeL ht
  refine ⟨μ,j x,⟨?_,?_,?_⟩,hμ,(x.val : S).property⟩
  · intro he
    exact hx.1 (Subtype.ext (Subtype.ext
      (congrArg (fun z : harishChandraSpace R π.toFrechet => z.val) he)))
  · intro t
    exact (hj _ x).symm.trans ((congrArg j (hx.2.1 t)).trans (map_smul j _ _))
  · intro a ha
    exact (hj _ x).symm.trans ((congrArg j (hx.2.2 a ha)).trans (map_zero j))

open private orthogonal_invariant from Langlands.Representation.Archimedean.FiniteIndexUnitaryRestrictionProof

theorem isIrreducible [ConnectedSpace G] (hu : π.IsUnitary) (hn : Nontrivial π.Space)
    {P : ParabolicPair R} {hp : P.IsMinimal} {χ : P.zeroLeviSubgroup →* ℂˣ}
    (e : P.CharacterEvaluation hp χ (hilbertPairModule R π))
    (hf : ∀ (t : H) (x : (hilbertPairModule R π).Space),
      e.ev ((hilbertPairModule R π).lieAction (t.val.val) x) = D.δ t * e.ev x)
    (h : ∀ (τ : HilbertRepresentation.{v,w} G) (T : τ.Space →ₗᵢ[ℂ] π.Space),
      (∀ g x, T (τ.action g x) = π.action g (T x)) → Nontrivial τ.Space → D.HasVector τ) :
    π.IsIrreducible := by
  refine ⟨hn, fun S hc hs => ?_⟩
  let : CompleteSpace S := hc.completeSpace_coe
  by_cases hS : S = ⊥
  · exact .inl hS
  right
  by_contra hne
  have hperp : ∀ g x, x ∈ Sᗮ → π.action g x ∈ Sᗮ :=
    fun g => orthogonal_invariant ⊤ π.action hu S (fun k _ => hs k) g trivial
  obtain ⟨μ,x,hx,hμ,hxS⟩ := D.exists_mem h S hs hS
  obtain ⟨ν,y,hy,hν,hyS⟩ := D.exists_mem h Sᗮ hperp
    (fun hzero => hne (Submodule.orthogonal_eq_bot_iff.mp hzero))
  obtain ⟨hx0,he⟩ := hx.proportional hy D.split D.regular D.refines hμ hν hf e.separates_cyclic
  have hxy : e.ev x • y.val = e.ev y • x.val := congrArg Subtype.val he
  have hm : e.ev x • y.val ∈ S ⊓ Sᗮ :=
    ⟨hxy.symm ▸ S.smul_mem _ hxS, Sᗮ.smul_mem _ hyS⟩
  rw [S.inf_orthogonal_eq_bot] at hm
  have hz : e.ev x • (y.val : π.Space) = 0 := hm
  exact hy.1 (Subtype.ext ((smul_eq_zero.mp hz).resolve_left hx0))

end PrincipalSeriesHighestTest
end Langlands.RealReductive.VoganLieResolution
