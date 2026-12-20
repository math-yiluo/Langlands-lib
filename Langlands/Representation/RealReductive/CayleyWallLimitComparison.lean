import Langlands.Representation.RealReductive.CayleyWallCompactRoots
import Langlands.Representation.RealReductive.LimitModuleUniqueness
import Langlands.Representation.RealReductive.FullLeviRefinement

/-! # The adjacent limit sum for a prescribed wall coefficient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i j k l
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
set_option maxHeartbeats 1800000

namespace HilbertRepresentation
/-- Finite-index induction from an extension to `U` of a representation of
`H`, with `c` acting by the specified scalar. -/
def IsScalarExtensionInduction {H U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
    (hU : H ≤ U) (c : U) (a : ℂ) (σ : HilbertRepresentation.{v,i} H)
    (δ : HilbertRepresentation.{v,w} G) : Prop :=
  ∃ π : U →* (σ.Space →L[ℂ] σ.Space), (∀ x : H, π (Subgroup.inclusion hU x) = σ.action x) ∧
    (∀ v, π c v = a • v) ∧ ∃ e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ U => σ.Space),
      ∀ g x, e (δ.action g x) = finiteIndexInducedAction U π g (e x)

omit [IsTopologicalGroup G] in
/-- If two cosets suffice, equivalence on `H` and a common scalar on the
extra generator induce an isometric equivalence on `G`. -/
theorem IsScalarExtensionInduction.congr {H U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
    {hU : H ≤ U} {c : U} {a : ℂ} {σ : HilbertRepresentation.{v,i} H} {τ : HilbertRepresentation.{v,j} H}
    {δ : HilbertRepresentation.{v,w} G} {δ' : HilbertRepresentation.{v,k} G}
    (h : IsScalarExtensionInduction hU c a σ δ) (h' : IsScalarExtensionInduction hU c a τ δ')
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * c.val)
    (f : σ.Space ≃ₗᵢ[ℂ] τ.Space) (hf : ∀ x y, f (σ.action x y) = τ.action x (f y)) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] δ'.Space, ∀ g x, e (δ.action g x) = δ'.action g (e x) := by
  obtain ⟨π,hπ,hc,e,he⟩ := h
  obtain ⟨π',hπ',hc',e',he'⟩ := h'
  have hf' (g : U) (y : σ.Space) : f (π g y) = π' g (f y) := by
    obtain ⟨x,hx | hx⟩ := hg g
    · rw [show g = Subgroup.inclusion hU x from Subtype.ext hx, hπ, hπ', hf]
    · rw [show g = Subgroup.inclusion hU x * c from Subtype.ext hx, map_mul, map_mul, hπ, hπ',
        mul_apply_eq_comp, mul_apply_eq_comp,
        hc, hc', hf, map_smul f]
  let F := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : G ⧸ U => f)
  refine ⟨(e.trans F).trans e'.symm, fun g x => ?_⟩
  apply e'.injective
  change e' (e'.symm (F (e (δ.action g x)))) = e' (δ'.action g (e'.symm (F (e x))))
  rw [e'.apply_symm_apply, he, he', e'.apply_symm_apply]
  exact PiLp.ext fun q => hf' (finiteIndexInductionCocycle U q g) _

omit [IsTopologicalGroup G] in
theorem IsOrthogonalSumOf.of_ambientIsometry {δ : HilbertRepresentation.{v,w} G}
    {δ' : HilbertRepresentation.{v,j} G} {ι : Type l} [Fintype ι] {τ : ι → HilbertRepresentation.{v,i} G}
    (h : δ.IsOrthogonalSumOf τ) (e : δ.Space ≃ₗᵢ[ℂ] δ'.Space)
    (he : ∀ g x, e (δ.action g x) = δ'.action g (e x)) : δ'.IsOrthogonalSumOf τ := by
  obtain ⟨f,hf,ho,hs⟩ := h
  refine ⟨fun i => e.toLinearIsometry.comp (f i), fun i => ⟨(hf i).1, ?_⟩, ?_, ?_⟩
  · exact fun g x => (congrArg e ((hf i).2 g x)).trans (he g (f i x))
  · exact fun i j hij x y => (e.inner_map_map _ _).trans (ho i j hij x y)
  · intro y
    obtain ⟨x,hx⟩ := hs (e.symm y)
    refine ⟨x,?_⟩
    change ∑ i, f i (x i) = e.symm y at hx
    change ∑ i, e (f i (x i)) = y
    rw [← map_sum,hx,e.apply_symm_apply]
end HilbertRepresentation

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {R : RealReductiveGroup A G}
namespace RealReductiveGroup

theorem IsLimitOfDiscreteSeries.exists_isometricEquiv [ConnectedSpace G]
    {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {lam : t →ₗ[ℝ] ℂ}
    {σ τ : HilbertRepresentation.{v,w} G}
    (hσ : R.IsLimitOfDiscreteSeries t lam Δ σ) (hτ : R.IsLimitOfDiscreteSeries t lam Δ τ)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hu' : τ.IsUnitary) :
    ∃ e : σ.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x, e (σ.action g x) = τ.action g (e x) := by
  obtain ⟨e,he⟩ := R.hasUniqueLimitModule t lam Δ σ τ hσ hτ
  exact exists_linearIsometryEquiv_of_harishChandraEquiv R hu hu'
    (R.isAdmissible_of_isIrreducible_isUnitary σ hi hu) hi e he.1 he.2

namespace RealCartanRootTriple
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "U" => C.wallLeviExtension hh ht Q hQ
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ
local notation "a₀" => wallResidualSign S β lam
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))

/-- The connected parameter, chamber and wall sign determine the whole
induced coefficient up to isometric equivalence. -/
theorem wallLeviLimit_equiv {δ τ : HilbertRepresentation.{v,w} M}
    (hδ : C.IsWallLeviLimit hh ht Q hQ S lam δ) (hτ : C.IsWallLeviLimit hh ht Q hQ S lam τ) :
    ∃ e : δ.Space ≃ₗᵢ[ℂ] τ.Space, ∀ g x, e (δ.action g x) = τ.action g (e x) := by
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨σ,hi,hu,hσ,h⟩ := hδ
  obtain ⟨σ',_,hu',hσ',h'⟩ := hτ
  obtain ⟨f,hf⟩ := hσ.exists_isometricEquiv hσ' hi hu hu'
  have hm : HilbertRepresentation.IsScalarExtensionInduction hU c a₀ σ δ := h
  exact hm.congr (τ := σ') h' (HilbertRepresentation.exists_factor_of_mem_sup_involution H
    (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ)) f hf

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {τ : HilbertRepresentation.{v,max u v w} Q.zeroLeviSubgroup}

/-- The adjacent limit sum holds for every wall coefficient with the
specified connected limit data and scalar. -/
theorem adjacentSum_of_wallLeviLimit (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hβ : β ∉ S) (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hτ : C.IsWallLeviLimit hh ht Q hQ S lam τ) :
    τ.IsUnitary ∧ ∃ δ₁ δ₂ : HilbertRepresentation.{v,max u v w} G,
      IsAdjacentLimitSum (Q.normalizedInduction τ 0) δ₁ δ₂ ∧
      R.IsLimitOfDiscreteSeries T lam Δ δ₁ ∧ R.IsLimitOfDiscreteSeries T lam (reversePositiveRoot Δ β) δ₂ ∧
      (R.IsFineLimit δ₁ ∧ δ₁.IsUnitary) ∧ (R.IsFineLimit δ₂ ∧ δ₂.IsUnitary) := by
  obtain ⟨δ,hδ,hu,_,δ₁,δ₂,hsum,h₁,h₂,hf,hf'⟩ := C.exists_adjacentSum_of_regularOnCompactRoots.{u,v,w}
    hh hα ht Q hQ hR hΔ hs hβ hd hz hi hr
  obtain ⟨e,he⟩ := C.wallLeviLimit_equiv hh ht Q hQ hδ hτ
  refine ⟨hu.of_linearIsometryEquiv e he,δ₁,δ₂,?_,h₁,h₂,hf,hf'⟩
  exact HilbertRepresentation.IsOrthogonalSumOf.of_ambientIsometry hsum
    (Q.normalizedInductionCoeffEquiv 0 e he) (Q.normalizedInductionCoeffEquiv_intertwines 0 e he)

theorem hasCayleyDecomposition_of_wallLeviLimit (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints) (hΔ : R.IsPositiveSystem T Δ) (hs : IsSimpleRoot Δ β)
    (hβ : β ∉ S) (hd : R.IsDominant T Δ lam) (hz : R.rootPairing T lam β = 0)
    (hi : R.IsAnalyticallyIntegral T (lam - rho Δ)) (hr : R.IsRegularOnCompactRoots lam)
    (hτ : C.IsWallLeviLimit hh ht Q hQ S lam τ) : Q.HasCayleyDecomposition τ 0 := by
  obtain ⟨hu,δ₁,δ₂,hsum,_,_,h₁,h₂⟩ := C.adjacentSum_of_wallLeviLimit hh ht Q hQ hα hR
    hΔ hs hβ hd hz hi hr hτ
  have hunit := Q.isUnitary_normalizedInduction τ 0 R.isInnerType_of_connectedSpace hu (fun _ => rfl)
  refine Q.hasCayleyDecomposition_of_fineLimits τ 0 hR ⟨_,ht⟩ hunit
    (fun a : Bool => if a then δ₁ else δ₂) hsum ?_
  rintro (_|_)
  · exact h₂
  · exact h₁

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
