import Langlands.Representation.RealReductive.ScalarExtensionSum
import Langlands.Representation.RealReductive.CayleyCompactRegularWall

/-! # Induction in stages with several wall coefficients -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.RealReductive.ParabolicPair
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)
set_option maxHeartbeats 1400000

/-- The blocks of an orthogonal splitting of the coefficient are signed
limit models for compact-regular inverse Cayley walls. -/
def IsWallBlockSum (δ : HilbertRepresentation.{v,k} P.zeroLeviSubgroup)
    {ι : Type j} [Fintype ι] (τ : ι → HilbertRepresentation.{v,i} P.zeroLeviSubgroup) : Prop :=
  δ.IsOrthogonalBlockSum τ ∧ ∀ a, P.HasCompactRegularWallLimit (τ a)

variable [ConnectedSpace G] {ι : Type j} [Fintype ι] [Nonempty ι]

/-- The orthogonal sum of the adjacent pairs, transported along a given
unitary equivalence to induction at zero. -/
theorem IsWallBlockSum.exists_fine_limits
    {δ : HilbertRepresentation.{v,k} P.zeroLeviSubgroup}
    {τ : ι → HilbertRepresentation.{v,i} P.zeroLeviSubgroup}
    (hw : P.IsWallBlockSum δ τ) (hR : R.IsConnectedRealPoints)
    {π : HilbertRepresentation.{v,w} G}
    (e : π.Space ≃ₗᵢ[ℂ] (P.normalizedInduction δ 0).Space)
    (he : ∀ g x, e (π.action g x) = (P.normalizedInduction δ 0).action g (e x)) :
    R.HasCompactCartan ∧ ∃ ρ : Fin (2 * Fintype.card ι) → HilbertRepresentation.{v,l} G,
      π.IsOrthogonalSumOf ρ ∧ ∀ a, R.IsFineLimit (ρ a) ∧ (ρ a).IsUnitary := by
  classical
  obtain ⟨⟨f,hf,ho,hs⟩,hτ⟩ := hw
  have h : (P.normalizedInduction δ 0).IsOrthogonalBlockSum
      (fun a => P.normalizedInduction (τ a) 0) :=
    P.normalizedInduction_orthogonalSum (σ := δ) 0 τ f hf ho hs
  have ha (a : ι) := HasCompactRegularWallLimit.exists_fine_limits.{u,v,l,i} P (τ a) (hτ a) hR
  choose ρ hρ hfin using fun a => (ha a).2.2
  have hsum := h.refine_of_equiv (κ := fun _ => Bool) (π := π) (ρ := ρ) e he hρ
  have hc : Fintype.card (Σ _ : ι, Bool) = 2 * Fintype.card ι := by
    simp [Fintype.card_sigma, Nat.mul_comm]
  let r := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨(ha (Classical.arbitrary ι)).1,_,hsum.reindex r,fun a => hfin (r a).1 (r a).2⟩

variable (S : ParabolicPair R) (hle : P.splitPart ≤ S.splitPart)
  (σ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup) (ν : S.ComplexDual)
local notation "T" => P.zeroLeviParabolic S hle
local notation "σ₀" => P.zeroLeviParabolicCoefficient S hle σ
local notation "ν₀" => P.zeroLeviParabolicInnerParameter S hle ν

/-- If the inner induction splits into wall blocks and the outer exponent
vanishes, the length doubles at the outer induction. -/
theorem hasFineInductionSum_of_wallBlocks (hR : R.IsConnectedRealPoints)
    (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    {τ : ι → HilbertRepresentation.{v,i} P.zeroLeviSubgroup}
    (hw : P.IsWallBlockSum ((T).normalizedInduction σ₀ ν₀) τ) :
    S.HasFineInductionSum σ ν (2 * Fintype.card ι) := by
  have h := P.exists_zeroLeviParabolicInductionEquivalence S hle σ ν hclosed
  rw [show P.zeroLeviParabolicOuterParameter S hle ν = 0 from LinearMap.ext hz] at h
  obtain ⟨e,he⟩ := h
  obtain ⟨ht,ρ,hs,hf⟩ := IsWallBlockSum.exists_fine_limits.{u,v,max v w,i,j,max v w,w} P hw hR
    (π := S.normalizedInduction σ ν) e he
  have hI := R.isInnerType_of_connectedSpace
  exact S.hasFineInductionSum_of_fineLimits σ ν hI ht
    (S.isUnitary_normalizedInduction σ ν hI hu hν) ρ hs hf

theorem hasCayleyDecomposition_of_wallBlocks (hR : R.IsConnectedRealPoints)
    (hu : σ.IsUnitary) (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ α ∈ S.positiveRoots, 0 ≤ α (Submodule.inclusion hle P.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    {τ : ι → HilbertRepresentation.{v,i} P.zeroLeviSubgroup}
    (hw : P.IsWallBlockSum ((T).normalizedInduction σ₀ ν₀) τ) : S.HasCayleyDecomposition σ ν :=
  (S.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    ⟨_,P.hasFineInductionSum_of_wallBlocks S hle σ ν hR hu hν hclosed hz hw⟩

end Langlands.RealReductive.ParabolicPair
