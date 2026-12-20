import Langlands.Representation.RealReductive.CayleyWallBlocks

/-! # Induction of families of connected limits with a common wall sign -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal wallLeviExtension_normal
universe u v w i j k l
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "D" => Q.zeroLevi.identityComponent
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "hU" => C.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "c" => C.wallLeviExtensionSign hh ht Q hQ
set_option maxHeartbeats 1800000

/-- A unitary connected limit with the chamber, parameter and scalar for
one side of an inverse Cayley wall, regular on compact roots. -/
def IsConnectedWallTerm (S : Finset (T →ₗ[ℝ] ℂ)) (lam : T →ₗ[ℝ] ℂ) (b : ℂ)
    (τ : HilbertRepresentation.{v,i} H) : Prop :=
  let Δ := ((insert β S : Finset _) : Set _)
  R.IsPositiveSystem T Δ ∧ IsSimpleRoot Δ β ∧ β ∉ S ∧ R.IsDominant T Δ lam ∧
    R.rootPairing T lam β = 0 ∧ R.IsAnalyticallyIntegral T (lam - rho Δ) ∧
    R.IsRegularOnCompactRoots lam ∧ wallResidualSign S β lam = b ∧ τ.IsUnitary ∧
    (D).IsLimitOfDiscreteSeries t₁ (L lam) (C.wallLeviConnectedPositiveRoots hh Q hQ S) τ

variable [ConnectedSpace G] [qF : Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
  {ι : Type j} [Fintype ι] {b : ℂ}
  {δ : HilbertRepresentation.{v,k} Q.zeroLeviSubgroup}
  {σ : HilbertRepresentation.{v,w} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup)}
  {τ : ι → HilbertRepresentation.{v,i} (Subgroup.connectedComponentOfOne Q.zeroLeviSubgroup)}
  (S : ι → Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ))
  (lam : ι → C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)
local notation "Δ" => fun a => ((insert β (S a) : Finset _) : Set (T →ₗ[ℝ] ℂ))

/-- Split the full Levi model using only a splitting on the connected
group and the scalar extension model of the whole representation. -/
theorem exists_wallBlocks_of_connectedWallTerms (hα : R.IsRealCartanRoot h α)
    (hm : HilbertRepresentation.IsScalarExtensionInduction hU c b σ δ)
    (hs : σ.IsOrthogonalSumOf τ)
    (hw : ∀ a, C.IsConnectedWallTerm hh Q hQ (S a) (lam a) b (τ a)) :
    ∃ ρ : ι → HilbertRepresentation.{v,i} M, Q.IsWallBlockSum δ ρ ∧
      ∀ a, C.IsWallLeviLimit hh ht Q hQ (S a) (lam a) (ρ a) := by
  have hblocks := hs.blocks
  obtain ⟨f,hf,_,_⟩ := hs
  have piece (a : ι) : ∃ r : HilbertRepresentation.{v,i} M,
      HilbertRepresentation.IsScalarExtensionInduction hU c b (τ a) r ∧
      C.IsWallLeviLimit hh ht Q hQ (S a) (lam a) r := by
    obtain ⟨hΔ,_,_,hd,_,hi,_,ha,hu,hl⟩ := hw a
    have hb : b ^ 2 = 1 := ha ▸ (show wallResidualSign (S a) β (lam a) ^ 2 = 1 from
      wallResidualSign_sq R.isInnerType_of_connectedSpace ht hΔ ⟨(Δ) a,hΔ,hd,hi⟩)
    have hc : ∀ h' : C.wallLeviSign hh ht Q hQ ∈ H,
        ∀ x, (τ a).action ⟨C.wallLeviSign hh ht Q hQ,h'⟩ x = b • x :=
      hm.scalar_on_subrepresentation (f a) (hf a).2
    have hr := C.wallLeviRepresentation_model hh ht Q hQ (τ a) hb hc
    refine ⟨C.wallLeviRepresentation hh ht Q hQ (τ a) hb hc,hr,τ a,(hf a).1,hu,hl,?_⟩
    rw [ha]
    exact hr
  choose ρ hr hlim using piece
  refine ⟨ρ,⟨hm.orthogonalBlocks (HilbertRepresentation.exists_factor_of_mem_sup_involution H
    (C.wallLeviSign_mem_center hh ht Q hQ) (C.wallLeviSign_sq hh ht Q hQ)) hblocks hr,?_⟩,hlim⟩
  intro a
  obtain ⟨hΔ,hβ,hn,hd,hz,hi,hreg,_⟩ := hw a
  exact ⟨h,α,C,hh,hα,ht,hQ,qF,S a,lam a,hΔ,hβ,hn,hd,hz,hi,hreg,hlim a⟩

/-- Double a family of connected limits, keeping both chamber labels and
the common parameter of each adjacent pair. -/
theorem exists_adjacentSum_of_connectedWallTerms (hα : R.IsRealCartanRoot h α)
    (hR : R.IsConnectedRealPoints)
    (hm : HilbertRepresentation.IsScalarExtensionInduction hU c b σ δ)
    (hs : σ.IsOrthogonalSumOf τ)
    (hw : ∀ a, C.IsConnectedWallTerm hh Q hQ (S a) (lam a) b (τ a)) :
    ∃ ρ : (Σ _ : ι, Bool) → HilbertRepresentation.{v,l} G,
      (Q.normalizedInduction δ 0).IsOrthogonalSumOf ρ ∧
      ∀ p, R.IsLimitOfDiscreteSeries T (lam p.1)
        (if p.2 then (Δ) p.1 else reversePositiveRoot ((Δ) p.1) β) (ρ p) ∧
        R.IsFineLimit (ρ p) ∧ (ρ p).IsUnitary := by
  obtain ⟨r,⟨⟨f,hf,ho,hsum⟩,_⟩,hl⟩ := C.exists_wallBlocks_of_connectedWallTerms hh ht Q hQ S lam hα hm hs hw
  have hp (a : ι) : ∃ ρ : Bool → HilbertRepresentation.{v,l} G,
      (Q.normalizedInduction (r a) 0).IsOrthogonalSumOf ρ ∧
      ∀ z : Bool, R.IsLimitOfDiscreteSeries T (lam a)
        (if z then (Δ) a else reversePositiveRoot ((Δ) a) β) (ρ z) ∧
        R.IsFineLimit (ρ z) ∧ (ρ z).IsUnitary := by
    obtain ⟨hΔ,hβ,hn,hd,hz,hi,hr,_⟩ := hw a
    exact (C.exists_adjacentLimits_of_wallLeviLimit.{u,v,l,i} hh ht Q hQ hα hR hΔ hβ hn hd hz hi hr (hl a)).2
  choose ρ hρ hlimit using hp
  have h' : (Q.normalizedInduction δ 0).IsOrthogonalBlockSum
      (fun a => Q.normalizedInduction (r a) 0) :=
    Q.normalizedInduction_orthogonalSum (σ := δ) 0 r f hf ho hsum
  exact ⟨_,h'.refine_of_equiv (κ := fun _ => Bool) (π := Q.normalizedInduction δ 0) (ρ := ρ)
    (LinearIsometryEquiv.refl ℂ _) (fun _ _ => rfl) hρ,fun p => hlimit p.1 p.2⟩

end Langlands.RealReductive.RealReductiveGroup.RealCartanRootTriple
