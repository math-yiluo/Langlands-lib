import Langlands.Representation.RealReductive.ComponentCartanBound

/-! # The parameter vector along a signed Cayley chain -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Algebra.HarishChandra MeasureTheory
open scoped Classical Langlands.RealReductive TensorProduct ContDiff Manifold
namespace Langlands.RealReductive
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
set_option maxHeartbeats 2500000

namespace RealReductiveGroup

/-- Some compact Cartan subalgebra contains a specified element of the ambient algebra. -/
def HasCompactCartanThrough (R : RealReductiveGroup A G) (x : A) : Prop :=
  ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan t ∧ ∃ X : t, ((X : R.lieAlgebra) : A) = x

theorem HasCompactCartanThrough.map {H : Type v} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {S : RealReductiveGroup A H} {x : A} (hx : R.HasCompactCartanThrough x)
    (e : R.lieAlgebra ≃ₗ⁅ℝ⁆ S.lieAlgebra) (he : ∀ X, (e X : A) = (X : A))
    (hd : R.dagger = S.dagger) : S.HasCompactCartanThrough x := by
  obtain ⟨t, ⟨ht,hk⟩, X, rfl⟩ := hx
  let : t.IsCartanSubalgebra := ht
  refine ⟨t.map e.toLieHom, ⟨LieSubalgebra.isCartanSubalgebra_map e t, ?_⟩,
    ⟨e X, X, X.property, rfl⟩, he X⟩
  rintro _ ⟨Y, hY, rfl⟩
  change e Y ∈ S.realKAlgebra
  rw [mem_realKAlgebra, ← hd, he]
  exact R.mem_realKAlgebra.mp (hk hY)

end RealReductiveGroup
namespace ParabolicPair

/-- Passing to the identity component does not change the zero Levi Lie algebra. -/
theorem componentPair_zeroLevi_lieAlgebra (P : ParabolicPair R) :
    P.componentPair.zeroLevi.lieAlgebra = P.zeroLevi.lieAlgebra := by
  ext X
  refine P.componentPair.zeroLevi.mem_lieAlgebra.trans (Iff.trans ?_ P.zeroLevi.mem_lieAlgebra.symm)
  constructor
  · intro h t
    obtain ⟨g, hg⟩ := h t
    exact ⟨P.componentZeroLeviInclusion g, hg⟩
  · intro h t
    have hX : X ∈ P.zeroLevi.lieAlgebra := P.zeroLevi.mem_lieAlgebra.2 h
    let m := P.zeroLevi.exp (t • ⟨X, hX⟩)
    have hm : (m : G) ∈ Subgroup.connectedComponentOfOne G :=
      (continuous_subtype_val.mapsTo_connectedComponent (1 : P.zeroLeviSubgroup))
        (P.zeroLevi.exp_mem_connectedComponentOfOne _)
    refine ⟨⟨⟨m, hm⟩, (P.componentPair_zeroLevi _).mpr m.property⟩, ?_⟩
    exact P.zeroLevi.coe_toUnits_exp (t • ⟨X, hX⟩)

theorem hasCompactCartanThrough_of_componentPair (P : ParabolicPair R) {x : A}
    (hx : P.componentPair.zeroLevi.HasCompactCartanThrough x) :
    P.zeroLevi.HasCompactCartanThrough x := by
  let e : P.componentPair.zeroLevi.lieAlgebra ≃ₗ⁅ℝ⁆ P.zeroLevi.lieAlgebra :=
    { LinearEquiv.ofEq _ _ (congrArg LieSubalgebra.toSubmodule P.componentPair_zeroLevi_lieAlgebra)
      with map_lie' := rfl }
  apply hx.map e (fun _ => rfl)
  rw [zeroLevi_dagger, zeroLevi_dagger]
  rfl

theorem hasCompactCartanThrough_of_zeroLeviParabolic (Q P : ParabolicPair R)
    (hle : Q.splitPart ≤ P.splitPart) {x : A}
    (hx : (Q.zeroLeviParabolic P hle).zeroLevi.HasCompactCartanThrough x) :
    P.zeroLevi.HasCompactCartanThrough x := by
  apply hx.map ((Q.zeroLeviParabolic P hle).zeroLevi.lieAlgEquivOfToUnitsEquiv
    (Q.zeroLeviParabolicCoefficientEquiv P hle) P.zeroLevi (fun _ => rfl)) (fun _ => rfl)
  rw [zeroLevi_dagger, zeroLevi_dagger, zeroLevi_dagger]

end ParabolicPair

namespace RealReductiveGroup.RealCartanRootTriple
open private zero_normal_of_pairing from Langlands.Representation.RealReductive.CayleyWallCoefficientTranslation
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)} {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
  (hw : R.IsCompactRegularWall S (C.inverseCayleyRoot hh.1) lam)
local notation "t" => C.inverseCayleyCartan (And.left hh)
local notation "s" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "B" => Q.zeroLevi.identityComponentCartanSubalgebra s
variable [ConnectedSpace G]
include hα ht hw

/-- The wall equation puts the entire dual vector in the tangent Cartan. -/
theorem wallLeviForm_vector :
    ((Q.zeroLevi.corootVector s (C.wallLeviForm hh Q hQ lam) : Q.zeroLevi.lieAlgebra) : A) =
      ((R.corootVector t lam : R.lieAlgebra) : A) := by
  obtain ⟨hΔ, _, _, _, hz, hi, _⟩ := hw
  have hn := zero_normal_of_pairing C hh ht (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hi) hz
  rw [C.corootVector_wallLeviForm hh hα ht Q hQ hn, C.wallLeviTangent_val]

/-- Restricting further to the connected Levi leaves the matrix unchanged. -/
theorem wallLeviConnectedParameter_vector :
    ((Q.zeroLevi.identityComponent.corootVector B (C.wallLeviConnectedParameter hh Q hQ lam) :
      Q.zeroLevi.identityComponent.lieAlgebra) : A) = ((R.corootVector t lam : R.lieAlgebra) : A) := by
  rw [wallLeviConnectedParameter, Q.zeroLevi.corootVector_identityComponentCartanFormEquiv s
    (Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ).1]
  exact C.wallLeviForm_vector hh hα ht Q hQ hw
end RealReductiveGroup.RealCartanRootTriple

namespace ParabolicPair.HasSignedCayleyChain
variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual} {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {n : ℕ}

/-- The original inducing Levi has a compact Cartan containing the final parameter vector. -/
theorem hasCompactCartanThrough (hc : P.HasSignedCayleyChain σ ν t lam n) :
    P.zeroLevi.HasCompactCartanThrough ((R.corootVector t lam : R.lieAlgebra) : A) := by
  induction hc with
  | single hR C hh hα ht Q hQ σ S lam hw hs =>
    exact ⟨_, Q.zeroLeviCartan_isCompactCartan RealReductive.zeroLeviLieAlgebra hh hQ,
      _, C.wallLeviForm_vector hh hα ht Q hQ hw⟩
  | step hR C hh hα ht Q hQ P hle σ ν τ hu hν hclosed hz S lam hw hm hs ih =>
    rw [C.wallLeviConnectedParameter_vector hh hα ht Q hQ hw] at ih
    exact Q.hasCompactCartanThrough_of_zeroLeviParabolic P hle
      ((Q.zeroLeviParabolic P hle).hasCompactCartanThrough_of_componentPair ih)
end ParabolicPair.HasSignedCayleyChain

namespace RealReductiveGroup.RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
  (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  [ConnectedSpace G] {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
  {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ}
local notation "T" => C.inverseCayleyCartan (And.left hh)
local notation "β" => C.inverseCayleyRoot (And.left hh)
local notation "Δ" => ((insert β S : Finset _) : Set (T →ₗ[ℝ] ℂ))
local notation "U" => C.wallLeviExtension hh ht Q hQ

/-- Compact elements of the Levi fixing the dual vector belong to the signed extension. -/
theorem mem_wallLeviExtension_of_commute (hα : R.IsRealCartanRoot h α)
    (hw : R.IsCompactRegularWall S β lam) (m : Q.zeroLeviSubgroup)
    (hm : (m : G) ∈ R.maximalCompact)
    (hc : Commute (R.toUnits m : A) ((R.corootVector T lam : R.lieAlgebra) : A)) : m ∈ U := by
  obtain ⟨ha,hs,hb,hd,hz,hi,hr⟩ := hw
  have hreg : ∀ γ, R.IsCompactRoot T γ → γ (R.corootVector T lam) ≠ 0 := by
    intro γ hγ he
    apply hr γ hγ
    rw [R.rootPairing_eq_im_apply_corootVector T ht.1, he, Complex.zero_im]
  obtain ⟨Y,hY⟩ := R.exists_cartan_exp_eq_of_compactRegular ht ha hreg hm
    ((R.adjoint_eq_self_iff_commute _ _).mpr hc)
  obtain ⟨_,_,_,_,_,hlim⟩ := exists_adjacent_limits_simpleWallShift.{u,v,0}
    ht ha hs hd hz hi (fun hβ => hr β hβ hz)
  have ha' : R.IsPositiveSystem T ((insert (-β) S : Finset _) : Set _) := by
    have he : Δ \ {β} = (S : Set (T →ₗ[ℝ] ℂ)) := by
      ext γ
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_insert]
      exact ⟨fun h => h.1.resolve_left h.2,fun h => ⟨.inr h,fun he => hb (he ▸ h)⟩⟩
    rw [Finset.coe_insert,← he]
    exact hlim.2.2.1
  apply C.mem_wallLeviExtension_of_fixes hh hα ht Q hQ ha (C.corootGenerator_inverseCayleyRoot hh ht) ha' m
  intro X
  rw [Q.zeroLevi.adjoint_eq_self_iff_commute, Q.zeroLevi_toUnits_apply, ← hY,
    R.coe_toUnits_exp, ← C.wallLeviTangent_val hh hα ht Q hQ X]
  exact (R.commute_of_mem_thetaStableCartan ht.isThetaStableCartan Y.property
    (C.wallLeviTangent hh hα ht Q hQ X).property).exp_left

variable (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (τ : HilbertRepresentation.{v,w} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup)
local notation "B" => Q.zeroLeviParabolic P hle
local notation "σ₀" => Q.zeroLeviParabolicCoefficient P hle σ
local notation "ν₀" => Q.zeroLeviParabolicInnerParameter P hle ν
local notation "L" => C.wallLeviConnectedParameter hh Q hQ
local notation "t₀" => Q.zeroLevi.identityComponentCartanSubalgebra
  (Q.zeroLeviCartan RealReductive.zeroLeviLieAlgebra h)

/-- An inner chain at the restricted parameter supplies the entire Cartan bound. -/
theorem hasComponentCartanBound_of_innerChain (hα : R.IsRealCartanRoot h α)
    (hw : R.IsCompactRegularWall S β lam) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀ (L lam) n) :
    (B).HasComponentCartanBound U := by
  have hv := (B).hasCompactCartanThrough_of_componentPair hs.hasCompactCartanThrough
  rw [C.wallLeviConnectedParameter_vector hh hα ht Q hQ hw] at hv
  obtain ⟨t,ht',X,hX⟩ := hv
  refine ⟨t,ht',fun g => C.mem_wallLeviExtension_of_commute hh ht Q hQ hα hw _ ?_ ?_⟩
  · have hk := (B).zeroLevi.cartanSubgroup_mem_maximalCompact_of_isCompactCartan ht' g
    rw [ParabolicPair.zeroLevi_maximalCompact] at hk
    change ((g : (B).zeroLeviSubgroup) : Q.zeroLeviSubgroup) ∈ Q.zeroLevi.maximalCompact at hk
    rw [Q.zeroLevi_maximalCompact] at hk
    exact hk
  · rw [← hX]
    exact ((B).zeroLevi.adjoint_eq_self_iff_commute _ _).mp (g.property X X.property)

include ht in
/-- For a discrete series, only the parity eigenvector remains to be checked
once the inner chain has been constructed. -/
theorem hasSignedCayleyChain_of_innerChain (hR : R.IsConnectedRealPoints)
    (hα : R.IsRealCartanRoot h α) (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ)
    (hν : ∀ X, (ν X).re = 0)
    (hclosed : ∀ γ ∈ P.positiveRoots, 0 ≤ γ (Submodule.inclusion hle Q.regularElement))
    (hz : ∀ X, ν (Submodule.inclusion hle X) = 0)
    (hw : R.IsCompactRegularWall S β lam)
    {c : P.zeroLeviSubgroup} (hc : (c : G) = C.corootSign)
    (he : ∃ z : σ.Space, z ≠ 0 ∧ σ.action c z = C.corootParitySign • z)
    (hτ : (B).IsComponentConstituent σ₀ τ) {n : ℕ}
    (hs : (B).componentPair.HasSignedCayleyChain τ ν₀ t₀ (L lam) n) :
    P.HasSignedCayleyChain σ ν T lam (n + 1) := by
  refine C.hasSignedCayleyChain_of_innerWallTest hh ht Q hQ P hle σ ν τ hR hα hd hν hclosed hz hw
    ⟨?_, ?_⟩ hτ hs
  · have hI := Q.zeroLevi_isInnerType (Q.leviGroup_isInnerType adjointTorusCentralizerStatement
      R.isInnerType_of_connectedSpace)
    exact ((B).hasComponentStabilizerBound_iff σ₀ U hI
      (Q.zeroLeviParabolicCoefficient_discreteSeries P hle σ hd)).mpr
        (C.hasComponentCartanBound_of_innerChain hh ht Q hQ P hle ν τ hα hw hs)
  · have eq : Q.zeroLeviParabolicCoefficientEquiv P hle
        ((B).compactLeviToZeroLevi (C.innerWallSign hh ht Q hQ B)) = c := Subtype.ext hc.symm
    rw [eq]
    exact he
end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
