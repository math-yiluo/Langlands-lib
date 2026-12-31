import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenPullback
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealFullAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviPermutation

/-! # Residual reflection and the parameters of even orthogonal lift pullbacks -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.Weil.Archimedean Langlands.RealReductive Langlands.Archimedean
open Langlands.Shimura ClassicalForm ClassicalTits ArchimedeanGLFactor ClassicalForm.PinnedBlocks
open ClassicalTits.Even.ArchChart (residual)
open SplitBC (Family cutLabel)
open scoped _root_.Matrix Classical

universe w

namespace ClassicalForm

open Langlands.NormalizedIntertwining.Archimedean

variable {m : ℕ} {s : Bool} {K : Type} [RCLike K] [IsModuleTopology ℝ (evenMat m K)]
    (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)

local notation "R" => specialGroup _ (evenModel m s K hp) rfl
local notation "τ" => epsilonTwist m s K

/-- The middle reflection on the zero group of the residual special orthogonal group. -/
def epsilonZero : (R).zeroGroup ≃ₜ* (R).zeroGroup where
  toFun g := ⟨τ g, map_mem_zeroGroup R R (τ).toMonoidHom (continuous_epsilonTwist _ _ _) g.2⟩
  invFun g := ⟨τ g, map_mem_zeroGroup R R (τ).toMonoidHom (continuous_epsilonTwist _ _ _) g.2⟩
  left_inv g := Subtype.ext ((τ).symm_apply_apply g)
  right_inv g := Subtype.ext ((τ).apply_symm_apply g)
  map_mul' g h := Subtype.ext (map_mul τ g.val h.val)
  continuous_toFun := ((continuous_epsilonTwist _ _ _).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_epsilonTwist _ _ _).comp continuous_subtype_val).subtype_mk _

private theorem epsilon_compact {g : evenSO m s K} (h : g ∈ (R).maximalCompact) :
    τ g ∈ (R).maximalCompact := by
  let A := (evenModel m s K hp).full.maximalCompact
  rw [← (evenInclusion m s K hp).mem_compact] at h ⊢
  have he : (compactEpsilon m s K hp : evenO m s K) ∈ A := (compactEpsilon m s K hp).2
  rw [epsilon_pullback m s K hp g]
  exact A.mul_mem (A.mul_mem (A.inv_mem he) h) he

set_option backward.isDefEq.respectTransparency false in
theorem epsilon_tempered {π : HilbertRepresentation.{0,w} (evenSO m s K)}
    (hπ : IsIrreducibleUnitaryTempered R π) :
    IsIrreducibleUnitaryTempered R (π.comap (τ).toMonoidHom (continuous_epsilonTwist _ _ _)) := by
  let π' := π.comap (τ).toMonoidHom (continuous_epsilonTwist _ _ _)
  have hu : π'.IsUnitary := fun g => hπ.1 (τ g)
  refine ⟨hu, ⟨hπ.2.1.1, fun W hW hi => hπ.2.1.2 W hW fun g x hx => ?_⟩, ?_⟩
  · obtain ⟨k,rfl⟩ := (τ).surjective g
    exact hi k x hx
  intro _ _ μ hμ
  let e := epsilonZero (m := m) (s := s) hp
  have ht := hπ.2.2 (μ.map e) inferInstance
  have hfin (x : π.Space) (hx : x ∈ kFiniteVectors (linearRepresentation π'.action)
      (R).maximalCompact) : x ∈ kFiniteVectors (linearRepresentation π.action) (R).maximalCompact := by
    erw [mem_kFiniteVectors_iff] at hx ⊢
    have he : (Set.range fun k : (R).maximalCompact =>
        linearRepresentation π'.action (k : evenSO m s K) x) =
        Set.range fun k : (R).maximalCompact =>
          linearRepresentation π.action (k : evenSO m s K) x := by
      ext y
      constructor
      · rintro ⟨k,rfl⟩
        exact ⟨⟨τ k, epsilon_compact hp k.2⟩, rfl⟩
      · rintro ⟨k,rfl⟩
        refine ⟨⟨τ k, epsilon_compact hp k.2⟩, ?_⟩
        change π.action ((τ).symm (τ k)) x = π.action k x
        rw [MulEquiv.symm_apply_apply]
    erw [← he]
    exact hx
  refine ⟨fun g => hu g, fun p hp' v hv w hw => ?_⟩
  exact (ht.2 p hp' v (hfin v hv) w (hfin w hw)).comp_of_map e.continuous.aemeasurable

end ClassicalForm

variable {n : ℕ} {c d : EvenOrthogonal.Cuts n} {B : BlockMap c.widen d.widen}
  (z : ZMod 2) (r : n - c.last = n - d.last) (t : d.widen.ends → ℝ)

namespace RealLevi

open Langlands.Endoscopy.Real Langlands.Endoscopy.Real.TemperedParameter
open Langlands.Endoscopy.Parameter ClassicalAdjoint
open ArchimedeanClassical (component)

variable (η : Bool)
local notation "hp" => isPositive_ofStar_realMatrix _
local notation "H" => fun k => evenSO k (!η) ℝ
local notation "Z" => fun k => StandardParameter (evenStandard k η)
local notation "E" => evenLeviEquiv c (!η) hp (fun _ a => star_trivial a)
local notation "F" => evenLeviEquiv d (!η) hp (fun _ a => star_trivial a)
local notation "P" => specialFlag n (!η) ℝ hp (cutLabel Family.sp c.widen) (evenPerm_widen n (!η) c)
local notation "Q" => specialFlag n (!η) ℝ hp (cutLabel Family.sp d.widen) (evenPerm_widen n (!η) d)

private theorem residual_change (hR : ReflectionStatement.{w}) {k l : ℕ} (hr : k = l)
    {σ : HilbertRepresentation.{0,w} ((H) k)} {ψ : (Z) k}
    (hσ : IsIrreducibleUnitaryTempered (specialReal k (!η)) σ) (hψ : IsEvenParameter k η σ ψ) :
    let β := residual ℝ (!η) z hr
    let σ' := σ.comap β.toMonoidHom β.continuous
    IsIrreducibleUnitaryTempered (specialReal l (!η)) σ' ∧
      IsEvenParameter l η σ' (rankParameter Z hr (if z = 0 then ψ else reflectResidual ψ)) := by
  subst l
  by_cases hz : z = 0
  · simp only [Even.ArchChart.residual, ite_eq_left hz]
    exact ⟨hσ,hψ⟩
  simp only [Even.ArchChart.residual, ite_eq_right hz]
  exact ⟨epsilon_tempered hp hσ, epsilonTwist_parameter hR hψ⟩

theorem IsEvenLeviParameter.pinned (hR : ReflectionStatement.{w})
    {γ : (Q).pair.leviSubgroup →ₜ* (P).pair.leviSubgroup}
    (hg : PullsBack B E F (1 : ℝ ≃ₐ[ℝ] ℝ) (one_mul 1) (residual ℝ (!η) z r) γ)
    {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup} (hu : π.IsUnitary)
    {Φ : ClassicalAdjoint.Parameter (evenLevel c (!η)) (if !η then .split else .orthogonal) component}
    (hΦ : IsEvenLeviParameter η c π Φ) :
    ∃ Ψ, IsEvenLeviParameter η d (pullbackWithCharacter π γ (character B F
        (fun j => realSigned (d.widen.width j) (negative B j) (t j)) 1)) Ψ ∧ Ψ.Bounded ∧
      ∃ (φ : ∀ i, LRep .archimedean RealWeil (c.widen.width i))
        (φ' : ∀ j, LRep .archimedean RealWeil (d.widen.width j)) (ψ : (Z) (n - c.last)),
        IsSignedImage (forward B) (widths B) (negative B) t φ φ' ∧ Φ = realEvenAssembly c φ ψ ∧
        Ψ = realEvenAssembly d φ' (rankParameter Z r (if z = 0 then ψ else reflectResidual ψ)) := by
  obtain ⟨τ, σ, φ, ψ, hB, hφ, hσ, hψ, he⟩ := hΦ
  let β := residual ℝ (!η) z r
  let σ' := σ.comap β.toMonoidHom β.continuous
  obtain ⟨hσ', hψ'⟩ := residual_change z η hR r hσ hψ
  obtain ⟨τ', φ', hB', hφ', hm⟩ := hB.permuteReal (forward B) (widths B) β 1
    (σ' := σ') (LinearIsometryEquiv.refl ℂ σ.Space) (fun g x => (one_smul ℂ _).symm)
    F (negative B) t (φ := φ) hφ
  have H' := pinned_model B E F _ _ _ β 1 _ (real_unpins B t) hg hu hB'
  have hΨ : IsEvenLeviParameter η d (pullbackWithCharacter π γ (character B F
        (fun j => realSigned (d.widen.width j) (negative B j) (t j)) 1)) (realEvenAssembly d φ'
      (rankParameter Z r (if z = 0 then ψ else reflectResidual ψ))) :=
    ⟨τ', σ', φ', _, H', hφ', hσ', hψ', rfl⟩
  exact ⟨_, hΨ, hΨ.bounded d, φ, φ', ψ, hm, he, rfl⟩

end RealLevi
namespace ComplexClassical

local notation "hp" => isPositive_ofStar_complexMatrix _
local notation "H" => fun k => evenSO k true ℂ
local notation "Z" => fun k => ComplexWeil →* evenSO k true ℂ
local notation "E" => evenLeviEquiv c true hp (by simp)
local notation "F" => evenLeviEquiv d true hp (by simp)
local notation "P" => specialFlag n true ℂ hp (cutLabel Family.sp c.widen) (evenPerm_widen n true c)
local notation "Q" => specialFlag n true ℂ hp (cutLabel Family.sp d.widen) (evenPerm_widen n true d)

private theorem residual_change {k l : ℕ} (hR : EvenReflectionStatement k) (hr : k = l)
    {σ : HilbertRepresentation.{0,w} ((H) k)} {ψ : (Z) k}
    (hσ : IsIrreducibleUnitaryTempered (specialComplex k) σ) (hψ : IsEvenParameter k σ ψ) :
    let β := residual ℂ true z hr
    let σ' := σ.comap β.toMonoidHom β.continuous
    IsIrreducibleUnitaryTempered (specialComplex l) σ' ∧
      IsEvenParameter l σ' (rankParameter Z hr (if z = 0 then ψ else reflectParameter k ψ)) := by
  subst l
  by_cases hz : z = 0
  · simp only [Even.ArchChart.residual, ite_eq_left hz]
    exact ⟨hσ,hψ⟩
  simp only [Even.ArchChart.residual, ite_eq_right hz]
  exact ⟨epsilon_tempered hp hσ, hψ.epsilonTwist hR⟩

theorem IsEvenLeviParameter.pinned (hR : EvenReflectionStatement (n - c.last))
    {γ : (Q).pair.leviSubgroup →ₜ* (P).pair.leviSubgroup}
    (hg : PullsBack B E F (1 : ℂ ≃ₐ[ℂ] ℂ) (one_mul 1) (residual ℂ true z r) γ)
    {π : HilbertRepresentation.{0,w} (P).pair.leviSubgroup} (hu : π.IsUnitary)
    {Φ : ComplexWeil →* EvenDualLevi c} (hΦ : IsEvenLeviParameter c π Φ) :
    ∃ Ψ, IsEvenLeviParameter d (pullbackWithCharacter π γ (character B F
        (fun j => complexSigned (d.widen.width j) false (negative B j) (t j)) 1)) Ψ ∧
      Continuous Ψ ∧ BoundedEvenLevi d Ψ ∧
      ∃ (χ : ∀ i, TorusCharacter (c.widen.width i)) (ψ : (Z) (n - c.last)),
        Φ = evenLeviWeil c χ ψ ∧
        Ψ = evenLeviWeil d (permuteCharacters (forward B) (widths B) (fun _ => false)
          (negative B) t χ) (rankParameter Z r (if z = 0 then ψ else reflectParameter _ ψ)) := by
  obtain ⟨τ, σ, χ, ψ, hB, hχ, hσ, hψ, he⟩ := hΦ
  let β := residual ℂ true z r
  let σ' := σ.comap β.toMonoidHom β.continuous
  obtain ⟨hσ', hψ'⟩ := residual_change z hR r hσ hψ
  obtain ⟨τ', hB', hχ'⟩ := hB.permuteComplex (forward B) (widths B) β 1
    (σ' := σ') (LinearIsometryEquiv.refl ℂ σ.Space) (fun g x => (one_smul ℂ _).symm)
    F (fun _ => false) (negative B) t (χ := χ) hχ
  have H' := pinned_model B E F _ _ _ β 1 _ (complex_unpins B t) hg hu hB'
  let Ψ := evenLeviWeil d (permuteCharacters (forward B) (widths B) (fun _ => false)
    (negative B) t χ) (rankParameter Z r (if z = 0 then ψ else reflectParameter _ ψ))
  have hΨ : IsEvenLeviParameter d (pullbackWithCharacter π γ (character B F
      (fun j => complexSigned (d.widen.width j) false (negative B j) (t j)) 1)) Ψ :=
    ⟨τ', σ', _, _, H', hχ', hσ', hψ', rfl⟩
  exact ⟨_, hΨ, hΨ.continuous, hΨ.bounded, χ, ψ, he, rfl⟩

end ComplexClassical
end Langlands.Endoscopy.GenericIntertwining
