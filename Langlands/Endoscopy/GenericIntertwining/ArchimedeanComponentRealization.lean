import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOuterPairs
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylComponents
import Langlands.Representation.RealReductive.ParabolicCompactLevi

/-! Two-component descent in a common real reductive realization. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
open Langlands.RealReductive
open private subgroupEquiv from
  Langlands.Representation.RealReductive.LanglandsClassification.CompactConjugateLanglandsData

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {S : RealReductiveGroup A H} {R : RealReductiveGroup A G} {c : Component H G}

/-- The inclusion has a common ambient algebra and the reflection is compact. -/
structure Realized (c : Component H G) (S : RealReductiveGroup A H)
    (R : RealReductiveGroup A G) : Prop where
  units : ∀ x, R.toUnits (c.inc x) = S.toUnits x
  dagger : S.dagger = R.dagger
  compact : c.ε ∈ R.maximalCompact

namespace Realized
variable (r : c.Realized S R) (P Q : ParabolicPair S)

def inclusion : OpenRealization S R := ⟨c.inc, c.embedding, r.units, r.dagger⟩

def k : R.maximalCompact := ⟨c.ε, r.compact⟩

theorem pullback (x : H) : r.inclusion.inc (c.τ x) =
    (r.k : G)⁻¹ * r.inclusion.inc x * r.k := by
  change c.inc (c.τ x) = c.ε⁻¹ * c.inc x * c.ε
  rw [c.inv_ε, c.conj]

/-- Transport to the conjugate pair, also when this moves the parabolic. -/
def outer : c.Outer P (r.inclusion.outer P r.k) where
  lie := r.inclusion.outerLie r.k
  exp := r.inclusion.outer_exp r.k c.τ r.pullback
  compact := r.inclusion.outer_compact r.k c.τ r.pullback
  levi := r.inclusion.outerLevi P r.k c.τ r.pullback
  split := r.inclusion.outerSplit P r.k
  conjM := r.inclusion.coe_outerLevi P r.k c.τ r.pullback
  conjA := r.inclusion.outer_coverA P r.k c.τ r.pullback
  radical := r.inclusion.outer_coverN P r.k c.τ r.pullback
  rho := r.inclusion.outer_rho P r.k

theorem stable_split (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup) :
    P.splitPart.map (R.ad c.ε) = P.splitPart := by
  let L := r.inclusion.ambient P
  refine le_antisymm ?_ ?_
  · rintro _ ⟨X,hX,rfl⟩
    exact L.ad_mem_splitPart r.compact hp hX
  · intro X hX
    refine ⟨R.ad c.ε X, L.ad_mem_splitPart r.compact hp hX, ?_⟩
    rw [← R.ad_mul, c.square, R.ad_one]

theorem stable_conj (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup) :
    (r.inclusion.ambient P).parabolicSubgroup =
      (r.inclusion.ambient P).parabolicSubgroup.map (MulAut.conj c.ε).toMonoidHom :=
  (Subgroup.mem_normalizer_iff_map_conj_eq.mp
    ((r.inclusion.ambient P).parabolicSubgroup.le_normalizer hp)).symm

theorem stable_zero (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup) (x : H) :
    c.τ x ∈ P.zeroLeviSubgroup ↔ x ∈ P.zeroLeviSubgroup := by
  rw [← r.inclusion.mem_zeroLevi, ← r.inclusion.mem_zeroLevi P x]
  change c.inc (c.τ x) ∈ _ ↔ c.inc x ∈ _
  rw [c.conj]
  have h := WeylLift.conj_mem_zeroLevi_iff (P := r.inclusion.ambient P)
    (Q := r.inclusion.ambient P) c.ε (r.stable_split P hp) (c.inc x)
  rwa [c.inv_ε] at h

/-- Reflection on a stable pair. Its action on the split part can be nontrivial. -/
def selfOuter (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup) : c.Outer P P where
  lie := r.inclusion.outerLie r.k
  exp := r.inclusion.outer_exp r.k c.τ r.pullback
  compact := r.inclusion.outer_compact r.k c.τ r.pullback
  levi := subgroupEquiv (r.inclusion.outerAut r.k c.τ r.pullback) _ _ (r.stable_zero P hp)
  split := (WeylLift.ofSplit (P := r.inclusion.ambient P) (Q := r.inclusion.ambient P)
    c.ε (r.stable_split P hp)).split
  conjM _ := rfl
  conjA X := by
    apply r.inclusion.embedding.injective
    rw [r.pullback, r.inclusion.inc_coverA, r.inclusion.inc_coverA]
    exact (WeylLift.ofSplit (P := r.inclusion.ambient P) (Q := r.inclusion.ambient P)
      c.ε (r.stable_split P hp)).conjA X
  radical n := by
    rw [P.coverN_id, ← r.inclusion.mem_nilradical P n, ← r.inclusion.mem_nilradical P (c.τ n),
      r.pullback]
    have hn := (parabolicConjugation (r.inclusion.ambient P) (r.inclusion.ambient P) c.ε
      (r.stable_conj P hp) (r.stable_split P hp)).1
    conv_lhs => rw [← hn, Subgroup.mem_map_equiv]
    rfl
  rho X := by
    rw [← r.inclusion.rho_eq P]
    exact (WeylLift.carries_ofSplit (P := r.inclusion.ambient P) (Q := r.inclusion.ambient P)
      c.ε (r.stable_split P hp) (r.stable_conj P hp)).rho X

theorem selfOuter_split (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup) (X : P.splitPart) :
    ((r.selfOuter P hp).split X : A) = R.ad c.ε X := by
  change R.ad c.ε⁻¹ X = _
  rw [c.inv_ε]

/-- Full parabolic membership in the stable case, from a decomposition on the subgroup. -/
theorem stable_parabolic (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
    (hP : P.inductionSubgroup = P.parabolicSubgroup) (g : G) :
    g ∈ (r.inclusion.ambient P).parabolicSubgroup ↔
      ∃ b h, h ∈ P.inductionSubgroup ∧ g = c.chart b h := by
  have he (b : Bool) (x : H) : c.chart b x ∈ (r.inclusion.ambient P).parabolicSubgroup ↔
      x ∈ P.inductionSubgroup := by
    rw [hP, ← r.inclusion.mem_parabolic]
    cases b
    · rfl
    · exact (r.inclusion.ambient P).parabolicSubgroup.mul_mem_cancel_left hp
  constructor
  · intro hg
    obtain ⟨b,h,rfl⟩ := c.exists_chart g
    exact ⟨b,h,(he b h).mp hg,rfl⟩
  · rintro ⟨b,h,hh,rfl⟩
    exact (he b h).mpr hh

/-- With no element in the other chart the parabolic is exactly the image of subgroup MAN. -/
theorem missing_parabolic (hp : ∀ x, c.ε * c.inc x ∉ (r.inclusion.ambient P).parabolicSubgroup)
    (hP : P.inductionSubgroup = P.parabolicSubgroup) :
    (r.inclusion.ambient P).parabolicSubgroup = P.inductionSubgroup.map c.inc := by
  rw [hP]
  apply le_antisymm
  · intro g hg
    rcases c.cover g with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨x,(r.inclusion.mem_parabolic P x).mp hg,rfl⟩
    · exact (hp x hg).elim
  · rintro _ ⟨x,hx,rfl⟩
    exact (r.inclusion.mem_parabolic P x).mpr hx

/-- The sign of the representative determines which connected pair supplies the lift. -/
theorem weyl_cases {g : G} (hg : P.splitPart.map (R.ad g) = Q.splitPart) :
    (∃ w : WeylLift P Q, g = c.inc w.rep ∧ ∀ X, (w.split X : A) = R.ad g⁻¹ X) ∨
    (∃ w : WeylLift (r.inclusion.outer P r.k) Q, g = c.inc w.rep * c.ε ∧
      ∀ X, ((r.outer P).split (w.split X) : A) = R.ad g⁻¹ X) := by
  have hi (x : H) : R.ad (c.inc x) = S.ad x := r.inclusion.ad_inc x
  rcases c.cover g with ⟨x,rfl⟩ | ⟨x,hg'⟩
  · rw [hi] at hg
    refine Or.inl ⟨WeylLift.ofSplit x hg, rfl, fun X => ?_⟩
    rw [← map_inv, hi]
    rfl
  · have eq : g = c.inc (c.τ x) * c.ε := by rw [hg', c.mul_ε, c.twist_twice]
    rw [eq] at hg ⊢
    have h : (r.inclusion.outer P r.k).splitPart.map (S.ad (c.τ x)) = Q.splitPart := by
      change (P.splitPart.map (R.ad c.ε)).map (S.ad (c.τ x)) = _
      rw [← hi, ← hg, show R.ad (c.inc (c.τ x) * c.ε) =
        (R.ad (c.inc (c.τ x))).comp (R.ad c.ε) from LinearMap.ext (R.ad_mul _ _), Submodule.map_comp]
    refine Or.inr ⟨WeylLift.ofSplit _ h, rfl, fun X => ?_⟩
    change R.ad c.ε⁻¹ (S.ad (c.τ x)⁻¹ X) = _
    rw [mul_inv_rev, R.ad_mul, ← map_inv c.inc, hi]

local notation "γ" => S.coverOneParameter (MonoidHom.id H)
local notation "δ" => R.coverOneParameter (MonoidHom.id G)

theorem curve (X : S.lieAlgebra) (t : ℝ) :
    c.curves γ X (.ofAdd t) = δ (r.inclusion.lieEquiv X) (.ofAdd t) := by
  change r.inclusion.inc (γ X (.ofAdd t)) = _
  rw [RealReductiveGroup.coverOneParameter, RealReductiveGroup.coverOneParameter,
    ParabolicPair.oneParameterLift_id_apply, ParabolicPair.oneParameterLift_id_apply,
    r.inclusion.inc_exp, map_smul]

include r in
theorem smooth_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : G → E) :
    IsSmoothAlong (c.curves γ) F ↔ IsSmoothAlong δ F := by
  constructor
  · rintro ⟨D,hD,hc,hd⟩
    refine ⟨fun w => D (w.map r.inclusion.lieEquiv.symm), hD, fun _ => hc _, ?_⟩
    intro i w g
    simpa only [r.curve, LinearEquiv.apply_symm_apply, List.map_cons] using
      hd (r.inclusion.lieEquiv.symm i) (w.map r.inclusion.lieEquiv.symm) g
  · rintro ⟨D,hD,hc,hd⟩
    refine ⟨fun w => D (w.map r.inclusion.lieEquiv), hD, fun _ => hc _, ?_⟩
    intro i w g
    simp only [r.curve, List.map_cons]
    exact hd _ _ _

end Realized
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Component
