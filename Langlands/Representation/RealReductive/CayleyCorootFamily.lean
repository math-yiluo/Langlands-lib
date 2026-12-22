import Langlands.Representation.RealReductive.CayleyPartialLeviParity

/-! # Restriction of a full family of singular real roots -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal
open private re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero from
  Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
set_option maxHeartbeats 2500000

/-- A full strongly orthogonal family of real roots on a theta-stable Cartan,
with a compact vector whose vanishing roots it covers up to sign. -/
structure CorootFamily (n : ℕ) where
  h : LieSubalgebra ℝ R.lieAlgebra
  hh : R.IsThetaStableCartan h
  hd : Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace) = n
  α : Fin n → h →ₗ[ℝ] ℂ
  C : ∀ i, R.RealCartanRootTriple h (α i)
  hr : ∀ i, R.IsRealCartanRoot h (α i)
  ho : Pairwise fun i j => R.AreStronglyOrthogonalCartanRoots h (α i) (α j)
  X : h
  hx : (X : R.lieAlgebra) ∈ R.realKAlgebra
  hcov : ∀ γ, R.IsCartanRoot h γ → γ X = 0 → ∃ i, γ = α i ∨ γ = -α i

namespace CorootFamily
variable {R} {n : ℕ} (F : R.CorootFamily n)

theorem commute {i j : Fin n} (hij : i ≠ j) :
    ⁅(F.C i).compactDirection, (F.C j).positive⁆ = 0 := by
  obtain ⟨ha,hs,hna,hns⟩ := F.ho hij
  exact (F.C i).lie_compactDirection_positive_eq_zero_of_strong_orthogonality
    (F.C j) (F.hr i) (F.hr j) ha hs hna hns

theorem root_coroot_eq_zero {i j : Fin n} (hij : i ≠ j) : F.α i (F.C j).coroot = 0 :=
  Complex.ext (re_root_coroot_eq_zero_of_lie_compactDirection_eq_zero (F.C i) (F.C j)
    (F.commute hij)) ((F.hr i).2 _)

/-- A root in the negative count meeting two distinct coroots cannot be singular. -/
theorem nonzero_of_mixed {i j : Fin n} (hij : i ≠ j)
    (γ : F.h →ₗ[ℝ] ℂ) (hg : γ ∈ (F.C i).negativeCorootRoots)
    (hne : γ (F.C j).coroot ≠ 0) : γ F.X ≠ 0 := by
  intro hz
  obtain ⟨k,hk⟩ := F.hcov γ hg.1 hz
  have he : k = j := by
    by_contra hkj
    apply hne
    rcases hk with rfl|rfl <;> simp [F.root_coroot_eq_zero hkj]
  subst k
  have hi : γ (F.C i).coroot = 0 := by
    rcases hk with rfl|rfl <;> simp [F.root_coroot_eq_zero hij.symm]
  have he := hg.2
  rw [hi, mul_zero, Complex.exp_zero] at he
  norm_num at he

variable (F : R.CorootFamily (n+1)) (P : ParabolicPair R)
  (hP : P.splitPart = (F.h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (Q : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
  (hQ : Q.splitPart = Submodule.span ℝ ({(((F.C 0).coroot : R.lieAlgebra) : A)} : Set A))
local notation "M₀" => Q.zeroLevi.identityComponent
local notation "T" => Q.partialLeviCartan F.h
local notation "ι" => Q.partialLeviCartanInclusion F.h
local notation "p" => Q.partialLeviProjection F.hh (hle.trans hP.le)

include hQ in
theorem vanishes (i : Fin n) (Z : F.h) (hz : ((Z : R.lieAlgebra) : A) ∈ Q.splitPart) :
    F.α i.succ Z = 0 :=
  Complex.ext ((F.C i.succ).vanishes_on_corootLine Q (F.C 0) hQ (F.commute i.succ_ne_zero) Z hz)
    ((F.hr i.succ).2 _)

theorem inclusion_projection_X : ι (p F.X) = F.X := by
  obtain ⟨Y,hY⟩ := Q.exists_partialLeviCartanInclusion_eq F.hh P hP hle F.X F.hx
  rw [← hY, Q.partialLeviProjection_inclusion]

include hQ in
theorem covers_partialLevi (δ : T →ₗ[ℝ] ℂ) (hr : (M₀).IsCartanRoot T δ) (hz : δ (p F.X) = 0) :
    ∃ i : Fin n, δ = (F.α i.succ).comp ι ∨ δ = -(F.α i.succ).comp ι := by
  obtain ⟨j,hj⟩ := F.hcov (δ.comp p) (Q.isCartanRoot_partialLeviExtension F.hh (hle.trans hP.le) hr) hz
  have hn : j ≠ 0 := by
    intro he
    subst j
    have hm : (((F.C 0).coroot : R.lieAlgebra) : A) ∈ Q.splitPart := by
      rw [hQ]; exact Submodule.subset_span (Set.mem_singleton _)
    have hv : (δ.comp p) (F.C 0).coroot = 0 := by
      rw [LinearMap.comp_apply, Q.partialLeviProjection_split F.hh (hle.trans hP.le) _ hm, map_zero]
    have hn : F.α 0 (F.C 0).coroot ≠ 0 := by
      intro hz
      simpa [hz] using (F.C 0).coroot_value
    rcases hj with he|he <;> simp [he,hn] at hv
  obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hn
  refine ⟨i,?_⟩
  have he := Q.restriction_partialLeviExtension F.hh (hle.trans hP.le) δ
  rcases hj with hj|hj
  · exact Or.inl (he.symm.trans (congrArg (fun a : F.h →ₗ[ℝ] ℂ => a.comp ι) hj))
  · exact Or.inr (he.symm.trans (congrArg (fun a : F.h →ₗ[ℝ] ℂ => a.comp ι) hj))

/-- Remove the first coroot line and restrict the remaining triples to the
connected zero Levi, keeping the compact vector. -/
def tail : (M₀).CorootFamily n where
  h := T
  hh := Q.isThetaStableCartan_partialLeviCartan F.hh (hle.trans hP.le)
  hd := by
    have hs : Module.finrank ℝ Q.splitPart = 1 := by
      rw [hQ, finrank_span_singleton]
      intro hz
      have he : (F.C 0).coroot = 0 := Subtype.ext (Subtype.ext hz)
      simpa [he] using (F.C 0).coroot_value
    have hd := Q.finrank_partialLeviCartan_splitPart P hP hle
    rw [hs, F.hd] at hd
    exact Nat.add_right_cancel hd
  α i := (F.α i.succ).comp ι
  C i := (F.C i.succ).partialLeviTriple F.hh Q (hle.trans hP.le)
    (fun Z hz => congrArg Complex.re (F.vanishes Q hQ i Z hz))
  hr i := (F.C i.succ).isRealCartanRoot_partialLevi F.hh Q (hle.trans hP.le)
    (fun Z hz => congrArg Complex.re (F.vanishes Q hQ i Z hz)) (F.hr i.succ)
  ho := fun i j hij => Q.stronglyOrthogonal_partialLevi F.hh (hle.trans hP.le)
    (F.vanishes Q hQ i) (F.vanishes Q hQ j) (F.ho ((Fin.succ_injective _).ne hij))
  X := p F.X
  hx := by
    have hx := F.hx
    rw [← F.inclusion_projection_X P hP Q hle] at hx
    exact (M₀).mem_realKAlgebra.mpr (R.mem_realKAlgebra.mp hx)
  hcov := F.covers_partialLevi P hP Q hle hQ

theorem tail_X : (((F.tail P hP Q hle hQ).X : (M₀).lieAlgebra) : A) = ((F.X : R.lieAlgebra) : A) :=
  congrArg (fun Y : F.h => ((Y : R.lieAlgebra) : A)) (F.inclusion_projection_X P hP Q hle)

theorem tail_corootSign (i : Fin n) :
    ((((F.tail P hP Q hle hQ).C i).corootSign : Q.zeroLeviSubgroup) : G) = (F.C i.succ).corootSign :=
  (F.C i.succ).corootSign_partialLeviTriple F.hh Q (hle.trans hP.le)
    (fun Z hz => congrArg Complex.re (F.vanishes Q hQ i Z hz))

theorem tail_corootParitySign (i : Fin n) :
    ((F.tail P hP Q hle hQ).C i).corootParitySign = (F.C i.succ).corootParitySign :=
  (F.C i.succ).corootParitySign_partialLeviTriple F.hh (F.C 0)
    (congrArg Complex.re (F.root_coroot_eq_zero i.succ_ne_zero))
    (congrArg Complex.re (F.root_coroot_eq_zero i.succ_ne_zero.symm)) F.X F.hx
    (F.nonzero_of_mixed i.succ_ne_zero) (F.hr i.succ).1 (F.hr 0).1 Q (hle.trans hP.le) hQ
    (fun Z hz => congrArg Complex.re (F.vanishes Q hQ i Z hz))

end CorootFamily
end Langlands.RealReductive.RealReductiveGroup
