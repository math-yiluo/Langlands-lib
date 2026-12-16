import Langlands.Representation.RealReductive.VoganLieHermitian
import Langlands.Representation.RealReductive.VoganLieEigenbasis

/-! # A highest weight alternative from an opposite-root flag -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i k
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {Y X : H} {l : List (Module.Dual ℂ H)}

/-- A flag starting at the Cartan plus opposite roots of the smaller algebra
for `Y` and reaching the negative eigenspaces of the ambient grading by `X`.
The projection to the Cartan pulls the quotient weights back to characters. -/
structure OppositeFlag (j : Q →ₗ⁅ℂ⁆ L) (Y X : H) (l : List (Module.Dual ℂ H)) where
  A : LieSubalgebra ℂ L
  E : LieSubalgebra ℂ L
  p : L →ₗ[ℂ] H
  cartan : ∀ t : H, j t ∈ A ∧ p (j t) = t
  opposite : ∀ y ∈ positiveRootSubmodule H (-Y), j y ∈ A ∧ p (j y) = 0
  split : ∀ a ∈ A, ∃ y ∈ positiveRootSubmodule H (-Y), a = j (p a) + j y
  bracket : ∀ a ∈ E, ∀ b ∈ E, p ⁅a,b⁆ = 0
  negative : ∀ (y : L) (r : ℝ), r < 0 → ⁅j X,y⁆ = (r : ℂ) • y → y ∈ E ∧ p y = 0
  flag : Flag A E (l.map p.dualMap)

namespace OppositeFlag
variable (D : OppositeFlag j Y X l)

theorem conditions (μ : Module.Dual ℂ H) : OppositeConditions j D.A (D.p.dualMap μ) Y where
  range := by
    intro a ha
    obtain ⟨y,_,he⟩ := D.split a ha
    exact ⟨(D.p a : Q) + y,(map_add j _ _).trans he.symm⟩
  cartan t := (D.cartan t).1
  opposite y hy := by
    refine ⟨(D.opposite y hy).1,?_⟩
    change μ (D.p (j y)) = 0
    rw [(D.opposite y hy).2,map_zero]

variable [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))
  {μ : Module.Dual ℂ H} {v : V}

omit [FiniteDimensional ℂ Q] in
private theorem propagate {I : Type i} (C : VoganLieResolution π I)
    (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hv : IsHighest (π.comp j) Y μ v)
    (ha : ∀ s : List (Module.Dual ℂ H), s.Sublist l → s ≠ [] → C.Acyclic D.A (D.p.dualMap (μ + s.sum))) :
    ¬ C.Acyclic D.E (D.p.dualMap (μ + l.sum)) := by
  have hz (η : Module.Dual ℂ H) (a : L) (h : a ∈ D.E) (b : L) (h' : b ∈ D.E) :
      D.p.dualMap η ⁅a,b⁆ = 0 := by
    change η (D.p ⁅a,b⁆) = 0
    rw [D.bracket a h b h',map_zero]
  have he := C.flag_transfer (D.p.dualMap μ) D.flag (hz μ) (by
    intro α hα
    obtain ⟨η,_,rfl⟩ := List.mem_map.mp hα
    exact hz η) (by
    intro s hs hn
    obtain ⟨t,ht,rfl⟩ := List.sublist_map_iff.mp hs
    have h := ha t ht (by rintro rfl; exact hn rfl)
    rwa [map_add,map_list_sum] at h)
  rw [map_add,map_list_sum,he]
  apply F.not_acyclic_of_highest C hb hy hv
  intro a ha
  obtain ⟨y,h,he⟩ := D.split a ha
  exact ⟨D.p a,y,h,he,rfl⟩

include D in
/-- If the total shift violates the real grading constraint, a nonempty
sublist shift occurs up to shifted Weyl conjugacy. -/
theorem shifted_highest [HasCentralRadical ℂ L] (hi : Function.Injective j)
    (hH : IsSplitCartan H) (hY : IsRealRegular H Y) (B : WeightBasis H)
    (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j)) (hv : IsHighest (π.comp j) Y μ v)
    {K : LieSubalgebra ℂ L} {ν : Module.Dual ℂ K}
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hK : IsSplitCartan K) (hν : IsHarishChandraParameter K ν ψ) (him : ImaginaryOnDerived ν)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v)
    {J : Type k} [Fintype J] {b : Module.Basis J ℂ L} {d : J → ℝ}
    (hd : j X ∈ derivedSeries ℂ L 1) (hg : IsRealAdBasis (j X) b d)
    (hne : ((μ + l.sum) X).re + (∑ a, max (d a) 0) / 2 ≠ 0) :
    ∃ s : List (Module.Dual ℂ H), s.Sublist l ∧ s ≠ [] ∧
      ∃ μ' : Module.Dual ℂ H, (∃ v', IsHighest (π.comp j) Y μ' v') ∧
        ∃ w : rootReflectionGroup H, w.val (μ' + B.rho Y) = μ + s.sum + B.rho Y := by
  obtain ⟨C⟩ := VoganLieResolution.nonempty π
  by_contra hn
  have ha (s : List (Module.Dual ℂ H)) (hsl : s.Sublist l) (hns : s ≠ []) :
      C.Acyclic D.A (D.p.dualMap (μ + s.sum)) := by
    by_contra hc
    apply hn
    refine ⟨s,hsl,hns,?_⟩
    apply (D.conditions (μ + s.sum)).weyl_of_not_acyclic hH hY B hi hl
      (F.hasDisjointSubspaces hl) _ _ hc
    intro t
    exact congrArg (μ + s.sum) (D.cartan t).2
  have he := C.real_shift_zero_of_basis hg hK hν him hs hd (D.flag.le (D.cartan X).1)
    (χ := D.p.dualMap (μ + l.sum)) (by
      intro y r hr he
      obtain ⟨hy,hp⟩ := D.negative y r hr he
      refine ⟨hy,?_⟩
      change (μ + l.sum) (D.p y) = 0
      rw [hp,map_zero]) (D.propagate F C hb hy hv ha)
  change ((μ + l.sum) (D.p (j X))).re + _ = 0 at he
  rw [(D.cartan X).2] at he
  exact hne he

end OppositeFlag
end Langlands.RealReductive.VoganLieResolution
