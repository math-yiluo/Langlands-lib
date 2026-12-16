import Langlands.Representation.RealReductive.VoganLieMaximum
import Langlands.Representation.RealReductive.VoganLiePermutation

/-! # A bounded shifted highest weight for imaginary parameters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra WeightCone
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i} [Fintype J]
  (S : SymmetricWeightBasis j B J) {Y : H}
local notation "ev" => evalRe S.directions

/-- The shifted weight is bounded on all real grading directions in the
derived algebra by half the sum of the positive complementary weights. -/
def ShiftBound (Y : H) (μ : Module.Dual ℂ H) : Prop :=
  ∀ X ∈ S.directions, ((μ + B.rho Y) X).re ≤ halfPositiveSum (fun a => (S.w a X).re)

variable [FiniteDimensional ℂ Q]

private theorem reflect (i : ReflectionRoot H) (x : S.directions) :
    ∃ y : S.directions, ∀ f, ev (i.reflection.val f) x = ev f y := by
  let Y := x.val - i.root x.val • i.coroot
  have he (f : Module.Dual ℂ H) : i.reflection.val f x.val = f Y := by
    rw [i.reflection_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul]
    simp only [Y,map_sub,map_smul,smul_eq_mul,mul_comm]
  have hy : Y ∈ S.directions := by
    constructor
    · obtain ⟨e,f,_,_,hef⟩ := i.bracket
      have hh : j i.coroot ∈ derivedSeries ℂ L 1 := by
        rw [← hef,LieHom.map_lie]
        change ⁅j e,j f⁆ ∈ (⁅(⊤ : LieIdeal ℂ L),(⊤ : LieIdeal ℂ L)⁆).toSubmodule
        rw [LieSubmodule.lieIdeal_oper_eq_linear_span']
        exact Submodule.subset_span ⟨j e,trivial,j f,trivial,rfl⟩
      change j ((x.val : Q) - i.root x.val • (i.coroot : Q)) ∈ _
      rw [map_sub,map_smul]
      exact (derivedSeries ℂ L 1).sub_mem x.property.1 ((derivedSeries ℂ L 1).smul_mem _ hh)
    · intro a
      obtain ⟨p,hp⟩ := S.full_perm i.reflection
      rw [← he,hp]
      exact x.property.2 _
  exact ⟨⟨Y,hy⟩,fun f => congrArg Complex.re (he f)⟩

theorem orbitSymmetry : OrbitSymmetry S.directions (rootReflectionGroup H) B.w S.w := by
  refine ⟨compact_perm B S.split,S.complementary_perm,?_⟩
  let P (w : rootReflectionGroup H) :=
    ∀ x : S.directions, ∃ y : S.directions, ∀ f, ev (w.val f) x = ev f y
  have mul (w u : rootReflectionGroup H) (hw : P w) (hu : P u) : P (w*u) := by
    intro x
    obtain ⟨y,hy⟩ := hw x
    obtain ⟨z,hz⟩ := hu y
    exact ⟨z,fun f => (hy (u.val f)).trans (hz f)⟩
  intro w
  have hw : w ∈ Subgroup.closure (Set.range (ReflectionRoot.reflection (H := H))) := by
    rw [ReflectionRoot.closure_range]; exact Subgroup.mem_top _
  suffices P w ∧ P w⁻¹ from this.1
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨i,rfl⟩ := hw
    rw [inv_eq_of_mul_eq_one_right i.reflection_mul_self]
    exact ⟨S.reflect i,S.reflect i⟩
  | one =>
    rw [inv_one]
    exact ⟨fun x => ⟨x,fun _ => rfl⟩,fun x => ⟨x,fun _ => rfl⟩⟩
  | mul w u _ _ h k =>
    rw [mul_inv_rev]
    exact ⟨mul _ _ h.1 k.1,mul _ _ k.2 h.2⟩
  | inv w _ h => rw [inv_inv]; exact h.symm

variable [FiniteDimensional ℂ L] [HasCentralRadical ℂ L]

omit [FiniteDimensional ℂ Q] in
theorem gauge_pos (hi : Function.Injective j) (x : S.directions) (hx : x ≠ 0) :
    0 < gauge (ev ∘ B.w) x + gauge (ev ∘ S.w) x := by
  rw [← gauge_sum]
  have hpos : ∃ a, 0 < (S.weight a x.val).re := by
    by_contra! hn
    obtain ⟨p,hp⟩ := S.full_neg
    have hzero (a) : S.weight a x.val = 0 := by
      have h := hn (p a)
      rw [← hp,LinearMap.neg_apply,Complex.neg_re] at h
      exact Complex.ext (le_antisymm (hn a) (neg_nonpos.mp h)) (x.property.2 a)
    have hc : j x.val ∈ center ℂ L := by
      rw [← self_module_ker_eq_center,← ad_ker_eq_self_module_ker,LieHom.mem_ker]
      apply S.b.ext
      intro a
      change ⁅j x.val,S.b a⁆ = 0
      rw [S.eigen,hzero,zero_smul]
    have h := Langlands.Algebra.isCompl_center_derived_of_radical_eq_center
      (HasCentralRadical.radical_eq_center (R := ℂ) (L := L))
    have he := Submodule.disjoint_def.mp h.disjoint _ hc x.property.1
    exact hx (Subtype.ext (Subtype.ext (hi (he.trans (map_zero j).symm))))
  obtain ⟨a,ha⟩ := hpos
  apply Finset.sum_pos' (fun _ _ => le_max_right _ _)
  refine ⟨a,Finset.mem_univ _,?_⟩
  cases a <;> exact lt_max_of_lt_left ha

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))

/-- For a nonzero representation with imaginary parameter on the derived
algebra, local finiteness and the unitary form on restriction yield a
highest vector whose weight satisfies the shift bound. -/
theorem exists_shiftBound [Nontrivial V] (hi : Function.Injective j)
    (hr : IsRealRegular H Y) (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j))
    {K : LieSubalgebra ℂ L} {ν : Module.Dual ℂ K}
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hK : IsSplitCartan K) (hν : IsHarishChandraParameter K ν ψ) (him : ImaginaryOnDerived ν)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v) :
    ∃ μ : Module.Dual ℂ H, (∃ v, IsHighest (π.comp j) Y μ v) ∧ S.ShiftBound Y μ := by
  obtain ⟨τ,hτ⟩ := S.complementary_neg
  exact S.exists_bounded_of_symmetry S.orbitSymmetry F (S.gauge_pos hi) hτ hi hr hb hy hl hK hν him hs

end Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
