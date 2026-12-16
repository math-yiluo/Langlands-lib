import Langlands.Representation.RealReductive.VoganLieDominant
import Langlands.Representation.RealReductive.VoganLieSubset
import Langlands.Representation.RealReductive.VoganWeightOrbit

/-! # Maximizing directions for shifted highest weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
open Langlands.Algebra.HarishChandra LieAlgebra UniversalEnvelopingAlgebra WeightCone
attribute [local instance 100] LieRing.ofAssociativeRing
universe q u v i
variable {Q : Type q} [LieRing Q] [LieAlgebra ℂ Q] {L : Type u} [LieRing L] [LieAlgebra ℂ L]
  {H : LieSubalgebra ℂ Q} {j : Q →ₗ⁅ℂ⁆ L} {B : WeightBasis H} {J : Type i}
  (S : SymmetricWeightBasis j B J) {Y : H}

/-- Cartan directions in the ambient derived algebra with real weight values. -/
def directions : Submodule ℝ H where
  carrier := {X | j X ∈ derivedSeries ℂ L 1 ∧ ∀ a, (S.weight a X).im = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    refine ⟨?_,fun a => ?_⟩
    · change j ((x : Q) + (y : Q)) ∈ _
      rw [map_add]
      exact (derivedSeries ℂ L 1).add_mem hx.1 hy.1
    · rw [map_add,Complex.add_im,hx.2,hy.2,add_zero]
  smul_mem' := by
    intro t x hx
    rw [← Complex.coe_smul]
    refine ⟨?_,fun a => ?_⟩
    · change j ((t : ℂ) • (x : Q)) ∈ _
      rw [map_smul]
      exact (derivedSeries ℂ L 1).smul_mem _ hx.1
    · simp only [map_smul,smul_eq_mul,Complex.mul_im,hx.2,Complex.ofReal_im,mul_zero,zero_mul,
        add_zero]

variable [Fintype J] (hw : OrbitSymmetry S.directions (rootReflectionGroup H) B.w S.w)
local notation "ev" => evalRe S.directions
include hw

/-- A strictly dominant form attains a normalized maximum only on the
closure of its chamber. -/
theorem chamber_of_maximum (hr : IsRealRegular H Y) {f : Module.Dual ℂ H}
    (hd : StrictlyDominant Y f) {D : ℝ} {x : S.directions}
    (hm : Maximizer (ev ∘ B.w) (ev ∘ S.w) (ev f) D x) : GradingChamber B Y x.val := by
  have hpos (a : Fin B.n) (ha : 0 < (B.w a Y).re) : 0 ≤ (B.w a x.val).re := by
    obtain ⟨i,hi⟩ := exists_reflectionRoot B S.split a (B.ne_zero_of_re_ne_zero ha.ne')
    have hdom := hd i (by rwa [hi])
    obtain ⟨y,hy,hA,hP⟩ := hw.reverse_move i.reflection x
    have he := hy (i.reflection.val f)
    change ev ((i.reflection * i.reflection).val f) y = _ at he
    rw [i.reflection_mul_self] at he
    have h := hm.bound y
    change ev f y = _ at he
    rw [he,hA,hP,← hm.attain] at h
    have hle := (sub_le_sub_iff_right _).mp h
    change (i.reflection.val f x.val).re ≤ (f x.val).re at hle
    have hreal : (B.w a x.val).im = 0 := x.property.2 (.inl a)
    rw [i.reflection_apply,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,Complex.sub_re,
      Complex.mul_re,hi,hreal,mul_zero,sub_zero] at hle
    exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (f i.coroot).re * (B.w a x.val).re) hdom
  refine ⟨hr,fun a ha => ?_,fun a ha => ?_⟩
  · exact lt_of_le_of_ne (le_of_not_gt fun h => ha.not_ge (hpos a h))
      ((B.isRealRegular_iff Y).mp hr a (B.ne_zero_of_re_ne_zero ha.ne))
  · by_contra! hx
    have hn := B.ne_zero_of_re_ne_zero hx.ne'
    have hy := lt_of_le_of_ne ha ((B.isRealRegular_iff Y).mp hr a hn)
    obtain ⟨b,hb⟩ := B.exists_neg S.split a hn
    have h := hpos b (by rw [hb,LinearMap.neg_apply,Complex.neg_re]; exact neg_pos.mpr hy)
    rw [hb,LinearMap.neg_apply,Complex.neg_re] at h
    exact hx.not_ge (neg_nonneg.mp h)

variable [FiniteDimensional ℂ Q] [FiniteDimensional ℂ L]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (F : UnitaryForm (π.comp j))

/-- Under the gauge and symmetry hypotheses, imaginary parameter on the
derived algebra forces a global bound for some shifted highest weight. -/
theorem exists_bounded_of_symmetry [HasCentralRadical ℂ L] [Nontrivial V]
    (hp : ∀ x : S.directions, x ≠ 0 → 0 < gauge (ev ∘ B.w) x + gauge (ev ∘ S.w) x)
    {τ : Equiv.Perm J} (hτ : ∀ a, S.w (τ a) = - S.w a) (hi : Function.Injective j)
    (hr : IsRealRegular H Y) (hb : ∀ t : H, F.bar t ∈ H) (hy : F.bar Y = -Y.val)
    (hl : LocallyFinite (π.comp j))
    {K : LieSubalgebra ℂ L} {ν : Module.Dual ℂ K}
    {ψ : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L) →ₐ[ℂ] ℂ}
    (hK : IsSplitCartan K) (hν : IsHarishChandraParameter K ν ψ) (him : ImaginaryOnDerived ν)
    (hs : ∀ (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ L)) (v : V),
      lift ℂ π z.val v = ψ z • v) :
    ∃ μ : Module.Dual ℂ H, (∃ v, IsHighest (π.comp j) Y μ v) ∧ ∀ X ∈ S.directions,
      ((μ + B.rho Y) X).re ≤ halfPositiveSum (fun a => (S.w a X).re) := by
  let M := {f | ∃ μ, (∃ v, IsHighest (π.comp j) Y μ v) ∧ μ + B.rho Y = f}
  have hM : M.Nonempty := by
    let _ := S.split.isLieAbelian
    obtain ⟨μ,v,_,hv⟩ := highest_of_stable (π.comp j) Y hl ⊤ top_ne_bot
      (fun _ _ _ => Submodule.mem_top)
    exact ⟨_,μ,⟨v,hv⟩,rfl⟩
  suffices ∃ f ∈ M, ∀ x, ev f x ≤ gauge (ev ∘ S.w) x / 2 by
    obtain ⟨_,⟨μ,hμ,rfl⟩,h⟩ := this
    exact ⟨μ,hμ,fun X hx => h ⟨X,hx⟩⟩
  apply hw.exists_bounded hp hM hτ
  rintro _ ⟨μ,⟨v,hv⟩,rfl⟩ D x hm hx
  have hc := S.chamber_of_maximum hw hr (hv.shift_dominant B S.split hl) hm
  have he := hm.attain
  rw [hx,mul_one] at he
  obtain ⟨T,hT,hn,μ',hμ',w,hw'⟩ := S.shifted_subset hc hτ F hi hb hy hl hv hK hν him hs
    x.property.1 x.property.2 (sub_pos.mp (he.symm ▸ hm.pos))
  exact ⟨T,hT,hn,_,⟨μ',hμ',rfl⟩,w,hw'⟩

end Langlands.RealReductive.VoganLieResolution.SymmetricWeightBasis
