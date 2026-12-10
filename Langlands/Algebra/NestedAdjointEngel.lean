import Langlands.Algebra.NestedAdjointTransverseDeterminant
import Mathlib.Algebra.Lie.EngelSubalgebra
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Engel subalgebras in nested adjoint centralizers -/

open Function LieAlgebra LieSubalgebra Module Submodule

noncomputable section

namespace Langlands.Algebra

theorem engel_map_of_lieEquiv {K L L' : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    (e : L ≃ₗ⁅K⁆ L') (t : L) :
    (engel K t).map e.toLieHom = engel K (e t) := by
  have h (n : ℕ) (y : L) : ((ad K L' (e t)) ^ n) (e y) = e (((ad K L t) ^ n) y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', End.mul_apply, ih, ad_apply, LieEquiv.map_lie]
  ext y
  obtain ⟨z, rfl⟩ := e.surjective y
  constructor
  · rintro ⟨w, hw, hwz⟩
    have hw' : w = z := e.injective hwz
    obtain ⟨n, hn⟩ := (mem_engel_iff K t w).mp hw
    rw [hw'] at hn
    exact (mem_engel_iff K (e t) (e z)).mpr ⟨n, by rw [h, hn, map_zero]⟩
  · intro hz
    obtain ⟨n, hn⟩ := (mem_engel_iff K (e t) (e z)).mp hz
    rw [h, ← e.map_zero] at hn
    exact ⟨z, (mem_engel_iff K t z).mpr ⟨n, e.injective hn⟩, rfl⟩

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {s : L} (t : adjointCentralizer (K := K) s)

local notation "P" => LinearMap.range (ad K L s)
local notation "Z" => adjointCentralizer (K := K) s
local notation "W" => adjointCentralizer (K := K) t

/-- When the action of `t` is invertible on the transverse range of `s`,
its ambient Engel subalgebra lies in the centralizer of `s` and is its
Engel subalgebra there. -/
theorem engel_nestedAdjointCentralizer (hs : (ad K L s).IsSemisimple)
    (ht : IsUnit (adjointCentralizerTransverseAction s t)) :
    engel K (t : L) = (engel K t).map (Z).incl := by
  let e := prodEquivOfIsCompl P (Z).toSubmodule (isCompl_adjointCentralizer_range hs).symm
  let A := adjointCentralizerTransverseAction s t
  let D := ad K Z t
  let F := ad K L (t : L)
  have hstep (w : P × Z) : F (e w) = e (A w.1, D w.2) := by
    change ⁅(t : L), (w.1 : L) + (w.2 : L)⁆ = (A w.1 : L) + (D w.2 : L)
    rw [lie_add]
    rfl
  have he (n : ℕ) (w : P × Z) : (F ^ n) (e w) = e ((A ^ n) w.1, (D ^ n) w.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', End.mul_apply, ih]
      exact hstep ((A ^ n) w.1, (D ^ n) w.2)
  have hAi : Injective A := LinearMap.ker_eq_bot.mp ((LinearMap.isUnit_iff_ker_eq_bot A).mp ht)
  have hA (n : ℕ) : Injective (fun w : P ↦ (A ^ n) w) := by
    induction n with
    | zero => exact injective_id
    | succ n ih =>
      simp only [pow_succ', End.mul_apply]
      exact hAi.comp ih
  ext y
  constructor
  · obtain ⟨⟨p, q⟩, rfl⟩ := e.surjective y
    intro hy
    obtain ⟨n, hn⟩ := (mem_engel_iff K (t : L) (e (p, q))).mp hy
    change (F ^ n) (e (p, q)) = 0 at hn
    rw [he, ← e.map_zero] at hn
    have h := e.injective hn
    have hp : p = 0 := hA n ((congrArg Prod.fst h).trans (map_zero (A ^ n)).symm)
    have hq : (D ^ n) q = 0 := congrArg Prod.snd h
    refine ⟨q, (mem_engel_iff K t q).mpr ⟨n, hq⟩, ?_⟩
    change (q : L) = (p : L) + (q : L)
    simp [hp]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨n, hn⟩ := (mem_engel_iff K t q).mp hq
    change (D ^ n) q = 0 at hn
    refine (mem_engel_iff K (t : L) (q : L)).mpr ⟨n, ?_⟩
    have h0 : e (0, q) = (q : L) := by simp [e]
    change (F ^ n) (q : L) = 0
    rw [← h0, he, map_zero, hn, ← Prod.zero_eq_mk, map_zero]

/-- A Cartan Engel subalgebra of the first centralizer is an ambient Cartan
when the second parameter acts invertibly on the transverse range. -/
theorem isCartanSubalgebra_engel_nestedAdjointCentralizer
    (hs : (ad K L s).IsSemisimple) (ht : IsUnit (adjointCentralizerTransverseAction s t))
    (hc : (engel K t).IsCartanSubalgebra) : (engel K (t : L)).IsCartanSubalgebra := by
  refine ⟨?_, normalizer_engel K (t : L)⟩
  rw [engel_nestedAdjointCentralizer t hs ht]
  let e := LieSubalgebra.equivMapOfInjective (f := (Z).incl) (K := engel K t) Subtype.val_injective
  exact e.nilpotent_iff_equiv_nilpotent.mp hc.nilpotent

/-- In the same transverse invertible situation, the nested ordinary
centralizer is the entire ambient centralizer of the second parameter. -/
def nestedAdjointCentralizerEquiv (hs : (ad K L s).IsSemisimple)
    (ht : IsUnit (adjointCentralizerTransverseAction s t)) :
    W ≃ₗ[K] adjointCentralizer (K := K) (t : L) := by
  refine LinearEquiv.ofBijective (nestedAdjointCentralizerInclusion t) ⟨?_, ?_⟩
  · intro x y h
    have hh := congrArg (fun z : adjointCentralizer (K := K) (t : L) ↦ (z : L)) h
    exact Subtype.ext (Subtype.ext hh)
  · intro x
    have hx : (x : L) ∈ engel K (t : L) :=
      (mem_engel_iff K (t : L) (x : L)).mpr
        ⟨1, by simpa only [pow_one, ad_apply] using
          (mem_adjointCentralizer_iff (t : L) (x : L)).mp x.2⟩
    rw [engel_nestedAdjointCentralizer t hs ht] at hx
    obtain ⟨y, _, hy⟩ := hx
    have hy' : (y : L) = (x : L) := hy
    have hty : y ∈ W := by
      apply (mem_adjointCentralizer_iff t y).mpr
      apply Subtype.ext
      change ⁅(t : L), (y : L)⁆ = 0
      rw [hy']
      exact x.2
    exact ⟨⟨y, hty⟩, Subtype.ext hy'⟩

@[simp]
theorem coe_nestedAdjointCentralizerEquiv_apply (hs : (ad K L s).IsSemisimple)
    (ht : IsUnit (adjointCentralizerTransverseAction s t)) (x : W) :
    (nestedAdjointCentralizerEquiv t hs ht x : L) = ((x : Z) : L) :=
  rfl

omit [FiniteDimensional K L] in
theorem engel_eq_adjointCentralizer_of_isSemisimple {x : L} (h : (ad K L x).IsSemisimple) :
    engel K x = adjointCentralizer (K := K) x := by
  apply LieSubalgebra.toSubmodule_injective
  change (ad K L x).maxGenEigenspace 0 = (ad K L x).ker
  rw [h.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, End.eigenspace_zero]

end Langlands.Algebra
