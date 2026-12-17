import Langlands.Ngo.Local.TameTorusQuotient
import Langlands.Ngo.Local.CyclicLeadingTermProof
import Langlands.Ngo.Local.TameLeadingProof

/-! # The tame quotient by equivariant integral points with neutral reduction -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative Representation

universe u v w z t

variable {X : Type w} [AddCommGroup X] {s : Module.End ℤ X}
  {I : Type z} [Group I] {Y : Type t} [AddCommGroup Y]
  {ρ : Representation ℤ I Y} {g : I} {e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ)}

theorem cyclic_coinvariant_relations (hg : ∀ i, ∃ j : ℕ, ρ i = ρ g ^ j) :
    Coinvariants.ker ρ = LinearMap.range (ρ g - 1) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨i, y⟩, rfl⟩
    change ρ i y - y ∈ LinearMap.range (ρ g - 1)
    obtain ⟨j, hj⟩ := hg i
    rw [hj]
    exact ⟨(∑ k ∈ Finset.range j, ρ g ^ k) y, LinearMap.congr_fun (mul_geom_sum (ρ g) j) y⟩
  · rintro _ ⟨y, rfl⟩
    exact Coinvariants.sub_mem_ker g y

private theorem cyclic_dual_ker (hg : ∀ i, ∃ j : ℕ, ρ i = ρ g ^ j)
    (he : ∀ y x, e (ρ g y) (s x) = e y x) (y : Y) :
    y ∈ Coinvariants.ker ρ ↔ ∃ d : X →ₗ[ℤ] ℤ, ∀ x, e y x = d (s x) - d x := by
  constructor
  · rw [cyclic_coinvariant_relations hg]
    rintro ⟨b, rfl⟩
    refine ⟨-e (ρ g b), fun x => ?_⟩
    change e (ρ g b - b) x = _
    rw [map_sub, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.neg_apply, he, neg_sub_neg]
  · rintro ⟨d, hd⟩
    let b := e.symm d
    have h : e (ρ g⁻¹ b) = d.comp s := by
      ext x
      have h' := he (ρ g⁻¹ b) x
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h'
      exact h'.symm.trans (congrArg (fun l : X →ₗ[ℤ] ℤ => l (s x)) (e.apply_symm_apply d))
    apply Coinvariants.mem_ker_of_eq g⁻¹ b
    apply e.injective
    ext x
    rw [map_sub, LinearMap.sub_apply, h, LinearMap.comp_apply, hd]
    simp [b]

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] {c : Coordinates K L}
  {ζ : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L}

local notation "degL" => Module.finrank (LaurentSeries K) L

/-- A representative with monomial character values. -/
def tameMonomial (c : Coordinates K L) (ζ : Kˣ) (s : Module.End ℤ X)
    (y : X →ₗ[ℤ] ℤ) : Multiplicative X →* Lˣ where
  toFun x := tameParameter c ^ y (cyclicSum s degL x.toAdd) *
    tameConstant K L (ζ ^ y (cyclicWeight s degL x.toAdd))
  map_one' := by simp
  map_mul' x z := by
    simp only [toAdd_mul, map_add, zpow_add, map_mul]
    exact mul_mul_mul_comm _ _ _ _

theorem tameMonomial_mem (hζ : IsPrimitiveRoot (ζ : K) degL) (hσ : IsGenerator c ζ σ)
    (hs : s ^ degL = 1) (y : X →ₗ[ℤ] ℤ) : tameMonomial c ζ s y ∈ tameTorus s σ := by
  intro x
  have h := cyclic_leading_act hs hζ y x
  simp only [tameMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, h.1, h.2]
  simp only [map_mul, map_zpow, tame_parameter_rotation hσ, tame_constant_rotation, mul_zpow]
  ac_rfl

theorem tameMonomial_represents (c : Coordinates K L) (ζ : Kˣ) (s : Module.End ℤ X)
    (y : X →ₗ[ℤ] ℤ) : tameRepresents c ζ s (tameMonomial c ζ s y) y := by
  constructor
  · intro x
    simp only [tameMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul,
      (tame_parameter_zpow c _).1, (tame_constant_spec c _).1, mul_one]
  · intro x _
    simp only [tameMonomial, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, map_mul,
      (tame_parameter_zpow c _).2, (tame_constant_spec c _).2, one_mul]

theorem tameRepresents.mul {p q : Multiplicative X →* Lˣ} {y z : X →ₗ[ℤ] ℤ}
    (hp : tameRepresents c ζ s p y) (hq : tameRepresents c ζ s q z) :
    tameRepresents c ζ s (p * q) (y + z) := by
  constructor
  · intro x
    rw [MonoidHom.mul_apply, map_mul, toAdd_mul, hp.1 x, hq.1 x, LinearMap.add_apply]
  · intro x hx
    rw [MonoidHom.mul_apply, map_mul, hp.2 x hx, hq.2 x hx, LinearMap.add_apply, zpow_add]

variable [Module.Free ℤ X] [Module.Finite ℤ X]

omit [Module.Finite ℤ X] in
theorem tameRepresents_zero_iff (c : Coordinates K L) (ζ : Kˣ) (hs : s ^ degL = 1)
    (p : Multiplicative X →* Lˣ) : tameRepresents c ζ s p 0 ↔ tameNeutral c s p := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  constructor
  · intro hp x
    obtain ⟨a, ha⟩ := (tameOrder_one_iff c _).mp (toAdd.injective (hp.1 x))
    refine ⟨a, ha, fun hx => ?_⟩
    rw [← (tame_integral_spec c a).2, ha, hp.2 x ((cyclicSum_zero_iff hs x).mpr hx),
      LinearMap.zero_apply, zpow_zero]
  · intro hp
    constructor
    · intro x
      exact congrArg toAdd ((tameOrder_one_iff c _).mpr (by obtain ⟨a, h, _⟩ := hp x; exact ⟨a, h⟩))
    · intro x hx
      obtain ⟨a, ha, h⟩ := hp x
      rw [← ha, (tame_integral_spec c a).2, h ((cyclicSum_zero_iff hs x).mp hx),
        LinearMap.zero_apply, zpow_zero]

theorem exists_tameRepresents (hζ : IsPrimitiveRoot (ζ : K) degL) (hσ : IsGenerator c ζ σ)
    (hs : s ^ degL = 1) (e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ)) (p : tameTorus s σ) :
    ∃ y, tameRepresents c ζ s p.val (e y) := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  let v : X →+ ℤ :=
    { toFun x := (tameOrder c (p.val (ofAdd x))).toAdd
      map_zero' := by simp
      map_add' x y := by simp }
  let a := (tameLeading c).comp p.val
  have hv (x : X) : v.toIntLinearMap (s x) = v.toIntLinearMap x := by
    change (tameOrder c (p.val (ofAdd (s x)))).toAdd = _
    rw [p.property x, (tame_rotation hσ _).1]
    rfl
  have ha (x : X) : a (ofAdd (s x)) = ζ ^ v.toIntLinearMap x * a (ofAdd x) := by
    change tameLeading c (p.val (ofAdd (s x))) = _
    rw [p.property x]
    exact (tame_rotation hσ _).2
  obtain ⟨y, hy, hy'⟩ := cyclic_leading_surjective hs hζ v.toIntLinearMap a hv ha
  refine ⟨e.symm y, ?_⟩
  rw [e.apply_symm_apply]
  exact ⟨fun x => (hy x).symm, fun x hx => (hy' x hx).symm⟩

theorem tameRepresents_iff (hζ : IsPrimitiveRoot (ζ : K) degL) (hs : s ^ degL = 1)
    (hg : ∀ i, ∃ j : ℕ, ρ i = ρ g ^ j) (he : ∀ y x, e (ρ g y) (s x) = e y x)
    {p : Multiplicative X →* Lˣ} {y : Y} (hp : tameRepresents c ζ s p (e y)) (z : Y) :
    ofAdd (Coinvariants.mk ρ y) = ofAdd (Coinvariants.mk ρ z) ↔ tameRepresents c ζ s p (e z) := by
  let _ : NeZero degL := ⟨Module.finrank_pos.ne'⟩
  rw [ofAdd.injective.eq_iff, Coinvariants.mk_eq_iff, cyclic_dual_ker hg he,
    ← cyclic_leading_ker hs hζ]
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero, zpow_sub, mul_inv_eq_one]
  constructor
  · rintro ⟨hv, ha⟩
    exact ⟨fun x => (hp.1 x).trans (hv x), fun x hx => (hp.2 x hx).trans (ha x hx)⟩
  · intro hq
    exact ⟨fun x => (hp.1 x).symm.trans (hq.1 x), fun x hx => (hp.2 x hx).symm.trans (hq.2 x hx)⟩

theorem tameQuotient : TameQuotientStatement.{u,v,w,z,t} := by
  intro K L _ _ _ _ _ _ c ζ σ hζ hσ X _ _ _ s hs I _ Y _ ρ g e hg he
  choose y hy using exists_tameRepresents hζ hσ hs e
  let F (p : tameTorus s σ) := ofAdd (Coinvariants.mk ρ (y p))
  have hF (p : tameTorus s σ) (b : Y) : F p = ofAdd (Coinvariants.mk ρ b) ↔
      tameRepresents c ζ s p.val (e b) := tameRepresents_iff hζ hs hg he (hy p) b
  let f : tameTorus s σ →* Multiplicative ρ.Coinvariants :=
    { toFun := F
      map_one' := by
        have h : tameRepresents c ζ s (1 : tameTorus s σ).val (e 0) := by
          rw [map_zero]
          exact ⟨fun x => by simp, fun x _ => by simp⟩
        simpa using (hF 1 0).mpr h
      map_mul' p q := by
        have h : tameRepresents c ζ s (p * q).val (e (y p + y q)) := by
          rw [map_add]
          exact (hy p).mul (hy q)
        simpa only [map_add, ofAdd_add] using (hF _ _).mpr h }
  refine ⟨f, ⟨?_, ?_, hF⟩, ?_⟩
  · intro b
    obtain ⟨y', hy'⟩ := Coinvariants.mk_surjective ρ b.toAdd
    refine ⟨⟨tameMonomial c ζ s (e y'), tameMonomial_mem hζ hσ hs _⟩, ?_⟩
    have h := (hF ⟨_, tameMonomial_mem hζ hσ hs (e y')⟩ y').mpr
      (tameMonomial_represents c ζ s (e y'))
    rw [hy'] at h
    exact h
  · intro p
    have h := hF p 0
    rw [map_zero, ofAdd_zero, map_zero, tameRepresents_zero_iff c ζ hs] at h
    exact h
  · intro f' hf'
    exact MonoidHom.ext fun p => (hf'.2.2 p (y p)).mpr (hy p)

end Langlands.Ngo.Local
