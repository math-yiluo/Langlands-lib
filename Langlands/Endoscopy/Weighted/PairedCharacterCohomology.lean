import Langlands.Endoscopy.Weighted.PairedTraceCenters
import Langlands.Endoscopy.LocalDuality.ExponentialCupProof
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # First cohomology of the finite character action -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CharacterCohomology
open Nonstandard TwistedConjugacy LocalDuality Multiplicative
open private LocalDuality.periodExp_eq_iff LocalDuality.exponentialHom
  LocalDuality.exponentialHom_surjective LocalDuality.period_ne_zero from
  Langlands.Endoscopy.LocalDuality.ExponentialCupProof
open private log_vanishing from Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 13000

variable {D : BasedDatum} {Γ : Type*} [Group Γ] (ρ : Γ →* D.datum.Aut)

/-- Character action, in multiplicative notation for the left cocycle convention. -/
@[instance_reducible]
def action : MulDistribMulAction Γ (Multiplicative D.X) where
  smul g x := ofAdd ((ρ g).weightEquiv x.toAdd)
  one_smul x := by change ofAdd ((ρ 1).weightEquiv x.toAdd) = x; rw [map_one]; rfl
  mul_smul g h x := by
    change ofAdd ((ρ (g*h)).weightEquiv x.toAdd) = _
    rw [map_mul]
    rfl
  smul_one g := congrArg ofAdd (map_zero (ρ g).weightEquiv)
  smul_mul g x y := congrArg ofAdd (map_add (ρ g).weightEquiv x.toAdd y.toAdd)

/-- Algebraic first cohomology of the character lattice. -/
abbrev Classes :=
  letI := action ρ
  H1 Γ (Multiplicative D.X)

local notation "R" => centerRelations D ρ ∅
local notation "T" => latticeAnnihilator (R)
local notation "Y" => D.Y
local notation "M" => Multiplicative D.X
local notation "pair" => D.datum.toLinearMap

private theorem vanish {P : Type*} [AddCommGroup P] (l : Y →+ P)
    (h : ∀ g y, l ((ρ g).coweightEquiv y) = l y) : R ≤ l.ker := by
  apply show _ ≤ l.ker.toIntSubmodule from sup_le (Submodule.span_le.mpr ?_)
    (Submodule.span_le.mpr ?_)
  · rintro _ ⟨g, y, rfl⟩
    change l (y - (ρ g).coweightEquiv.symm y) = 0
    rw [map_sub, sub_eq_zero, ← h g ((ρ g).coweightEquiv.symm y), LinearEquiv.apply_symm_apply]
  · rintro _ ⟨i, hi, _⟩
    exact hi.elim

private theorem fixed (t : T) (g : Γ) (y : Y) :
    t.val (ofAdd ((ρ g).coweightEquiv y)) = t.val (ofAdd y) := by
  have h : (ρ g).coweightEquiv y - y ∈ R :=
    Submodule.mem_sup_left (Submodule.subset_span
      ⟨g, (ρ g).coweightEquiv y, by rw [LinearEquiv.symm_apply_apply]⟩)
  exact div_eq_one.mp (by rw [← map_div, ← ofAdd_sub]; exact t.property _ h)

private theorem integral_difference (l m : Y →+ ℂ) (h : ∀ y, periodExp (l y) = periodExp (m y)) :
    ∃ a : D.X, ∀ y, (pair a y : ℂ) = l y - m y := by
  choose n hn using fun y => (LocalDuality.periodExp_eq_iff _ _).mp (h y)
  let f : Y →+ ℤ := AddMonoidHom.mk' n (by
    intro y z
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_add, hn, hn, hn, map_add, map_add]
    abel)
  obtain ⟨a, ha⟩ := D.datum.toPerfPair.surjective f.toIntLinearMap
  exact ⟨a, fun y => (congrArg (Int.cast : ℤ → ℂ) (LinearMap.congr_fun ha y)).trans (hn y)⟩

variable [MulDistribMulAction Γ (Multiplicative D.X)]
  (ha : ∀ g : Γ, ∀ x : Multiplicative D.X, (g • x).toAdd = (ρ g).weightEquiv x.toAdd)

private def Lifts (t : T) (z : Cocycle Γ M) : Prop :=
  ∃ l : Y →+ ℂ, (∀ y, periodExp (l y) = (t.val (ofAdd y) : ℂ)) ∧
    ∀ g y, (pair (z.val g).toAdd y : ℂ) = l ((ρ g).coweightEquiv y) - l y

include ha in
private theorem exists_lift (t : T) : ∃ z, Lifts ρ t z := by
  obtain ⟨f, hf⟩ := Module.projective_lifting_property LocalDuality.exponentialHom.toIntLinearMap
    t.val.toAdditiveRight.toIntLinearMap LocalDuality.exponentialHom_surjective
  let l := f.toAddMonoidHom
  have hl (y : Y) : periodExp (l y) = (t.val (ofAdd y) : ℂ) :=
    congrArg (fun v : Additive ℂˣ => (v.toMul : ℂ)) (LinearMap.congr_fun hf y)
  have hc (g : Γ) := integral_difference (D := D)
    (l.comp (ρ g).coweightEquiv.toAddMonoidHom) l (by
      intro y
      change periodExp (l ((ρ g).coweightEquiv y)) = _
      rw [hl, hl, fixed])
  choose c h using hc
  have he (g : Γ) (y : Y) : (pair (c g) y : ℂ) = l ((ρ g).coweightEquiv y) - l y := h g y
  refine ⟨⟨fun g => ofAdd (c g), ?_⟩, l, hl, he⟩
  intro g k
  apply toAdd.injective
  rw [toAdd_mul, ha, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd]
  apply D.datum.toPerfPair.injective
  ext y
  apply Int.cast_injective (α := ℂ)
  change (pair (c (g*k)) y : ℂ) = (pair (c g + (ρ g).weightEquiv (c k)) y : ℂ)
  rw [map_add, LinearMap.add_apply, Int.cast_add, RootPairing.Equiv.toLinearMap_weightEquiv,
    he, he, he, map_mul, RootPairing.Equiv.mul_eq_comp,
    RootPairing.Equiv.coweightEquiv_comp_toLin, LinearEquiv.trans_apply]
  abel

include ha in
private theorem lift_eq {t : T} {z w : Cocycle Γ M} (hz : Lifts ρ t z) (hw : Lifts ρ t w) :
    (Quotient.mk (cohomologySetoid Γ M) z) = Quotient.mk _ w := by
  obtain ⟨l, hl, h⟩ := hz
  obtain ⟨m, hm, k⟩ := hw
  obtain ⟨a, ha'⟩ := integral_difference (D := D) m l (fun y => (hm y).trans (hl y).symm)
  refine Quotient.sound ⟨ofAdd a, fun g => ?_⟩
  apply toAdd.injective
  rw [toAdd_mul, toAdd_mul, toAdd_inv, ha, toAdd_ofAdd]
  apply D.datum.toPerfPair.injective
  ext y
  apply Int.cast_injective (α := ℂ)
  change (pair (w.val g).toAdd y : ℂ) = (pair (-a + (z.val g).toAdd + (ρ g).weightEquiv a) y : ℂ)
  rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, map_neg, LinearMap.neg_apply,
    Int.cast_add, Int.cast_add, Int.cast_neg, RootPairing.Equiv.toLinearMap_weightEquiv,
    k, h, ha', ha']
  abel

private theorem neutral_lift : Lifts ρ 1 ⟨1, fun g h => by simp⟩ := by
  refine ⟨0, fun y => ?_, fun g y => ?_⟩
  · simp [periodExp]
  · simp

private theorem mul_lift {t u : T} {z w : Cocycle Γ M} (hz : Lifts ρ t z) (hw : Lifts ρ u w) :
    Lifts ρ (t*u) (mulCocycle z w) := by
  obtain ⟨l, hl, h⟩ := hz
  obtain ⟨m, hm, k⟩ := hw
  refine ⟨l + m, fun y => ?_, fun g y => ?_⟩
  · change periodExp (l y + m y) = (t.val (ofAdd y) : ℂ) * (u.val (ofAdd y) : ℂ)
    rw [← hl, ← hm, periodExp, mul_add, Complex.exp_add]
    rfl
  · change (pair ((z.val g).toAdd + (w.val g).toAdd) y : ℂ) = _
    rw [map_add, LinearMap.add_apply, Int.cast_add, h, k, AddMonoidHom.add_apply,
      AddMonoidHom.add_apply]
    abel

private def boundary : T →* H1 Γ M where
  toFun t := Quotient.mk _ (exists_lift ρ ha t).choose
  map_one' := lift_eq ρ ha (exists_lift ρ ha 1).choose_spec (neutral_lift ρ)
  map_mul' t u := lift_eq ρ ha (exists_lift ρ ha _).choose_spec
    (mul_lift ρ (exists_lift ρ ha t).choose_spec (exists_lift ρ ha u).choose_spec)

include ha in
private theorem average [Finite Γ] (z : Cocycle Γ M) :
    ∃ l : Y →+ ℂ, ∀ g y, (pair (z.val g).toAdd y : ℂ) = l ((ρ g).coweightEquiv y) - l y := by
  let _ := Fintype.ofFinite Γ
  let s (y : Y) := ∑ k : Γ, (pair (z.val k).toAdd y : ℂ)
  let l : Y →+ ℂ := AddMonoidHom.mk' (fun y => -s y / Fintype.card Γ) (by
    intro y w
    simp only [s, map_add, Int.cast_add, Finset.sum_add_distrib, neg_add, add_div])
  refine ⟨l, fun g y => ?_⟩
  have he : s y = Fintype.card Γ * (pair (z.val g).toAdd y : ℂ) + s ((ρ g).coweightEquiv y) := by
    have hk (k : Γ) : (pair (z.val (g*k)).toAdd y : ℂ) =
        (pair (z.val g).toAdd y : ℂ) + (pair (z.val k).toAdd ((ρ g).coweightEquiv y) : ℂ) := by
      rw [z.property, toAdd_mul, ha, map_add, LinearMap.add_apply, Int.cast_add,
        RootPairing.Equiv.toLinearMap_weightEquiv]
    have hs := Equiv.sum_comp (Equiv.mulLeft g) (fun k => (pair (z.val k).toAdd y : ℂ))
    change ∑ k : Γ, (pair (z.val (g*k)).toAdd y : ℂ) = s y at hs
    rw [← hs]
    simp only [hk, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, s]
  have hn : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change _ = -s ((ρ g).coweightEquiv y) / Fintype.card Γ - -s y / Fintype.card Γ
  rw [he]
  field_simp
  ring

private theorem period_one {x : ℂ} {n : ℤ} (h : (n : ℂ) = x) : periodExp x = 1 := by
  have he := (LocalDuality.periodExp_eq_iff x 0).mpr ⟨n, by rwa [sub_zero]⟩
  simpa only [periodExp, mul_zero, Complex.exp_zero] using he

private theorem onto [Finite Γ] : Function.Surjective (boundary ρ ha) := by
  intro c
  induction c using Quotient.inductionOn with | _ z =>
  obtain ⟨l, h⟩ := average ρ ha z
  let f := (LocalDuality.exponentialHom.comp l).toMultiplicativeLeft
  have hf : f ∈ T := by
    apply vanish ρ f.toAdditiveRight
    intro g y
    apply Additive.toMul.injective
    apply Units.ext
    exact (LocalDuality.periodExp_eq_iff _ _).mpr ⟨_, h g y⟩
  let t : T := ⟨f, hf⟩
  exact ⟨t, lift_eq ρ ha (exists_lift ρ ha t).choose_spec ⟨l, fun _ => rfl, h⟩⟩

private theorem ker_boundary :
    (boundary ρ ha).ker = (latticeAnnihilator (latticeSaturation R)).subgroupOf T := by
  ext t
  change boundary ρ ha t = 1 ↔ t.val ∈ latticeAnnihilator (latticeSaturation R)
  constructor
  · intro ht
    let z := (exists_lift ρ ha t).choose
    obtain ⟨l, hl, h⟩ := (exists_lift ρ ha t).choose_spec
    have e : Quotient.mk (cohomologySetoid Γ M) ⟨1, fun g k => by simp⟩ = Quotient.mk _ z :=
      ht.symm
    obtain ⟨a, ha'⟩ := Quotient.exact e
    let m : Y →+ ℂ := AddMonoidHom.mk' (fun y => (pair a.toAdd y : ℂ)) (by
      intro y w
      rw [map_add, Int.cast_add])
    have hinv : R ≤ (l - m).ker := by
      apply vanish
      intro g y
      have hz : z.val g = a⁻¹ * 1 * g • a := ha' g
      have he : (pair (z.val g).toAdd y : ℂ) = l ((ρ g).coweightEquiv y) - l y := h g y
      rw [hz, mul_one, toAdd_mul, toAdd_inv, ha, map_add, LinearMap.add_apply, map_neg,
        LinearMap.neg_apply, Int.cast_add, Int.cast_neg, RootPairing.Equiv.toLinearMap_weightEquiv]
        at he
      change l ((ρ g).coweightEquiv y) - (pair a.toAdd ((ρ g).coweightEquiv y) : ℂ) =
        l y - (pair a.toAdd y : ℂ)
      linear_combination -he
    intro x hx
    obtain ⟨n, hn, hn'⟩ := hx
    have he : (l - m) (n • x.toAdd) = 0 := hinv hn'
    rw [map_nsmul, nsmul_eq_mul, mul_eq_zero, or_iff_right (Nat.cast_ne_zero.mpr hn.ne'),
      AddMonoidHom.sub_apply, sub_eq_zero] at he
    apply Units.ext
    rw [← ofAdd_toAdd x, ← hl]
    exact period_one (n := pair a.toAdd x.toAdd) he.symm
  · intro ht
    obtain ⟨l, hl, he⟩ := log_vanishing D (R) t.val ht
    let m : Y →+ ℂ := AddMonoidHom.mk' (fun y => l y / (2 * Real.pi * Complex.I)) (by
      intro y w
      rw [map_add, add_div])
    apply lift_eq ρ ha (exists_lift ρ ha t).choose_spec
      (w := ⟨1, fun g k => by simp⟩)
    refine ⟨m, fun y => ?_, fun g y => ?_⟩
    · change Complex.exp ((2 * Real.pi * Complex.I) * (l y / (2 * Real.pi * Complex.I))) = _
      rw [mul_div_cancel₀ _ LocalDuality.period_ne_zero, he]
    · have h := hl _ (Submodule.mem_sup_left (Submodule.subset_span
        ⟨g, (ρ g).coweightEquiv y, by rw [LinearEquiv.symm_apply_apply]⟩) :
          (ρ g).coweightEquiv y - y ∈ R)
      rw [map_sub, sub_eq_zero] at h
      change (pair 0 y : ℂ) = l ((ρ g).coweightEquiv y) / _ - l y / _
      rw [h, sub_self]
      simp

omit [MulDistribMulAction Γ (Multiplicative D.X)] in
/-- The order of the first cohomology of the character lattice is the order of
the torsion subgroup of the cocharacter coinvariants. -/
theorem card_classes [Finite Γ] :
    Nat.card (Classes ρ) = Nat.card (AddCommGroup.torsion (Y ⧸ R)) := by
  let _ := action ρ
  have ha' : ∀ g : Γ, ∀ x : M, (g • x).toAdd = (ρ g).weightEquiv x.toAdd := fun _ _ => rfl
  obtain ⟨_, _, _, hi, hj⟩ := annihilatorQuotient Y _ _ (le_latticeSaturation (R))
    (isFiniteRelIndex_latticeSaturation _)
  have h := Subgroup.index_ker (boundary ρ ha')
  rw [MonoidHom.range_eq_top.mpr (onto ρ ha'), Subgroup.card_top, ker_boundary] at h
  exact h.symm.trans (hi.trans (hj.trans (CenterPresentation.saturation_index (R))))

end Langlands.Endoscopy.Weighted.CharacterCohomology
