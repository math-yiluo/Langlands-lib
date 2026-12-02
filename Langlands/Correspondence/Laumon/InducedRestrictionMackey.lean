import Langlands.Correspondence.Laumon.InducedRestrictionSwan
import Langlands.Weil.Representation.DirectSum
import Langlands.Weil.Representation.InductionAlongCoinduction

/-!
# Mackey decomposition for finite-index induction

The restriction of `FiniteRepresentation.induceAlong` is the direct sum of the induced
representations indexed by a system of double-coset representatives. This is Serre,
*Linear Representations of Finite Groups*, §7.3, Proposition 22, in the left-equivariant
function model and with restriction along a homomorphism.
-/

noncomputable section

namespace Langlands.Henniart.Laumon

open FiniteRepresentation

universe uK uG uD uH uV uT

variable {k : Type uK} [Field k] {G : Type uG} [Group G] {D : Type uD} [Group D]
  {H : Type uH} [Group H] {T : Type uT}
  (ιD : D →* G) (ιH : H →* G) (hιH : Function.Injective ιH) [ιH.range.FiniteIndex]
  (A : FiniteRepresentation.{uK, uH, uV} k H)

private abbrev mackeySummand (s : G) : FiniteRepresentation.{uK, uD, max uD uV} k D :=
  induce (restrictInduceSubgroup ιD ιH s) (restrict (restrictInduceConj ιD ιH hιH s) A)

private def mackeyComponent (s : G) :
    Representation.coindV ιH A.representation →ₗ[k] mackeySummand ιD ιH hιH A s where
  toFun φ := ⟨fun d => φ.val (s⁻¹ * ιD d), by
    intro d₀ d
    change φ.val (s⁻¹ * ιD ((d₀ : D) * d)) =
      A.representation (restrictInduceConj ιD ιH hιH s d₀) (φ.val (s⁻¹ * ιD d))
    have he : s⁻¹ * ιD ((d₀ : D) * d) =
        ιH (restrictInduceConj ιD ιH hιH s d₀) * (s⁻¹ * ιD d) := by
      rw [map_mul, apply_restrictInduceConj]
      group
    rw [he]
    exact φ.property _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [ιH.range.FiniteIndex] in
private theorem existsUnique_inverseDoubleCoset (s : T → G)
    (hs : ∀ g : G, ∃! t : T, ∃ (d : D) (h : H), g = ιD d * s t * ιH h) (g : G) :
    ∃! t : T, ∃ (h : H) (d : D), g = ιH h * (s t)⁻¹ * ιD d := by
  have he (t : T) : (∃ (d : D) (h : H), g⁻¹ = ιD d * s t * ιH h) ↔
      ∃ (h : H) (d : D), g = ιH h * (s t)⁻¹ * ιD d := by
    constructor
    · rintro ⟨d, h, hdh⟩
      exact ⟨h⁻¹, d⁻¹, by simpa [mul_assoc] using congrArg Inv.inv hdh⟩
    · rintro ⟨h, d, hhd⟩
      exact ⟨d⁻¹, h⁻¹, by simpa [mul_assoc] using congrArg Inv.inv hhd⟩
  exact (existsUnique_congr he).mp (hs g⁻¹)

/-- The extension from one double coset is independent of its two group factors. -/
private theorem mackeyValue_eq_of_mul_eq (s : G) (φ : mackeySummand ιD ιH hιH A s)
    {h h' : H} {d d' : D} (he : ιH h * s⁻¹ * ιD d = ιH h' * s⁻¹ * ιD d') :
    A.representation h (φ.val d) = A.representation h' (φ.val d') := by
  have he' : s⁻¹ * ιD d = (ιH h)⁻¹ * (ιH h' * s⁻¹ * ιD d') := by
    rw [← he]
    group
  have hc : s⁻¹ * ιD (d * d'⁻¹) * s = ιH (h⁻¹ * h') := by
    rw [map_mul, map_inv, ← mul_assoc, he', map_mul, map_inv]
    group
  let r : restrictInduceSubgroup ιD ιH s :=
    ⟨d * d'⁻¹, (mem_restrictInduceSubgroup ιD ιH s _).mpr ⟨h⁻¹ * h', hc.symm⟩⟩
  have hr : restrictInduceConj ιD ιH hιH s r = h⁻¹ * h' :=
    hιH ((apply_restrictInduceConj ιD ιH hιH s r).trans hc)
  have hv := φ.property r d'
  change φ.val ((d * d'⁻¹) * d') =
    A.representation (restrictInduceConj ιD ιH hιH s r) (φ.val d') at hv
  have hd : (d * d'⁻¹) * d' = d := by group
  rw [hd, hr] at hv
  rw [hv]
  change (A.representation h * A.representation (h⁻¹ * h')) (φ.val d') = _
  rw [← map_mul, mul_inv_cancel_left]

private theorem mackeyComponents_bijective (s : T → G)
    (hs : ∀ g : G, ∃! t : T, ∃ (d : D) (h : H), g = ιD d * s t * ιH h) :
    Function.Bijective (LinearMap.pi fun t => mackeyComponent ιD ιH hιH A (s t)) := by
  classical
  have cover := existsUnique_inverseDoubleCoset ιD ιH s hs
  constructor
  · intro φ ψ he
    apply Subtype.ext
    funext y
    obtain ⟨t, h, d, hy⟩ := (cover y).exists
    have ev := congrArg (fun F : ∀ t, mackeySummand ιD ιH hιH A (s t) => (F t).val d) he
    change φ.val ((s t)⁻¹ * ιD d) = ψ.val ((s t)⁻¹ * ιD d) at ev
    rw [hy, mul_assoc, φ.property, ψ.property, ev]
  · intro F
    have hex (y : G) : ∃ t : T, ∃ (h : H) (d : D), y = ιH h * (s t)⁻¹ * ιD d :=
      (cover y).exists
    choose t h d eq using hex
    let lift (y : G) : A := A.representation (h y) ((F (t y)).val (d y))
    have compatible {i j : T} (hij : i = j) {a b : H} {v w : D}
        (he : ιH a * (s i)⁻¹ * ιD v = ιH b * (s j)⁻¹ * ιD w) :
        A.representation a ((F i).val v) = A.representation b ((F j).val w) := by
      subst j
      exact mackeyValue_eq_of_mul_eq ιD ιH hιH A (s i) (F i) he
    have lift_apply (y : G) (i : T) (a : H) (v : D)
        (hy : y = ιH a * (s i)⁻¹ * ιD v) : lift y = A.representation a ((F i).val v) :=
      compatible ((cover y).unique ⟨h y, d y, eq y⟩ ⟨a, v, hy⟩) ((eq y).symm.trans hy)
    refine ⟨⟨lift, ?_⟩, ?_⟩
    · intro a y
      have hy : ιH a * y = ιH (a * h y) * (s (t y))⁻¹ * ιD (d y) :=
        (congrArg (ιH a * ·) (eq y)).trans (by simp [mul_assoc])
      change lift (ιH a * y) = A.representation a (lift y)
      rw [lift_apply _ (t y) (a * h y) (d y) hy, lift_apply y (t y) (h y) (d y) (eq y),
        map_mul]
      rfl
    · funext i
      apply Subtype.ext
      funext v
      change lift ((s i)⁻¹ * ιD v) = (F i).val v
      rw [lift_apply _ i 1 v (by simp), map_one]
      rfl

/-- Mackey's equivalence for finite-index induction along an injective homomorphism. The
restriction map `ιD` is arbitrary. In coinduction coordinates the `t`-component sends `φ`
to the function `d ↦ φ((s t)⁻¹ * ιD d)`. -/
def restrictInduceEquiv [Fintype T] (s : T → G)
    (hs : ∀ g : G, ∃! t : T, ∃ (d : D) (h : H), g = ιD d * s t * ιH h) :
    FiniteRepresentation.Equiv (restrict ιD (induceAlong ιH hιH A))
      (directSum fun t => induce (restrictInduceSubgroup ιD ιH (s t))
        (restrict (restrictInduceConj ιD ιH hιH (s t)) A)) := by
  classical
  let c := InductionAlong.rangeCoinductionEquiv ιH hιH A
  let e := LinearEquiv.ofBijective _ (mackeyComponents_bijective ιD ιH hιH A s hs)
  let p := DirectSum.linearEquivFunOnFintype k T (fun t => (mackeySummand ιD ιH hιH A (s t) : Type _))
  refine Representation.Equiv.mk ((c.trans e).trans p.symm) fun g => ?_
  apply LinearMap.ext
  intro φ
  apply p.injective
  change p (p.symm (e (c ((restrict ιD (induceAlong ιH hιH A)).representation g φ)))) =
    p (DirectSum.lmap (fun t => (mackeySummand ιD ιH hιH A (s t)).representation g)
      (p.symm (e (c φ))))
  rw [LinearEquiv.apply_symm_apply]
  funext t
  apply Subtype.ext
  funext d
  change φ.val ((s t)⁻¹ * ιD d * ιD g) =
    ((p (p.symm (e (c φ)))) t).val (d * g)
  rw [LinearEquiv.apply_symm_apply]
  change φ.val ((s t)⁻¹ * ιD d * ιD g) = φ.val ((s t)⁻¹ * ιD (d * g))
  rw [map_mul, mul_assoc]

end Langlands.Henniart.Laumon
