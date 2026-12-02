import Langlands.Covering.BrylinskiDeligne.SteinbergPresentation
import Langlands.Covering.BrylinskiDeligne.SteinbergRankOneCentralityProof
import Langlands.GroupTheory.UniversalCentralExtension

/-!
# Scaling the root generators of a Steinberg presentation by characters

For Steinberg presentation data on root indices `ι` and a function `χ : ι → Fˣ` that is
inverted by the opposite map and, in the rank branch at least two, multiplicative along the
ordered commutator terms (`χ γ = χ α ^ i * χ β ^ j` for every term `γ` with exponents `i, j`
of the commutator of `α` and `β`), the rule `x_α(t) ↦ x_α(χ(α) t)` preserves the Steinberg
relations. It therefore defines automorphisms of the Steinberg group and of its torus-defect
quotient. The rule is modelled on conjugation by an element of a split maximal torus, which
multiplies the parameter of `x_α` by the value of the root `α` at that element (Steinberg,
*Lectures on Chevalley Groups*, Lemma 20(c)); this module works with the abstract data only.
The Weyl words change by `w_α(a) ↦ w_α(χ(α) a)` and the torus words by
`h_α(a) ↦ h_α(χ(α) a) h_α(χ(α))⁻¹`, so the torus words are fixed in the torus-defect
quotient (compare Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples
déployés*, §5).

## Main definitions

* `SteinbergPresentationData.rootCharacters D F`: the subgroup of compatible functions.
* `SteinbergPresentationData.IsRootLabelling D r` and `labelledCharacter`: compatible
  functions obtained from a labelling of the root indices by an additive group.
* `SteinbergPresentationData.scaleFamily χ x`: the family `α, t ↦ x α (χ α * t)`.
* `SteinbergGroup.characterAction D`: the homomorphism from the compatible functions to the
  automorphisms of the Steinberg group.
* `TorusDefectQuotient.characterAction D`: the same for the torus-defect quotient.

## Main results

* `SteinbergPresentationData.satisfiesSteinbergRelations_scaleFamily` and
  `satisfiesTorusRelations_scaleFamily`: scaling preserves the relations.
* `characterAction_rootGenerator`, `characterAction_weylWord` and `characterAction_torusWord`
  in the namespaces `SteinbergGroup` and `TorusDefectQuotient`: the values of the actions.
* `SteinbergGroup.toTorusDefectQuotient_characterAction`: the quotient map intertwines the
  two actions.
* `SteinbergGroup.characterAction_eq_liftAut`: if the projection of a universal central
  extension intertwines the scaling with an automorphism `σ` of the base, then the action
  is the unique lift of `σ`.
-/

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupTheory
open scoped commutatorElement

universe u v w

variable {ι : Type u} {F : Type v} [Field F] {G : Type w} [Group G]

/-- The commutator parameter at scaled arguments is the scaled parameter. -/
theorem SteinbergCommTerm.parameter_mul (term : SteinbergCommTerm ι) (c d t u : F) :
    term.parameter (c * t) (d * u) =
      c ^ (term.leftExponent : ℕ) * d ^ (term.rightExponent : ℕ) * term.parameter t u := by
  simp only [SteinbergCommTerm.parameter, mul_pow]
  ring

namespace SteinbergPresentationData

variable (D : SteinbergPresentationData ι)

/-- The functions `χ : ι → Fˣ` with `χ(−α) = χ(α)⁻¹` that, in the rank branch at least two,
satisfy `χ γ = χ α ^ i * χ β ^ j` for every term `γ` with exponents `i, j` of the ordered
commutator of `α` and `β`. -/
def rootCharacters (F : Type v) [Field F] : Subgroup (ι → Fˣ) where
  carrier := {χ | (∀ α, χ (D.opposite α) = (χ α)⁻¹) ∧
    (D.rank = .atLeastTwo → ∀ (α β : ι) (h : β ≠ D.opposite α),
      ∀ term ∈ D.commutatorTerms α β h,
        χ term.root = χ α ^ (term.leftExponent : ℕ) * χ β ^ (term.rightExponent : ℕ))}
  one_mem' := ⟨fun _ => by simp, fun _ _ _ _ _ _ => by simp⟩
  mul_mem' := by
    rintro χ ψ ⟨hχ, hχ'⟩ ⟨hψ, hψ'⟩
    refine ⟨fun α => by simp [hχ, hψ, mul_comm], fun hr α β h term hterm => ?_⟩
    rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hχ' hr α β h term hterm,
      hψ' hr α β h term hterm, mul_pow, mul_pow, mul_mul_mul_comm]
  inv_mem' := by
    rintro χ ⟨hχ, hχ'⟩
    refine ⟨fun α => by simp [hχ], fun hr α β h term hterm => ?_⟩
    simp only [Pi.inv_apply, hχ' hr α β h term hterm, mul_inv, inv_pow]

theorem rootCharacters_opposite {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F) (α : ι) :
    χ (D.opposite α) = (χ α)⁻¹ :=
  hχ.1 α

theorem rootCharacters_commutatorTerm {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F)
    (hr : D.rank = .atLeastTwo) {α β : ι} (h : β ≠ D.opposite α) {term : SteinbergCommTerm ι}
    (hterm : term ∈ D.commutatorTerms α β h) :
    χ term.root = χ α ^ (term.leftExponent : ℕ) * χ β ^ (term.rightExponent : ℕ) :=
  hχ.2 hr α β h term hterm

/-- A labelling of the root indices by an additive group `X` (for instance the roots of a
root datum in its character lattice): the opposite index is labelled by the negative, and in
the rank branch at least two every commutator term of `α` and `β` with exponents `i, j` is
labelled by `i r(α) + j r(β)`. -/
def IsRootLabelling {X : Type*} [AddCommGroup X] (r : ι → X) : Prop :=
  (∀ α, r (D.opposite α) = -r α) ∧
    (D.rank = .atLeastTwo → ∀ (α β : ι) (h : β ≠ D.opposite α),
      ∀ term ∈ D.commutatorTerms α β h,
        r term.root = (term.leftExponent : ℕ) • r α + (term.rightExponent : ℕ) • r β)

/-- A homomorphism `t : X → Fˣ` (written additively), evaluated on a root labelling, is a
compatible function: `χ(α) = t(r(α))`. For a split torus with character lattice `X`, these
`t` are the points of the torus and `χ(α) = α(t)`. -/
theorem labelledCharacter_mem {X : Type*} [AddCommGroup X] {r : ι → X}
    (hr : D.IsRootLabelling r) (t : X →+ Additive Fˣ) :
    (fun α => (t (r α)).toMul) ∈ D.rootCharacters F := by
  refine ⟨fun α => ?_, fun hrk α β h term hterm => ?_⟩
  · simp only [hr.1 α, map_neg, toMul_neg]
  · simp only [hr.2 hrk α β h term hterm, map_add, map_nsmul, toMul_add, toMul_nsmul]

/-- The compatible function `α ↦ t(r(α))` of a root labelling `r`. -/
def labelledCharacter {X : Type*} [AddCommGroup X] {r : ι → X} (hr : D.IsRootLabelling r)
    (t : X →+ Additive Fˣ) : D.rootCharacters F :=
  ⟨fun α => (t (r α)).toMul, D.labelledCharacter_mem hr t⟩

@[simp] theorem labelledCharacter_apply {X : Type*} [AddCommGroup X] {r : ι → X}
    (hr : D.IsRootLabelling r) (t : X →+ Additive Fˣ) (α : ι) :
    (D.labelledCharacter hr t : ι → Fˣ) α = (t (r α)).toMul :=
  rfl

theorem labelledCharacter_add {X : Type*} [AddCommGroup X] {r : ι → X}
    (hr : D.IsRootLabelling r) (t t' : X →+ Additive Fˣ) :
    D.labelledCharacter hr (t + t') = D.labelledCharacter hr t * D.labelledCharacter hr t' :=
  Subtype.ext (funext fun α => by simp [labelledCharacter])

/-- The family of root elements scaled by `χ`: `α, t ↦ x α (χ α * t)`. -/
def scaleFamily (χ : ι → Fˣ) (x : ι → F → G) : ι → F → G :=
  fun α t => x α ((χ α : F) * t)

omit [Group G] in
@[simp] theorem scaleFamily_apply (χ : ι → Fˣ) (x : ι → F → G) (α : ι) (t : F) :
    scaleFamily χ x α t = x α ((χ α : F) * t) :=
  rfl

omit [Group G] in
theorem scaleFamily_one (x : ι → F → G) : scaleFamily (1 : ι → Fˣ) x = x := by
  funext α t
  simp

omit [Group G] in
theorem scaleFamily_mul (χ ψ : ι → Fˣ) (x : ι → F → G) :
    scaleFamily (χ * ψ) x = scaleFamily ψ (scaleFamily χ x) := by
  funext α t
  simp only [scaleFamily_apply, Pi.mul_apply, Units.val_mul, mul_assoc]

variable {D}

/-- Under `χ(−α) = χ(α)⁻¹`, the scaled Weyl word at `a` is the Weyl word at `χ(α) a`. -/
theorem weylWord_scaleFamily {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F) (x : ι → F → G)
    (α : ι) (a : Fˣ) :
    D.weylWord (scaleFamily χ x) α a = D.weylWord x α (χ α * a) := by
  simp only [weylWord, scaleFamily_apply, D.rootCharacters_opposite hχ, Units.val_mul,
    Units.val_inv_eq_inv_val, mul_inv, mul_neg]

/-- Root additivity gives `w_α(b) w_α(−c) = h_α(b) h_α(c)⁻¹`, where `h_α(a) = w_α(a) w_α(−1)`. -/
theorem weylWord_mul_weylWord_neg_eq_torusWord {x : ι → F → G}
    (hA : ∀ α s t, x α s * x α t = x α (s + t)) (α : ι) (b c : Fˣ) :
    D.weylWord x α b * D.weylWord x α (-c) =
      D.torusWord x α b * (D.torusWord x α c)⁻¹ := by
  rw [torusWord, torusWord, D.weylWord_neg_of_additive x hA α c, mul_inv_rev,
    mul_assoc (D.weylWord x α b), mul_inv_cancel_left]

/-- Scaling preserves the Steinberg equations. -/
theorem satisfiesSteinbergRelations_scaleFamily {x : ι → F → G}
    (hx : D.SatisfiesSteinbergRelations x) {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F) :
    D.SatisfiesSteinbergRelations (scaleFamily χ x) := by
  obtain ⟨hA, hB⟩ := hx
  refine ⟨fun α s t => by simp only [scaleFamily_apply, hA, mul_add], ?_⟩
  have hcomm := hχ.2
  revert hB hcomm
  cases D.rank with
  | one =>
    intro hB _ α a u
    have hneg : χ α * -a = -(χ α * a) := mul_neg _ _
    rw [weylWord_scaleFamily hχ, weylWord_scaleFamily hχ, hneg, scaleFamily_apply,
      hB α (χ α * a) ((χ α : F) * u), scaleFamily_apply, D.rootCharacters_opposite hχ]
    congr 1
    simp only [Units.val_mul, Units.val_inv_eq_inv_val, zpow_neg, mul_zpow]
    have hc : (χ α : F) ≠ 0 := (χ α).ne_zero
    field_simp
  | atLeastTwo =>
    intro hB hcomm α β h t u
    rw [scaleFamily_apply, scaleFamily_apply, hB α β h]
    simp only [commutatorProduct, scaleFamily_apply]
    congr 1
    apply List.map_congr_left
    intro term hterm
    rw [hcomm rfl α β h term hterm, SteinbergCommTerm.parameter_mul]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val]

/-- Under the Steinberg equations, the scaled torus word at `a` is
`h_α(χ(α) a) h_α(χ(α))⁻¹`. -/
theorem torusWord_scaleFamily {x : ι → F → G} (hx : D.SatisfiesSteinbergRelations x)
    {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F) (α : ι) (a : Fˣ) :
    D.torusWord (scaleFamily χ x) α a =
      D.torusWord x α (χ α * a) * (D.torusWord x α (χ α))⁻¹ := by
  rw [torusWord, weylWord_scaleFamily hχ, weylWord_scaleFamily hχ, mul_neg_one]
  exact weylWord_mul_weylWord_neg_eq_torusWord hx.1 α _ _

/-- Under the Steinberg and torus equations, scaling fixes the torus words. -/
theorem torusWord_scaleFamily_of_torus {x : ι → F → G} (hx : D.SatisfiesSteinbergRelations x)
    (ht : D.SatisfiesTorusRelations x) {χ : ι → Fˣ} (hχ : χ ∈ D.rootCharacters F) (α : ι)
    (a : Fˣ) : D.torusWord (scaleFamily χ x) α a = D.torusWord x α a := by
  rw [torusWord_scaleFamily hx hχ, mul_comm (χ α) a, ← ht, mul_inv_cancel_right]

/-- Scaling preserves the torus equations. -/
theorem satisfiesTorusRelations_scaleFamily {x : ι → F → G}
    (hx : D.SatisfiesSteinbergRelations x) (ht : D.SatisfiesTorusRelations x) {χ : ι → Fˣ}
    (hχ : χ ∈ D.rootCharacters F) : D.SatisfiesTorusRelations (scaleFamily χ x) := by
  intro α a b
  simp only [torusWord_scaleFamily_of_torus hx ht hχ]
  exact ht α a b

end SteinbergPresentationData

open SteinbergPresentationData

variable (D : SteinbergPresentationData ι)

namespace SteinbergGroup

/-- The endomorphism of the Steinberg group with `x_α(t) ↦ x_α(χ(α) t)`. -/
def characterEndomorphism (χ : D.rootCharacters F) : SteinbergGroup F D →* SteinbergGroup F D :=
  evaluate D (scaleFamily (χ : ι → Fˣ) (rootGenerator D))
    (satisfiesSteinbergRelations_scaleFamily (rootGenerator_satisfiesSteinbergRelations D) χ.2)

@[simp] theorem characterEndomorphism_rootGenerator (χ : D.rootCharacters F) (α : ι) (t : F) :
    characterEndomorphism D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  evaluate_rootGenerator _ _ _ α t

theorem characterEndomorphism_one :
    characterEndomorphism D (1 : D.rootCharacters F) = MonoidHom.id _ :=
  hom_ext D fun α t => by simp

theorem characterEndomorphism_mul (χ ψ : D.rootCharacters F) :
    characterEndomorphism D (χ * ψ) =
      (characterEndomorphism D χ).comp (characterEndomorphism D ψ) :=
  hom_ext D fun α t => by
    simp only [characterEndomorphism_rootGenerator, MonoidHom.comp_apply, Subgroup.coe_mul,
      Pi.mul_apply, Units.val_mul, mul_assoc]

/-- The action of the compatible functions on the Steinberg group by
`x_α(t) ↦ x_α(χ(α) t)`. -/
def characterAction : D.rootCharacters F →* MulAut (SteinbergGroup F D) where
  toFun χ := MonoidHom.toMulEquiv (characterEndomorphism D χ) (characterEndomorphism D χ⁻¹)
    (by rw [← characterEndomorphism_mul, inv_mul_cancel, characterEndomorphism_one])
    (by rw [← characterEndomorphism_mul, mul_inv_cancel, characterEndomorphism_one])
  map_one' := MulEquiv.ext fun g => by
    change characterEndomorphism D 1 g = g
    rw [characterEndomorphism_one, MonoidHom.id_apply]
  map_mul' χ ψ := MulEquiv.ext fun g => by
    change characterEndomorphism D (χ * ψ) g =
      characterEndomorphism D χ (characterEndomorphism D ψ g)
    rw [characterEndomorphism_mul, MonoidHom.comp_apply]

@[simp] theorem characterAction_apply (χ : D.rootCharacters F) (g : SteinbergGroup F D) :
    characterAction D χ g = characterEndomorphism D χ g :=
  rfl

@[simp] theorem characterAction_rootGenerator (χ : D.rootCharacters F) (α : ι) (t : F) :
    characterAction D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  characterEndomorphism_rootGenerator D χ α t

/-- The action on Weyl words: `w_α(a) ↦ w_α(χ(α) a)`. -/
theorem characterAction_weylWord (χ : D.rootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (weylWord D α a) = weylWord D α ((χ : ι → Fˣ) α * a) := by
  rw [characterAction_apply, SteinbergGroup.weylWord, SteinbergPresentationData.map_weylWord]
  simp only [characterEndomorphism_rootGenerator]
  exact weylWord_scaleFamily χ.2 (rootGenerator D) α a

/-- The action on torus words: `h_α(a) ↦ h_α(χ(α) a) h_α(χ(α))⁻¹`. -/
theorem characterAction_torusWord (χ : D.rootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (torusWord D α a) =
      torusWord D α ((χ : ι → Fˣ) α * a) * (torusWord D α ((χ : ι → Fˣ) α))⁻¹ := by
  rw [characterAction_apply, SteinbergGroup.torusWord, SteinbergPresentationData.map_torusWord]
  simp only [characterEndomorphism_rootGenerator]
  exact torusWord_scaleFamily (rootGenerator_satisfiesSteinbergRelations D) χ.2 α a

/-- An automorphism `σ` of the base of a universal central extension `p` of the Steinberg
group that satisfies `σ(p(x_α(t))) = p(x_α(χ(α) t))` lifts to the action of `χ`. -/
theorem characterAction_eq_liftAut {p : SteinbergGroup F D →* G}
    (hp : IsUniversalCentralExtension.{max u v} p) (σ : MulAut G) (χ : D.rootCharacters F)
    (hσ : ∀ α t, σ (p (rootGenerator D α t)) =
      p (rootGenerator D α (((χ : ι → Fˣ) α : F) * t))) :
    characterAction D χ = hp.liftAut σ := by
  refine hp.liftAut_unique σ _ fun g => ?_
  have h : p.comp (characterAction D χ).toMonoidHom = σ.toMonoidHom.comp p :=
    hom_ext D fun α t => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, characterAction_rootGenerator,
        hσ]
  exact DFunLike.congr_fun h g

end SteinbergGroup

namespace TorusDefectQuotient

/-- The endomorphism of the torus-defect quotient with `x_α(t) ↦ x_α(χ(α) t)`. -/
def characterEndomorphism (χ : D.rootCharacters F) :
    TorusDefectQuotient F D →* TorusDefectQuotient F D :=
  evaluate D (scaleFamily (χ : ι → Fˣ) (rootGenerator D))
    (satisfiesSteinbergRelations_scaleFamily (rootGenerator_satisfiesSteinbergRelations D) χ.2)
    (satisfiesTorusRelations_scaleFamily (rootGenerator_satisfiesSteinbergRelations D)
      (rootGenerator_satisfiesTorusRelations D) χ.2)

@[simp] theorem characterEndomorphism_rootGenerator (χ : D.rootCharacters F) (α : ι) (t : F) :
    characterEndomorphism D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  evaluate_rootGenerator _ _ _ _ α t

theorem characterEndomorphism_one :
    characterEndomorphism D (1 : D.rootCharacters F) = MonoidHom.id _ :=
  hom_ext D fun α t => by simp

theorem characterEndomorphism_mul (χ ψ : D.rootCharacters F) :
    characterEndomorphism D (χ * ψ) =
      (characterEndomorphism D χ).comp (characterEndomorphism D ψ) :=
  hom_ext D fun α t => by
    simp only [characterEndomorphism_rootGenerator, MonoidHom.comp_apply, Subgroup.coe_mul,
      Pi.mul_apply, Units.val_mul, mul_assoc]

/-- The action of the compatible functions on the torus-defect quotient by
`x_α(t) ↦ x_α(χ(α) t)`. -/
def characterAction : D.rootCharacters F →* MulAut (TorusDefectQuotient F D) where
  toFun χ := MonoidHom.toMulEquiv (characterEndomorphism D χ) (characterEndomorphism D χ⁻¹)
    (by rw [← characterEndomorphism_mul, inv_mul_cancel, characterEndomorphism_one])
    (by rw [← characterEndomorphism_mul, mul_inv_cancel, characterEndomorphism_one])
  map_one' := MulEquiv.ext fun g => by
    change characterEndomorphism D 1 g = g
    rw [characterEndomorphism_one, MonoidHom.id_apply]
  map_mul' χ ψ := MulEquiv.ext fun g => by
    change characterEndomorphism D (χ * ψ) g =
      characterEndomorphism D χ (characterEndomorphism D ψ g)
    rw [characterEndomorphism_mul, MonoidHom.comp_apply]

@[simp] theorem characterAction_apply (χ : D.rootCharacters F) (g : TorusDefectQuotient F D) :
    characterAction D χ g = characterEndomorphism D χ g :=
  rfl

@[simp] theorem characterAction_rootGenerator (χ : D.rootCharacters F) (α : ι) (t : F) :
    characterAction D χ (rootGenerator D α t) =
      rootGenerator D α (((χ : ι → Fˣ) α : F) * t) :=
  characterEndomorphism_rootGenerator D χ α t

/-- The action on Weyl words: `w_α(a) ↦ w_α(χ(α) a)`. -/
theorem characterAction_weylWord (χ : D.rootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (weylWord D α a) = weylWord D α ((χ : ι → Fˣ) α * a) := by
  rw [characterAction_apply, TorusDefectQuotient.weylWord,
    SteinbergPresentationData.map_weylWord]
  simp only [characterEndomorphism_rootGenerator]
  exact weylWord_scaleFamily χ.2 (rootGenerator D) α a

/-- In the torus-defect quotient the action fixes every torus word. -/
theorem characterAction_torusWord (χ : D.rootCharacters F) (α : ι) (a : Fˣ) :
    characterAction D χ (torusWord D α a) = torusWord D α a := by
  rw [characterAction_apply, TorusDefectQuotient.torusWord,
    SteinbergPresentationData.map_torusWord]
  simp only [characterEndomorphism_rootGenerator]
  exact torusWord_scaleFamily_of_torus (rootGenerator_satisfiesSteinbergRelations D)
    (rootGenerator_satisfiesTorusRelations D) χ.2 α a

end TorusDefectQuotient

/-- The quotient map to the torus-defect quotient is equivariant. -/
theorem SteinbergGroup.toTorusDefectQuotient_characterAction (χ : D.rootCharacters F)
    (g : SteinbergGroup F D) :
    SteinbergGroup.toTorusDefectQuotient D (SteinbergGroup.characterAction D χ g) =
      TorusDefectQuotient.characterAction D χ (SteinbergGroup.toTorusDefectQuotient D g) := by
  have h : (SteinbergGroup.toTorusDefectQuotient D).comp
      (SteinbergGroup.characterEndomorphism D χ) =
      (TorusDefectQuotient.characterEndomorphism D χ).comp
        (SteinbergGroup.toTorusDefectQuotient D) :=
    SteinbergGroup.hom_ext D fun α t => by
      simp only [MonoidHom.comp_apply, SteinbergGroup.characterEndomorphism_rootGenerator,
        SteinbergGroup.toTorusDefectQuotient_rootGenerator,
        TorusDefectQuotient.characterEndomorphism_rootGenerator]
  exact DFunLike.congr_fun h g

end Langlands.Covering.BrylinskiDeligne
