import Langlands.Representation.Classification.SupercuspidalInverseTranspose
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Conductor.OrderedUnramifiedTransport
import Langlands.Representation.Induction.InnerLeviTransport
import Langlands.Representation.Shahidi.KirillovMeasure
import Langlands.Representation.Shahidi.QuotientTransport
import Langlands.Representation.Whittaker.DualTransform
import Langlands.Representation.Whittaker.SupercuspidalKirillovProof

/-! # The Kirillov model on the first-column subgroup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis Whittaker
open Conductor.OrderedUnramifiedTransport

universe uF uV

section Coordinates

variable {R : Type uF} [CommRing R] (n : ℕ)

/-- In the reflected mirabolic chart the first column is fixed. -/
theorem quotientReflection_firstColumn_iff (g : GeneralLinear (n + 1) R) :
    (∀ i, (quotientReflection (n + 1) R g).val i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0)
      ↔ g ∈ mirabolic n R := by
  have he (i : Fin (n + 1)) :
      (quotientReflection (n + 1) R g).val i 0 = (g⁻¹).val (Fin.last n) i.rev := by
    rw [quotientReflection_apply, weylLong_conjugate_entry, inverseTranspose_entry, Fin.rev_zero]
  have h₁ (i : Fin (n + 1)) :
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0 =
        if i.rev = Fin.last n then 1 else 0 := by
    rw [Matrix.one_apply]
    have h : i.rev = Fin.last n ↔ i = 0 := by rw [← Fin.rev_zero, Fin.rev_inj]
    simp only [h]
  simp_rw [he, h₁]
  conv_rhs => rw [← (mirabolic n R).inv_mem_iff]
  change (∀ i : Fin (n + 1), (g⁻¹).val (Fin.last n) i.rev = if i.rev = Fin.last n then 1 else 0) ↔
    ∀ j, (g⁻¹).val (Fin.last n) j = if j = Fin.last n then 1 else 0
  constructor
  · intro h j
    simpa only [Fin.rev_rev] using h j.rev
  · intro h i
    exact h i.rev

/-- The first-coordinate stabilizer is the image of the usual mirabolic under reflection. -/
def firstColumnMirabolic : Subgroup (GeneralLinear (n + 1) R) :=
  (mirabolic n R).map (quotientReflection (n + 1) R).toMonoidHom

theorem mem_firstColumnMirabolic_iff (g : GeneralLinear (n + 1) R) :
    g ∈ firstColumnMirabolic (R := R) n ↔
      ∀ i, g.val i 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) R) i 0 := by
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact (quotientReflection_firstColumn_iff n h).mpr hh
  · intro hg
    refine ⟨quotientReflection (n + 1) R g, ?_, quotientReflection_involutive _ _ _⟩
    apply (quotientReflection_firstColumn_iff n _).mp
    simpa only [quotientReflection_involutive] using hg

end Coordinates

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (n : ℕ)

local notation "T" => F.canonicalTopologicalData
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance glTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (GeneralLinear (n + 1) F.Carrier) :=
  (T).generalLinearTopologicalGroup (n + 1)

local notation "r" => n + 1
local notation "G" => GeneralLinear (n + 1) F.Carrier
local notation "Q" => quotientReflection (n + 1) F.Carrier

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (ψ : UnitaryAdditiveCharacter F.Carrier)

/-- The same linear functional is Whittaker for the inverse character on
the reflected representation. -/
def reflectedWhittakerFunctional (ℓ : glFunctionals ψ n π) :
    glFunctionals (ψ.scale (-1)) n (π.comp (Q).toMonoidHom) :=
  ⟨ℓ.val, fun u v => by
    change ℓ.val (π (Q u.val) v) = (standardCharacter (ψ.scale (-1)) n u : ℂ) * ℓ.val v
    rw [standardCharacter_scale_neg_one, ← standardCharacter_reflected ψ u]
    exact ℓ.property (reflectedUnipotent u) v⟩

private theorem isSupercuspidal_reflected (hπ : IsSupercuspidal π) :
    IsSupercuspidal (π.comp (Q).toMonoidHom) := by
  let e := innerPullbackEquiv π (weylLong r F.Carrier)
  have hE : Representation.Equiv (π.comp (inverseTranspose r F.Carrier).toMonoidHom)
      (π.comp (Q).toMonoidHom) := by
    refine Representation.Equiv.mk e.symm.toLinearEquiv ?_
    intro g
    have h := e.symm.isIntertwining' (inverseTranspose r F.Carrier g)
    apply LinearMap.ext
    intro v
    have hv := LinearMap.congr_fun h v
    change e.symm (π (inverseTranspose r F.Carrier g) v) =
      π ((weylLong r F.Carrier)⁻¹ * inverseTranspose r F.Carrier g * weylLong r F.Carrier)
        (e.symm v) at hv
    rw [weylLong_inv] at hv
    change e.symm (π (inverseTranspose r F.Carrier g) v) = π (Q g) (e.symm v)
    rw [quotientReflection_apply]
    exact hv
  exact isSupercuspidal_of_equiv hE (isSupercuspidal_comp_inverseTranspose π hπ)

set_option maxHeartbeats 3200000 in
/-- The first-column restriction of a supercuspidal representation is
the compact Kirillov model, in reflected mirabolic coordinates. -/
def reflectedKirillovEquiv (ℓ : glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible) :
    Representation.Equiv ((π.comp (Q).toMonoidHom).comp (mirabolic n F.Carrier).subtype)
      (mirabolicCompactInduced (ψ.scale (-1)) n) := by
  let Ψ := ψ.scale (-1)
  let ρ : Representation ℂ G V := π.comp (Q).toMonoidHom
  let L := reflectedWhittakerFunctional F n π ψ ℓ
  have hρ := isSupercuspidal_reflected F n π hπ
  let e := quotientReflectionContinuous r F.Carrier
  have hirrρ : ρ.IsIrreducible := (isIrreducible_comp_continuousMulEquiv_iff π e).mpr hirr
  let A := SmoothRep.of ρ hρ.1.1
  have : Representation.IsIrreducible (ρ.comp (mirabolic n F.Carrier).subtype) :=
    SupercuspidalKirillovProof.irreducible_restriction T Ψ n A hirrρ hρ
  let B := mirabolicCoefficientMap Ψ ρ hρ.1.1 L
  have hB : B.range ≠ ⊥ := mirabolicCoefficientImage_ne_bot Ψ ρ hρ.1.1 L hℓ
  let : NonarchimedeanGroup G := (T).generalLinearNonarchimedean r
  let : LocallyCompactSpace G := (T).generalLinearLocallyCompactSpace r
  let : LocallyCompactSpace (mirabolic n F.Carrier) := Mirabolic.locallyCompactSpace
  have hne : ∃ f : MirabolicCompactFunctions Ψ n, f ≠ 0 := by
    obtain ⟨f, hf⟩ := exists_mirabolicCompactEval_one_ne_zero Ψ (n := n)
    exact ⟨f, fun hz => hf (by rw [hz]; rfl)⟩
  have hrange : B.range = mirabolicCompactSubrepresentation Ψ n :=
    range_eq_mirabolicCompact Ψ (mirabolicCompactMinimality p inferInstance F n Ψ) hne B hB
  have hmem (v : V) : B v ∈ mirabolicCompactSubrepresentation Ψ n := by
    rw [← hrange]
    exact ⟨v, rfl⟩
  let b : Representation.IntertwiningMap (ρ.comp (mirabolic n F.Carrier).subtype)
      (mirabolicCompactInduced Ψ n) :=
    { toLinearMap := B.toLinearMap.codRestrict _ hmem
      isIntertwining' := fun g => LinearMap.ext fun v =>
        Subtype.ext (LinearMap.congr_fun (B.isIntertwining' g) v) }
  refine Representation.IntertwiningMap.ofBijective b ⟨?_, ?_⟩
  · have hb : B ≠ 0 := by
      intro hz
      apply hℓ
      ext v
      have hv := congrArg (fun f => mirabolicEval Ψ n f 1) (congrArg (fun f => f v) hz)
      change ℓ.val (ρ 1 v) = 0 at hv
      simpa only [map_one, Module.End.one_apply, LinearMap.zero_apply] using hv
    intro v w hvw
    exact ((Representation.IsIrreducible.injective_or_eq_zero B).resolve_right hb)
      (congrArg Subtype.val hvw)
  · intro f
    have hf : f.val ∈ B.range := by
      rw [hrange]
      exact f.property
    obtain ⟨v, hv⟩ := hf
    exact ⟨v, Subtype.ext hv⟩

@[simp]
theorem reflectedKirillovEquiv_eval (ℓ : glFunctionals ψ n π) (hℓ : ℓ.val ≠ 0)
    (hπ : IsSupercuspidal π) (hirr : π.IsIrreducible) (v : V) (q : mirabolic n F.Carrier) :
    mirabolicCompactEval (ψ.scale (-1)) n (reflectedKirillovEquiv F n π ψ ℓ hℓ hπ hirr v) q =
      ℓ.val (π (Q q.val) v) := rfl

end Langlands.Shahidi
