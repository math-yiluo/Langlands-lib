import Langlands.Endoscopy.TransferFactor.MaximalTorus
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof

/-! # Admissible signed Galois sets and cover data of a torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u v

/-- A finite `Γ × {±1}`-set on which the sign acts freely. -/
structure AdmissibleSet (Γ : Type u) [Group Γ] (R : Type v) [Finite R] where
  act : Γ →* Equiv.Perm R
  neg : R → R
  invol : Function.Involutive neg
  free : ∀ a, neg a ≠ a
  commute : ∀ s a, act s (neg a) = neg (act s a)

namespace AdmissibleSet

variable {Γ : Type u} [Group Γ] {R : Type v} [Finite R] (D : AdmissibleSet Γ R)

/-- A symmetric orbit is transitive under the Galois action alone. -/
def Symmetric (a : R) : Prop := ∃ s, D.act s a = D.neg a

/-- One positive element in every opposite pair, without Galois invariance. -/
structure Gauge where
  pos : Set R
  flip : ∀ a, D.neg a ∈ pos ↔ a ∉ pos

/-- The signed orbits, which index the factors in the double cover. -/
def signedRel : Setoid R where
  r a b := ∃ s, D.act s a = b ∨ D.act s a = D.neg b
  iseqv := by
    refine ⟨fun a => ⟨1, Or.inl (by simp)⟩, ?_, ?_⟩
    · rintro a b ⟨s, h | h⟩
      · exact ⟨s⁻¹, Or.inl (by rw [← h, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)⟩
      · refine ⟨s⁻¹, Or.inr ?_⟩
        apply (D.act s).injective
        rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, D.commute, h, D.invol]
        rfl
    · rintro a b c ⟨s, h⟩ ⟨t, k⟩
      refine ⟨t * s, ?_⟩
      rw [map_mul, Equiv.Perm.mul_apply]
      rcases h with h | h
      · rwa [h]
      · rw [h, D.commute]
        rcases k with k | k
        · exact Or.inr (congrArg D.neg k)
        · exact Or.inl ((congrArg D.neg k).trans (D.invol _))

abbrev Orbit := Quotient D.signedRel

end AdmissibleSet

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- Kaletha's cover datum over a common Galois splitting field of the torus and the set.
The label may vanish, and different indices may have the same label. -/
structure CoverDatum (R : Type v) [Finite R] extends AdmissibleSet (K ≃ₐ[F] K) R where
  label : R → splitCharacters F K T
  galois : ∀ s a, label (act s a) = characterLattice.galoisRepresentation F K T s (label a)
  negative : ∀ a, label (neg a) = -label a

namespace CoverDatum

variable {F K T} {R : Type v} [Finite R] (D : CoverDatum F K T R)

/-- Evaluation of the label on an actual rational point. -/
def value (a : R) : Lie.AffinePoints T.toGrp F →* Kˣ where
  toFun t := pointValues F K T t (.ofAdd (D.label a))
  map_one' := by
    change Lie.characterValue (D.label a) (rationalBaseChangePoint F K T 1) = _
    simp only [rationalBaseChangePoint, map_one]
    exact CocharacterDatum.characterValue_one _
  map_mul' x y := by
    change Lie.characterValue (D.label a) (rationalBaseChangePoint F K T (x * y)) = _
    simp only [rationalBaseChangePoint, map_mul]
    exact CocharacterDatum.characterValue_mul _ _ _

/-- `F_αˣ` in the splitting field. The stabilizer acts on indices. -/
def fieldUnits (a : R) : Subgroup Kˣ where
  carrier := {x | ∀ s : K ≃ₐ[F] K, D.act s a = a → s (x : K) = x}
  one_mem' := fun s _ => by simp
  mul_mem' := fun {x y} hx hy s h => by simp [hx s h, hy s h]
  inv_mem' := fun {x} hx s h => by simp [hx s h]

/-- `F_{±α}ˣ` in the splitting field. -/
def pairUnits (a : R) : Subgroup Kˣ where
  carrier := {x | ∀ s : K ≃ₐ[F] K, D.act s a = a ∨ D.act s a = D.neg a → s (x : K) = x}
  one_mem' := fun s _ => by simp
  mul_mem' := fun {x y} hx hy s h => by simp [hx s h, hy s h]
  inv_mem' := fun {x} hx s h => by simp [hx s h]

/-- The norm predicate at a symmetric index, with the two conjugates displayed. -/
def IsNorm (a : R) (x : Kˣ) : Prop :=
  ∃ y ∈ D.fieldUnits a, ∃ s : K ≃ₐ[F] K, D.act s a = D.neg a ∧ (x : K) = y * s (y : K)

/-- Common conditions for χ-data and ζ-data. Values outside `F_αˣ` are ignored. -/
structure IsCharacterFamily (χ : R → Kˣ → ℂˣ) : Prop where
  map_mul : ∀ a, ∀ x ∈ D.fieldUnits a, ∀ y ∈ D.fieldUnits a, χ a (x * y) = χ a x * χ a y
  galois : ∀ (s : K ≃ₐ[F] K) a, ∀ x ∈ D.fieldUnits a,
    χ (D.act s a) (Units.map (s : K →* K) x) = χ a x
  neg : ∀ a, ∀ x ∈ D.fieldUnits a, χ (D.neg a) x = (χ a x)⁻¹

/-- Algebraic χ-data with the quadratic norm restriction. -/
structure IsChi (χ : R → Kˣ → ℂˣ) : Prop extends D.IsCharacterFamily χ where
  quadratic : ∀ a, D.Symmetric a → ∀ x ∈ D.pairUnits a, χ a x = if D.IsNorm a x then 1 else -1

/-- Algebraic ζ-data with the trivial restriction. -/
structure IsZeta (ζ : R → Kˣ → ℂˣ) : Prop extends D.IsCharacterFamily ζ where
  trivial : ∀ a, D.Symmetric a → ∀ x ∈ D.pairUnits a, ζ a x = 1

/-- Continuity on the fields of definition for either type of character data. -/
def IsContinuous [TopologicalSpace K] (χ : R → Kˣ → ℂˣ) : Prop :=
  ∀ a, ContinuousOn (χ a) (D.fieldUnits a : Set Kˣ)

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : T.toGrp ⟶ G}

/-- Cover datum of the absolute roots of a maximal torus. -/
def ofRoots (hG : IsConnectedReductive G) (hi : IsMaximalTorus i)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp) :
    CoverDatum F K T ↥(rootFinset K i) := by
  let ρ := characterLattice.galoisRepresentation F K T
  have h := rootFinset_isGaloisRootSet hG hi hT
  letI : Module.Free ℤ (splitCharacters F K T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  refine {
    act := {
      toFun := fun s => {
        toFun := fun a => ⟨ρ s a.val, h.galois_mem s _ a.property⟩
        invFun := fun a => ⟨ρ s⁻¹ a.val, h.galois_mem s⁻¹ _ a.property⟩
        left_inv := fun a => Subtype.ext (ρ.inv_self_apply s _)
        right_inv := fun a => Subtype.ext (ρ.self_inv_apply s _) }
      map_one' := by ext a; change ρ 1 a.val = a.val; simp
      map_mul' := by intro s t; ext a; change ρ (s * t) a.val = ρ s (ρ t a.val); rw [map_mul]; rfl }
    neg := fun a => ⟨-a.val, h.neg_mem _ a.property⟩
    invol := fun a => Subtype.ext (neg_neg a.val)
    free := ?_
    commute := fun s a => Subtype.ext (map_neg (ρ s) a.val)
    label := Subtype.val
    galois := fun _ _ => rfl
    negative := fun _ => rfl }
  intro a ha
  have he : -a.val = a.val := congrArg Subtype.val ha
  have hz : (2 : ℤ) • a.val = 0 := by
    rw [two_zsmul]; exact neg_eq_iff_add_eq_zero.mp he
  exact h.zero_not_mem (((smul_eq_zero.mp hz).resolve_left (by decide)) ▸ a.property)

end CoverDatum

/-- Comparison with the field-valued Langlands–Shelstad data for actual maximal tori. -/
def AdmissibleRootsStatement : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] [TopologicalSpace L]
    (H : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom H.X.hom]
    (S : CommGroupScheme (Spec (CommRingCat.of k))) (j : S.toGrp ⟶ H)
    (hH : IsConnectedReductive H) (hj : IsMaximalTorus j)
    (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj S).toGrp),
    let D := CoverDatum.ofRoots hH hj hS
    let ρ := characterLattice.galoisRepresentation k L S
    (∀ a, (D.Symmetric a ↔ IsSymmetric ρ a.val) ∧ D.fieldUnits a = rootFieldUnits ρ a.val ∧
      D.pairUnits a = pmRootFieldUnits ρ a.val ∧ ∀ x, D.IsNorm a x ↔ IsRootNorm ρ a.val x) ∧
    ∀ χ : splitCharacters k L S → Lˣ → ℂˣ,
      (D.IsChi (χ ∘ Subtype.val) ↔ IsChiDatum ρ (rootFinset L j) χ) ∧
      (D.IsContinuous (χ ∘ Subtype.val) ↔ IsContinuousChiDatum ρ (rootFinset L j) χ)

end Langlands.Endoscopy.Cover
