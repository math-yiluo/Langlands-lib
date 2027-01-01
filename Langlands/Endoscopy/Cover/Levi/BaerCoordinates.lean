import Langlands.Endoscopy.Cover.AdmissibleCharacter

/-! # All-index coordinates for the disjoint union of signed sets -/

noncomputable section

open AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u v

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R)

/-- A coordinate at every index, before the sign pushout of Remark 3.1.3.
Asymmetric coordinates are the forced values of the labels. -/
def fullLifts : Subgroup (Lie.AffinePoints T.toGrp F × (R → Kˣ)) where
  carrier := {p | (∀ (s : K ≃ₐ[F] K) a, p.2 (D.act s a) = Units.map (s : K →* K) (p.2 a)) ∧
    (∀ a, D.Symmetric a → p.2 a / p.2 (D.neg a) = D.value a p.1) ∧
    (∀ a, ¬D.Symmetric a → p.2 a = D.value a p.1)}
  one_mem' := by simp
  mul_mem' := by
    rintro p q ⟨hp, ip, jp⟩ ⟨hq, iq, jq⟩
    refine ⟨fun s a => ?_, fun a h => ?_, fun a h => ?_⟩
    · simp only [Prod.snd_mul, Pi.mul_apply, hp, hq, map_mul]
    · simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, ← ip a h, ← iq a h]
      exact mul_div_mul_comm _ _ _ _
    · simp only [Prod.snd_mul, Prod.fst_mul, Pi.mul_apply, map_mul, jp a h, jq a h]
  inv_mem' := by
    rintro p ⟨hp, ip, jp⟩
    refine ⟨fun s a => ?_, fun a h => ?_, fun a h => ?_⟩
    · simp only [Prod.snd_inv, Pi.inv_apply, hp, map_inv]
    · simp only [Prod.snd_inv, Prod.fst_inv, Pi.inv_apply, map_inv, ← ip a h, inv_div_inv, inv_div]
    · simp only [Prod.snd_inv, Prod.fst_inv, Pi.inv_apply, map_inv, jp a h]

/-- Retain just the chosen representative of each signed orbit. -/
def sampleLift : D.fullLifts →* D.lifts where
  toFun p := by
    refine ⟨(p.val.1, fun O => p.val.2 O.out), fun O => ⟨?_, ?_⟩⟩
    · intro s hs
      exact congrArg Units.val ((p.property.1 s O.out).symm.trans (by rw [hs]))
    · by_cases h : D.Symmetric O.out
      · rw [orbitMap, dite_eq_left h]
        change p.val.2 O.out / Units.map (h.choose : K →* K) (p.val.2 O.out) = _
        rw [← p.property.1, h.choose_spec]
        exact p.property.2.1 _ h
      · rw [orbitMap, dite_eq_right h]
        exact p.property.2.2 _ h
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Presentation with one additional sign, also when there are no indices. -/
abbrev FullTuple := rootsOfUnity 2 ℂ × D.fullLifts

/-- The class of a tuple in the original quotient. -/
def present : D.FullTuple →* D.DoubleCover :=
  D.toCover.comp ((MonoidHom.id _).prodMap D.sampleLift)

/-- Independence of the index chosen in each signed orbit. -/
def ConstantOnOrbits (f : R → ℂˣ) : Prop :=
  ∀ a b, D.signedRel.r a b → f a = f b

end CoverDatum

/-- All-index coordinates describe the same topological group of lifts, and compute
both the sign test and the character products independently of representatives. -/
def BaerCoordinatesStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus T.toGrp)
    {R : Type v} [Finite R] (D : CoverDatum F K T R),
    (∃ e : D.fullLifts ≃ₜ* D.lifts, ∀ p, e p = D.sampleLift p) ∧
    IsOpenQuotientMap D.present ∧
    ∀ p : D.fullLifts, D.ConstantOnOrbits (fun a => D.normSign a (p.val.2 a)) ∧
      ∀ χ, D.IsCharacterFamily χ → D.ConstantOnOrbits (fun a => χ a (p.val.2 a))

end Langlands.Endoscopy.Cover
