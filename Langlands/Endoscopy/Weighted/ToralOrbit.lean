import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.Ngo.GoodCharacteristicProof

/-! # Levi Weyl orbits of toral vectors and graded labels -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

/-- Reflections of the subsystem acting on the ambient character lattice. -/
def leviWeyl (D : BasedDatum) (S : Set D.I) : Subgroup (D.X ≃ₗ[ℤ] D.X) :=
  Subgroup.closure (D.datum.reflection '' S)

variable {D : BasedDatum} {K k : Type*} [Field K] [Field k]

theorem leviWeyl_le (S : Set D.I) : leviWeyl D S ≤ leviWeyl D Set.univ :=
  Subgroup.closure_mono (Set.image_mono (Set.subset_univ S))

theorem leviWeyl_univ (D : BasedDatum) :
    leviWeyl D Set.univ =
      ((RootPairing.Equiv.weightHom D.datum).domRestrict D.datum.weylGroup).range := by
  rw [D.datum.range_weylGroup_weightHom, leviWeyl, Set.image_univ]

instance finite_leviWeyl (S : Set D.I) : Finite (leviWeyl D S) := by
  have : Finite D.datum.weylGroup := Langlands.Ngo.finite_weylGroup D.datum
  have : Finite (leviWeyl D Set.univ) := by
    rw [leviWeyl_univ]
    exact Finite.of_surjective _ (MonoidHom.rangeRestrict_surjective _)
  exact Finite.of_injective (Subgroup.inclusion (leviWeyl_le S))
    (Subgroup.inclusion_injective _)

/-- Left action on toral vectors by precomposing with the inverse. -/
def weylPoint (w : D.X ≃ₗ[ℤ] D.X) (X : ToralPoint D K) : ToralPoint D K :=
  X.comp w.symm.toLinearMap

/-- All coefficients move by the same lattice map, and the depths stay fixed. -/
def weylLabel (w : D.X ≃ₗ[ℤ] D.X) (l : ToralLabel D k) : ToralLabel D k :=
  l.map (fun z => (z.1, weylPoint w z.2))

@[simp] theorem weylPoint_one (X : ToralPoint D K) : weylPoint 1 X = X := rfl

theorem weylPoint_mul (w v : D.X ≃ₗ[ℤ] D.X) (X : ToralPoint D K) :
    weylPoint (w * v) X = weylPoint w (weylPoint v X) := rfl

@[simp] theorem weylLabel_one (l : ToralLabel D k) : weylLabel 1 l = l := by
  simp [weylLabel]

theorem weylLabel_mul (w v : D.X ≃ₗ[ℤ] D.X) (l : ToralLabel D k) :
    weylLabel (w * v) l = weylLabel w (weylLabel v l) := by
  simp [weylLabel, List.map_map, Function.comp_def, weylPoint_mul]

private def orbitSetoid {A W : Type*} [Group W] (S : Subgroup W) (f : W → A → A)
    (one : ∀ x, f 1 x = x) (mul : ∀ w v x, f (w * v) x = f w (f v x)) : Setoid A where
  r x y := ∃ w ∈ S, f w x = y
  iseqv := {
    refl := fun x => ⟨1, S.one_mem, one x⟩
    symm := by
      rintro x _ ⟨w, hw, rfl⟩
      exact ⟨w⁻¹, S.inv_mem hw, by rw [← mul, inv_mul_cancel, one]⟩
    trans := by
      rintro x _ _ ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
      exact ⟨w * v, S.mul_mem hw hv, mul w v x⟩ }

/-- The whole toral orbit space, before regularity and Galois invariance. -/
def ToralOrbit (D : BasedDatum) (S : Set D.I) (K : Type*) [Field K] :=
  Quotient (orbitSetoid (leviWeyl D S) (weylPoint (D := D) (K := K)) weylPoint_one weylPoint_mul)

/-- Label orbit space before imposing admissibility and Galois invariance. -/
def LabelOrbit (D : BasedDatum) (S : Set D.I) (k : Type*) [Field k] :=
  Quotient (orbitSetoid (leviWeyl D S) (weylLabel (D := D) (k := k)) weylLabel_one weylLabel_mul)

def toralOrbit (S : Set D.I) (X : ToralPoint D K) : ToralOrbit D S K :=
  Quotient.mk _ X

def labelOrbit (S : Set D.I) (l : ToralLabel D k) : LabelOrbit D S k :=
  Quotient.mk _ l

theorem toralOrbit_eq_iff {S : Set D.I} {X Y : ToralPoint D K} :
    toralOrbit S X = toralOrbit S Y ↔ ∃ w ∈ leviWeyl D S, weylPoint w X = Y :=
  Quotient.eq

theorem labelOrbit_eq_iff {S : Set D.I} {l m : ToralLabel D k} :
    labelOrbit S l = labelOrbit S m ↔ ∃ w ∈ leviWeyl D S, weylLabel w l = m :=
  Quotient.eq

theorem toralOrbit_surjective (S : Set D.I) :
    Function.Surjective (toralOrbit (K := K) S) :=
  Quotient.mk_surjective

theorem labelOrbit_surjective (S : Set D.I) :
    Function.Surjective (labelOrbit (k := k) S) :=
  Quotient.mk_surjective

/-- Image of the ambient regular labelling graph on the two Levi quotients. -/
def HasOrbitLabel {S : Set D.I} (P : GradedField K k) (o : ToralOrbit D S K)
    (z : LabelOrbit D S k) : Prop :=
  ∃ X l, toralOrbit S X = o ∧ labelOrbit S l = z ∧ HasToralLabel P X l

end Langlands.Endoscopy.Weighted
