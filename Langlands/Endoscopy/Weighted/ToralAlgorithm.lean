import Langlands.Endoscopy.Weighted.ToralOrbit

/-! # Equivariance and admissibility of the successive toral reductions -/

noncomputable section
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Endoscopy.Weighted

universe u v w s t

variable {D : BasedDatum.{u,v,w}} {K : Type s} {k : Type t} [Field K] [Field k]
  {P : GradedField K k} {S : Set D.I} {X Y : ToralPoint D K} {l : ToralLabel D k}

theorem weylPoint_apply (w : D.X ≃ₗ[ℤ] D.X) (X : ToralPoint D K) (χ : D.X) :
    weylPoint w X χ = X (w.symm χ) := rfl

theorem weylPoint_root (e : D.datum.Aut) (X : ToralPoint D K) (i : D.I) :
    weylPoint e.weightEquiv X (D.datum.root (e.indexEquiv i)) = X (D.datum.root i) := by
  have h : e.weightEquiv (D.datum.root i) = D.datum.root (e.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  rw [← h, weylPoint_apply, LinearEquiv.symm_apply_apply]

theorem ToralLeading.weyl {r : ℚ} {Z : ToralPoint D k} (h : ToralLeading P X r Z)
    (w : D.X ≃ₗ[ℤ] D.X) : ToralLeading P (weylPoint w X) r (weylPoint w Z) := by
  refine ⟨fun h0 => h.1 ?_, fun χ => h.2 (w.symm χ)⟩
  ext χ
  simpa [weylPoint_apply] using LinearMap.congr_fun h0 (w χ)

theorem remainingRoots_weyl (e : D.datum.Aut) (S : Set D.I) (Z : ToralPoint D k) :
    remainingRoots (e.indexEquiv '' S) (weylPoint e.weightEquiv Z) =
      e.indexEquiv '' remainingRoots S Z := by
  ext j
  obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
  simp only [remainingRoots, Set.mem_ofPred_eq, weylPoint_root]
  simp

theorem ToralProjection.weyl (h : ToralProjection S X Y) (e : D.datum.Aut) :
    ToralProjection (e.indexEquiv '' S) (weylPoint e.weightEquiv X) (weylPoint e.weightEquiv Y) := by
  constructor
  · rintro _ ⟨i, hi, rfl⟩
    rw [weylPoint_root, weylPoint_root, h.1 i hi]
  · intro χ hχ
    apply h.2 (e.weightEquiv.symm χ)
    intro i hi
    apply e.weightEquiv.injective
    rw [e.weightEquiv_reflection, LinearEquiv.apply_symm_apply, hχ _ ⟨i, hi, rfl⟩]

theorem ToralSteps.weyl (h : ToralSteps P S X l) (e : D.datum.Aut) :
    ToralSteps P (e.indexEquiv '' S) (weylPoint e.weightEquiv X) (weylLabel e.weightEquiv l) := by
  induction l generalizing S X with
  | nil =>
    rw [ToralSteps] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, Set.image_empty _⟩
  | cons z l ih =>
    obtain ⟨r, Z⟩ := z
    rw [ToralSteps] at h
    obtain ⟨hlead, Y, hp, ht⟩ := h
    change ToralSteps P _ _ ((r, weylPoint e.weightEquiv Z) :: weylLabel e.weightEquiv l)
    rw [ToralSteps, remainingRoots_weyl]
    exact ⟨hlead.weyl _, _, hp.weyl e, ih ht⟩

/-- Equivariance uses the ambient roots throughout. -/
theorem HasToralLabel.weyl (h : HasToralLabel P X l) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D S) : HasToralLabel P (weylPoint w X) (weylLabel w l) := by
  have hw' := leviWeyl_le S hw
  rw [leviWeyl_univ] at hw'
  obtain ⟨e, rfl⟩ := hw'
  change HasToralLabel P (weylPoint e.val.weightEquiv X) (weylLabel e.val.weightEquiv l)
  constructor
  · intro j
    obtain ⟨i, rfl⟩ := e.val.indexEquiv.surjective j
    rw [weylPoint_root]
    exact h.1 i
  · simpa only [Set.image_univ, Equiv.range_eq_univ] using h.2.weyl e.val

/-- One may fix the representative of the toral orbit in the quotient graph. -/
theorem hasOrbitLabel_iff {z : LabelOrbit D S k} :
    HasOrbitLabel P (toralOrbit S X) z ↔ ∃ l, HasToralLabel P X l ∧ labelOrbit S l = z := by
  constructor
  · rintro ⟨Y, m, ho, rfl, h⟩
    obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp ho
    exact ⟨_, h.weyl hw, (labelOrbit_eq_iff.mpr ⟨w, hw, rfl⟩).symm⟩
  · rintro ⟨m, h, rfl⟩
    exact ⟨X, m, rfl, rfl, h⟩

/-- Integral annihilator description of the derived toral space for `S`. -/
def derivedToral (S : Set D.I) (k : Type*) [Field k] : Set (ToralPoint D k) :=
  {Z | ∀ χ : D.X, (∀ i ∈ S, D.datum.reflection i χ = χ) → Z χ = 0}

/-- The next graded vector lies in the previous space `V`. The new derived
space is strictly smaller, and at the end no active roots remain. -/
def ToralFlag (S : Set D.I) (V : Set (ToralPoint D k)) : ToralLabel D k → Prop
  | [] => S = ∅
  | (_, Z) :: l =>
    let S' := remainingRoots S Z
    Z ≠ 0 ∧ Z ∈ V ∧ derivedToral S' k ⊂ V ∧ ToralFlag S' (derivedToral S' k) l

/-- Conditions on the full list before taking the Levi quotient. -/
def ToralAdmissible (l : ToralLabel D k) : Prop :=
  (∀ z ∈ l, ¬ ringChar k ∣ z.1.den) ∧ l.Pairwise (fun x y => x.1 < y.1) ∧
  ToralFlag Set.univ Set.univ l

theorem leviWeyl_card_dvd (S : Set D.I) :
    Nat.card (leviWeyl D S) ∣ Nat.card D.datum.weylGroup := by
  refine dvd_trans (Subgroup.card_dvd_of_le (leviWeyl_le S)) ?_
  rw [leviWeyl_univ]
  exact Subgroup.card_range_dvd _

/-- The good-prime hypothesis is used on the order of the ambient Weyl group.
The statement imposes no surjectivity on the graded reductions. -/
def ToralAlgorithmStatement : Prop :=
  ∀ {D : BasedDatum.{u,v,w}} {K : Type s} {k : Type t} [Field K] [Field k] (P : GradedField K k),
    IsUnit (Nat.card D.datum.weylGroup : k) →
    ∀ (X : ToralPoint D K), ToralRegular X →
      ∃ l, HasToralLabel P X l ∧ ToralAdmissible l ∧
        ∀ m, HasToralLabel P X m → m = l

/-- The result for any Levi quotient follows without choices of representatives. -/
theorem orbitLabel_of_algorithm (h : ToralAlgorithmStatement.{u,v,w,s,t})
    (hu : IsUnit (Nat.card D.datum.weylGroup : k))
    (S : Set D.I) (hX : ToralRegular X) :
    ∃ l, ToralAdmissible l ∧ ∀ z, HasOrbitLabel P (toralOrbit S X) z ↔ labelOrbit S l = z := by
  obtain ⟨m, hm, ha, hu⟩ := h P hu X hX
  refine ⟨m, ha, fun z => hasOrbitLabel_iff.trans ⟨?_, fun hz => ⟨m, hm, hz⟩⟩⟩
  rintro ⟨l, hl, rfl⟩
  rw [hu l hl]

end Langlands.Endoscopy.Weighted
