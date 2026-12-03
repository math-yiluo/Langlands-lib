import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.KPSegmentRelations
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # Scalar values on the small centre of a Kazhdan–Patterson cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Classical
open GeneralLinear (determinant scalar scalarToCenter)
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap projection projection_inl
  projection_sectionMap sectionMap)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

universe uF uG uA uV

section ScalarLifts

variable {F : Type uF} [Field F] {A : Type uA} [CommGroup A] {r : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) A) (e : ℕ)

/-- The cocycle section evaluated at a scalar whose entry is an `e`-th power. -/
def scalarPowerLift (a : Fˣ) : σ.Extension := sectionMap σ (scalar (a ^ e))

@[simp]
theorem projection_scalarPowerLift (a : Fˣ) : projection σ (scalarPowerLift σ e a) = scalar (a ^ e) :=
  projection_sectionMap σ _

@[simp]
theorem determinant_scalarPowerLift (a : Fˣ) :
    determinant (projection σ (scalarPowerLift σ e a)) = a ^ (e * r) := by
  rw [projection_scalarPowerLift, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_mul]

/-- All such lifts are central when the coefficients have exponent dividing `e`. -/
theorem scalarPowerLift_mem_center (hexp : ∀ a : A, a ^ e = 1) (a : Fˣ) :
    scalarPowerLift σ e a ∈ Subgroup.center σ.Extension := by
  let x := sectionMap σ (scalar a)
  have hx : x ^ e ∈ Subgroup.center σ.Extension := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hk : projection σ ⁅x, y⁆ = 1 := by
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact (Subgroup.mem_center_iff.mp (scalarToCenter (n := r) a).property _).symm
    exact (pow_mul_eq_mul_pow_of_commutator_mem_center e (σ.ker_projection_le_center hk)
      (σ.ker_projection_pow e hexp _ hk)).symm
  have hright : (x ^ e).right = scalar (a ^ e) := by
    change projection σ (x ^ e) = _
    rw [map_pow, show projection σ x = scalar a from rfl, map_pow]
  have hsec : sectionMap σ (x ^ e).right = (inl σ (x ^ e).left)⁻¹ * x ^ e := by
    calc
      _ = (inl σ (x ^ e).left)⁻¹ * (inl σ (x ^ e).left * sectionMap σ (x ^ e).right) :=
        (inv_mul_cancel_left _ _).symm
      _ = _ := congrArg (fun y => (inl σ (x ^ e).left)⁻¹ * y) (inl_mul_sectionMap σ (x ^ e))
  rw [scalarPowerLift, ← hright, hsec]
  exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (σ.inl_mem_center _)) hx

end ScalarLifts

section ScalarActions

variable {G : Type uG} [Group G] [TopologicalSpace G]

private def scalarValue (V : SmoothRep.{0, uG, uV} ℂ G) (z : G) : ℂ :=
  if h : ∃ c : ℂ, Nontrivial V ∧ ∀ v, V.representation z v = c • v then h.choose else 0

private theorem scalarValue_eq {V : SmoothRep.{0, uG, uV} ℂ G} [Nontrivial V] {z : G} {c : ℂ}
    (hc : ∀ v, V.representation z v = c • v) : scalarValue V z = c := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h : ∃ t : ℂ, Nontrivial V ∧ ∀ v, V.representation z v = t • v := ⟨c, inferInstance, hc⟩
  rw [scalarValue, dite_eq_left h]
  exact smul_left_injective ℂ hv ((h.choose_spec.2 v).symm.trans (hc v))

private theorem scalarAction_of_iso {V W : SmoothRep.{0, uG, uV} ℂ G} (f : V ≅ W)
    {z : G} {c : ℂ} (h : Nontrivial V ∧ ∀ v, V.representation z v = c • v) :
    Nontrivial W ∧ ∀ w, W.representation z w = c • w := by
  let e := SmoothRep.equivOfIso f
  let := h.1
  refine ⟨e.injective.nontrivial, fun w => ?_⟩
  obtain ⟨v, rfl⟩ := e.surjective w
  have he : e (V.representation z v) = W.representation z (e v) :=
    e.toIntertwiningMap.isIntertwining _ _ z v
  change W.representation z (e v) = c • e v
  calc
    _ = e (V.representation z v) := he.symm
    _ = _ := by rw [h.2, map_smul]

private theorem scalarValue_iso {V W : SmoothRep.{0, uG, uV} ℂ G} (f : V ≅ W) (z : G) :
    scalarValue V z = scalarValue W z := by
  by_cases h : ∃ c : ℂ, Nontrivial V ∧ ∀ v, V.representation z v = c • v
  · obtain ⟨c, hV⟩ := h
    have hW := scalarAction_of_iso f hV
    let := hV.1
    let := hW.1
    exact (scalarValue_eq hV.2).trans (scalarValue_eq hW.2).symm
  · have hW : ¬ ∃ c : ℂ, Nontrivial W ∧ ∀ w, W.representation z w = c • w := by
      rintro ⟨c, hc⟩
      exact h ⟨c, scalarAction_of_iso f.symm hc⟩
    simp [scalarValue, h, hW]

private def isoClassScalarValue (z : G) : SmoothRep.IsoClass.{0, uG, uV} ℂ G → ℂ :=
  Quotient.lift (fun V => scalarValue V z) (fun _ _ ⟨f⟩ => scalarValue_iso f z)

end ScalarActions

section Family

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A uniformizer furnishes a field unit of normalized absolute value below one. -/
theorem exists_scalar_abs_lt_one :
    ∃ a : Fˣ, LocalField.residueNormalizedAbsoluteValue F (a : F) < 1 := by
  refine ⟨Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F), ?_⟩
  change LocalField.residueNormalizedAbsoluteValue F (LocalField.uniformizer F) < 1
  rw [LocalField.residueNormalizedAbsoluteValue_uniformizer, zpow_neg_one]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast LocalField.residueCardinality_gt_one F)

variable {A : Type uA} [CommGroup A] [Countable A]
  (σ : ∀ r, CentralTwoCocycle (GeneralLinear r F) A)
  (D : ∀ r, LocalSplitData (projection (σ r))) (e : ℕ) (hexp : ∀ a : A, a ^ e = 1)

/-- The scalar at the lift of `a ^ e I` on a rank-indexed isomorphism class.
The function gives zero for classes without a nonzero carrier and a scalar action at that lift. -/
def scalarPowerClassValue (a : Fˣ) (z : Σ r : ℕ, letI := (D r).topology;
    SmoothRep.IsoClass.{0, max uF uA, uV} ℂ (σ r).Extension) : ℂ :=
  letI : TopologicalSpace (σ z.1).Extension := (D z.1).topology
  isoClassScalarValue (scalarPowerLift (σ z.1) e a) z.2

omit [Countable A] in
/-- Evaluation on a representation with the displayed scalar action. -/
theorem scalarPowerClassValue_eq (r : ℕ) (a : Fˣ) :
    letI : TopologicalSpace (σ r).Extension := (D r).topology
    ∀ (V : SmoothRep.{0, max uF uA, uV} ℂ (σ r).Extension) [Nontrivial V] (c : ℂ),
      (∀ v, V.representation (scalarPowerLift (σ r) e a) v = c • v) →
      scalarPowerClassValue σ D e a ⟨r, V.isoClass⟩ = c := by
  let : TopologicalSpace (σ r).Extension := (D r).topology
  intro V _ c hc
  change scalarValue V (scalarPowerLift (σ r) e a) = c
  exact scalarValue_eq hc

include hexp in
/-- The scalar value on an irreducible smooth representation is nonzero and acts on every vector. -/
theorem scalarPowerClassValue_acts (r : ℕ) (a : Fˣ) :
    letI : TopologicalSpace (σ r).Extension := (D r).topology
    ∀ (V : SmoothRep.{0, max uF uA, uV} ℂ (σ r).Extension), V.IsIrreducible →
      let c := scalarPowerClassValue σ D e a ⟨r, V.isoClass⟩
      c ≠ 0 ∧ ∀ v, V.representation (scalarPowerLift (σ r) e a) v = c • v := by
  let : TopologicalSpace (σ r).Extension := (D r).topology
  intro V hV c
  let := hV
  let : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (σ r).Extension)
    V.representation.asModule
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover (σ r) (D r) V hV
  let z : Subgroup.center (σ r).Extension := ⟨scalarPowerLift (σ r) e a,
    scalarPowerLift_mem_center (σ r) e hexp a⟩
  have hc : c = (χ z : ℂ) := scalarPowerClassValue_eq σ D e r a V _ (hχ z)
  refine ⟨?_, fun v => (hχ z v).trans (congrArg (fun t : ℂ => t • v) hc.symm)⟩
  rw [hc]
  exact (χ z).ne_zero

variable (ε : FaithfulCoefficientCharacter A) {r : ℕ}

include hexp in
/-- A real determinant twist multiplies the scalar by the corresponding real power
of the absolute value of the determinant of the lifted scalar. -/
theorem scalarPowerClassValue_realTwist (a : Fˣ) (s : ℝ) :
    letI : TopologicalSpace (σ r).Extension := (D r).topology
    ∀ (V : GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ r)) ε), V.obj.IsIrreducible →
      scalarPowerClassValue σ D e a ⟨r,
        ((kpRealPowerTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
          (projection_inl (σ r)) ε s).obj V).obj.isoClass⟩ =
        ((((LocalField.residueNormalizedAbsoluteValue F (a : F)) ^ (e * r)) ^ s : ℝ) : ℂ) *
          scalarPowerClassValue σ D e a ⟨r, V.obj.isoClass⟩ := by
  let : TopologicalSpace (σ r).Extension := (D r).topology
  intro V hV
  let V' := (kpRealPowerTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
    (projection_inl (σ r)) ε s).obj V
  let := hV
  let : Nontrivial V'.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (σ r).Extension)
    V.obj.representation.asModule
  obtain ⟨_, hact⟩ := scalarPowerClassValue_acts σ D e hexp r a V.obj hV
  refine scalarPowerClassValue_eq σ D e r a V'.obj _ ?_
  intro v
  let w : V.obj := v
  change (kpRealPowerCharacter (projection (σ r)) s (scalarPowerLift (σ r) e a) : ℂ) •
    V.obj.representation (scalarPowerLift (σ r) e a) w = (_ : ℂ) • w
  rw [hact w, smul_smul, coe_kpRealPowerCharacter, determinant_scalarPowerLift,
    Units.val_pow_eq_pow_val, AbsoluteValue.map_pow]

include hexp in
/-- Weakly equivalent irreducibles have identical scalar values on the small centre. -/
theorem scalarPowerClassValue_eq_of_weakEquivalence (he : (e : F) ≠ 0) (a : Fˣ) :
    letI : TopologicalSpace (σ r).Extension := (D r).topology
    ∀ (V W : GenuineSmoothRep.{uA, max uF uA, uV} (inl (σ r)) ε), V.obj.IsIrreducible →
      IsKPWeaklyEquivalent (inl (σ r)) (projection (σ r)) (D r).continuous_projection
        (projection_inl (σ r)) e he ε V W →
      scalarPowerClassValue σ D e a ⟨r, V.obj.isoClass⟩ =
        scalarPowerClassValue σ D e a ⟨r, W.obj.isoClass⟩ := by
  let : TopologicalSpace (σ r).Extension := (D r).topology
  intro V W hV h
  obtain ⟨χ, hχ, ⟨iso⟩⟩ := h
  let V' := (kpDeterminantTwist (inl (σ r)) (projection (σ r)) (D r).continuous_projection
    (projection_inl (σ r)) e he ε χ hχ).obj V
  have hclass : V'.obj.isoClass = W.obj.isoClass :=
    (SmoothRep.isoClass_eq_iff _ _).mpr ⟨(ObjectProperty.ι _).mapIso iso⟩
  rw [← hclass]
  symm
  let := hV
  let : Nontrivial V'.obj := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (σ r).Extension)
    V.obj.representation.asModule
  obtain ⟨_, hact⟩ := scalarPowerClassValue_acts σ D e hexp r a V.obj hV
  refine scalarPowerClassValue_eq σ D e r a V'.obj _ ?_
  have htriv : kpDeterminantCharacter (projection (σ r)) χ (scalarPowerLift (σ r) e a) = 1 := by
    change χ (determinant (projection (σ r) (scalarPowerLift (σ r) e a))) = 1
    rw [determinant_scalarPowerLift, pow_mul, map_pow, map_pow, hχ, one_pow]
  intro v
  let w : V.obj := v
  change (kpDeterminantCharacter (projection (σ r)) χ (scalarPowerLift (σ r) e a) : ℂ) •
    V.obj.representation (scalarPowerLift (σ r) e a) w = (_ : ℂ) • w
  rw [htriv, Units.val_one, one_smul, hact w]

end Family

end Langlands.KazhdanPatterson
