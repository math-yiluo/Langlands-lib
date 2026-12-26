import Langlands.Endoscopy.Rigid.Global.PlaceSystem
import Langlands.Endoscopy.Rigid.Global.PlaceRatios

/-! # Cocharacter systems over the Galois sets of places

The finite levels and the absolute orbits attached to a choice of lifts
in Kaletha, *Global rigid inner forms*, §3.7.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois CocharacterData

universe u t

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))
  {Y : Type t} [AddCommGroup Y]

local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The absolute Galois orbits, one for each finite or infinite place. -/
def AbsolutePlaces := Σ v : Place F, Γ ⧸ (decomp ι v).toMonoidHom.range

instance : MulAction Γ (AbsolutePlaces ι) where
  smul σ x := ⟨x.1, σ • x.2⟩
  one_smul x := by
    change (⟨x.1, (1 : Γ) • x.2⟩ : AbsolutePlaces ι) = x
    rw [one_smul]
    rfl
  mul_smul σ τ x := by
    change (⟨x.1, (σ * τ) • x.2⟩ : AbsolutePlaces ι) = ⟨x.1, σ • τ • x.2⟩
    rw [mul_smul]

/-- The distinguished absolute place is the identity coset of the
corresponding decomposition group. -/
def absoluteSystem : PlaceSystem Γ (Place F) (AbsolutePlaces ι) where
  base := Sigma.fst
  dot v := ⟨v, QuotientGroup.mk (1 : Γ)⟩
  base_dot _ := rfl
  base_smul _ _ := rfl
  transitive x := by
    rcases x with ⟨v, w⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective w
    refine ⟨σ, ?_⟩
    change (⟨v, QuotientGroup.mk (σ * 1)⟩ : AbsolutePlaces ι) = ⟨v, QuotientGroup.mk σ⟩
    rw [mul_one]

theorem absoluteSystem_stabilizer (v : Place F) (σ : Γ) :
    σ • (absoluteSystem ι).dot v = (absoluteSystem ι).dot v ↔
      σ ∈ (decomp ι v).toMonoidHom.range := by
  let H := (decomp ι v).toMonoidHom.range
  let w : Γ ⧸ H := QuotientGroup.mk 1
  rw [← show MulAction.stabilizer Γ w = (decomp ι v).toMonoidHom.range from
    MulAction.stabilizer_quotient H, MulAction.mem_stabilizer_iff]
  change (⟨v, σ • w⟩ : Σ t : Place F, Γ ⧸ (decomp ι t).toMonoidHom.range) = ⟨v, w⟩ ↔ _
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]

namespace Index

variable (i : Index F)

/-- Pull back the translation action on the finite coset sets. -/
instance placesAction : MulAction Γ (i.PlacesAbove ι) where
  smul σ x := i.shift ι (i.quotient σ) x
  one_smul x := by
    change i.shift ι (i.quotient 1) x = x
    rw [map_one, shift_one]
  mul_smul σ τ x := by
    change i.shift ι (i.quotient (σ * τ)) x = i.shift ι (i.quotient σ) (i.shift ι (i.quotient τ) x)
    rw [map_mul, shift_mul]

/-- The finite system with positions in `S_E` and the specified lifts. -/
def placeSystem : PlaceSystem Γ (↥i.places) (i.PlacesAbove ι) where
  base := Sigma.fst
  dot v := ⟨v, i.liftPlace ι v.val⟩
  base_dot _ := rfl
  base_smul _ _ := rfl
  transitive x := by
    rcases x with ⟨v, w⟩
    obtain ⟨q, rfl⟩ := QuotientGroup.mk_surjective w
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨σ, ?_⟩
    change (⟨v, QuotientGroup.mk (i.quotient σ * 1)⟩ : i.PlacesAbove ι) =
      ⟨v, QuotientGroup.mk (i.quotient σ)⟩
    rw [mul_one]

theorem placeSystem_stabilizer (v : ↥i.places) (σ : Γ) :
    σ • (i.placeSystem ι).dot v = (i.placeSystem ι).dot v ↔
      i.quotient σ ∈ (i.incl ι v.val).range := by
  rw [← i.stabilizer_liftPlace ι v.val, MulAction.mem_stabilizer_iff]
  change (⟨v, i.quotient σ • i.liftPlace ι v.val⟩ : i.PlacesAbove ι) =
    ⟨v, i.liftPlace ι v.val⟩ ↔ _
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]

theorem placeSystem_decomp (v : ↥i.places) (σ : Gal(AlgebraicClosure (Completion v.val)/Completion v.val)) :
    decomp ι v.val σ • (i.placeSystem ι).dot v = (i.placeSystem ι).dot v :=
  (i.placeSystem_stabilizer ι v _).mpr ⟨QuotientGroup.mk σ, rfl⟩

variable {ι i} {j : Index F} (coeff : CocharacterData Gal(AlgebraicClosure F/F) Y)

theorem relations_eq (hi : i.Admissible ι) :
    coeff.relations (i.PlacesAbove ι) = coeff.augmentation (i.PlacesAbove ι) := by
  apply coeff.relations_eq_augmentation
  intro σ
  obtain ⟨v, hv, h⟩ := hi.2.2.2.2.2.2 (i.quotient σ)
  exact ⟨(i.placeSystem ι).dot ⟨v, hv⟩, (i.placeSystem_stabilizer ι _ _).mpr h⟩

variable (i) in
/-- The coefficient action factors through the finite Galois group. -/
def Splits : Prop := ∀ σ τ : Γ, i.quotient σ = i.quotient τ → coeff.act σ = coeff.act τ

variable {coeff}

omit [NumberField F] in
theorem Splits.mono (h : i.Splits coeff) (hij : i ≤ j) : j.Splits coeff :=
  fun σ τ he => h σ τ (congrArg (quotMap hij.1) he)

variable (ι) in
theorem Splits.stabilizer (h : i.Splits coeff) (v : ↥i.places) (σ : Γ)
    (hσ : σ • (i.placeSystem ι).dot v = (i.placeSystem ι).dot v) :
    ∃ τ : Gal(AlgebraicClosure (Completion v.val)/Completion v.val),
      coeff.act (decomp ι v.val τ) = coeff.act σ := by
  obtain ⟨q, he⟩ := (i.placeSystem_stabilizer ι v σ).mp hσ
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨τ, h _ _ he⟩

/-- The inclusion on base places. -/
def baseIncl (hij : i ≤ j) (v : ↥i.places) : ↥j.places := ⟨v.val, hij.2 v.property⟩

omit [NumberField F] in
theorem baseIncl_injective (hij : i ≤ j) : Function.Injective (baseIncl hij) :=
  fun _ _ h => Subtype.ext (congrArg (fun w : ↥j.places => w.val) h)

variable (ι)

theorem Splits.compatible (h : i.Splits coeff) (hij : i ≤ j) :
    (i.placeSystem ι).Compatible (j.placeSystem ι) coeff (baseIncl hij) := by
  intro v σ hσ
  obtain ⟨τ, he⟩ := h.stabilizer ι v σ hσ
  exact ⟨decomp ι v.val τ, j.placeSystem_decomp ι (baseIncl hij v) τ, he⟩

theorem Splits.absolute (h : i.Splits coeff) :
    (i.placeSystem ι).Compatible (absoluteSystem ι) coeff Subtype.val := by
  intro v σ hσ
  obtain ⟨τ, he⟩ := h.stabilizer ι v σ hσ
  exact ⟨decomp ι v.val τ, (absoluteSystem_stabilizer ι v.val _).mpr ⟨τ, rfl⟩, he⟩

/-- Direct image from one splitting level to a finer level. -/
def transition (h : i.Splits coeff) (hij : i ≤ j) :
    coeff.plus (i.placeSystem ι).chosen →ₗ[ℤ] coeff.plus (j.placeSystem ι).chosen :=
  (h.compatible ι hij).isLift.transition

theorem transition_comp {k : Index F} (h : i.Splits coeff) (hij : i ≤ j) (hjk : j ≤ k)
    (hik : i ≤ k) :
    (transition ι (h.mono hij) hjk).comp (transition ι h hij) =
      transition ι h hik := by
  unfold transition
  rw [PlaceSystem.IsLift.transition_comp]
  exact PlaceSystem.IsLift.transition_eq _ _

/-- Direct image from a splitting level to the absolute orbits. -/
def toAbsolute (h : i.Splits coeff) :
    coeff.plus (i.placeSystem ι).chosen →ₗ[ℤ] coeff.plus (absoluteSystem ι).chosen :=
  (h.absolute ι).isLift.transition

theorem toAbsolute_transition (h : i.Splits coeff) (hij : i ≤ j) :
    (toAbsolute ι (h.mono hij)).comp (transition ι h hij) = toAbsolute ι h := by
  unfold toAbsolute transition
  rw [PlaceSystem.IsLift.transition_comp]
  exact PlaceSystem.IsLift.transition_eq _ _

end Index

end Langlands.Endoscopy.Rigid.Global
