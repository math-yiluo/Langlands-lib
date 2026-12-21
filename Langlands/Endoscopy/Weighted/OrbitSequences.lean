import Langlands.Endoscopy.Weighted.TorusPullback
import Langlands.Endoscopy.Weighted.RootOrbitNorm

/-! # Norm and quotient sequences on symmetric orbits -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted

/-- Take the exact sequences on geometric points coordinatewise. -/
def TorusSequence.pi {Γ ι : Type*} [Group Γ] {A P T : ι → Type*}
    [∀ i, CommGroup (A i)] [∀ i, CommGroup (P i)] [∀ i, CommGroup (T i)]
    [∀ i, MulDistribMulAction Γ (A i)] [∀ i, MulDistribMulAction Γ (P i)]
    [∀ i, MulDistribMulAction Γ (T i)] (S : ∀ i, TorusSequence Γ (A i) (P i) (T i)) :
    TorusSequence Γ (∀ i, A i) (∀ i, P i) (∀ i, T i) where
  inc := { toFun a i := (S i).inc (a i)
           map_one' := funext fun i => map_one (S i).inc
           map_mul' a b := funext fun i => map_mul (S i).inc (a i) (b i) }
  inj _ _ h := funext fun i => (S i).inj (congrFun h i)
  proj := { toFun a i := (S i).proj (a i)
            map_one' := funext fun i => map_one (S i).proj
            map_mul' a b := funext fun i => map_mul (S i).proj (a i) (b i) }
  kernel x := by
    constructor
    · intro h
      have he (i : ι) := ((S i).kernel (x i)).mp (congrFun h i)
      exact ⟨fun i => (he i).choose, funext fun i => (he i).choose_spec⟩
    · rintro ⟨a, ha⟩
      exact funext fun i => ((S i).kernel _).mpr ⟨a i, congrFun ha i⟩
  lift := { toFun a i := (S i).lift (a i)
            map_one' := funext fun i => map_one (S i).lift
            map_mul' a b := funext fun i => map_mul (S i).lift (a i) (b i) }
  section_eq a := funext fun i => (S i).section_eq (a i)
  eq_inc σ a := funext fun i => (S i).eq_inc σ (a i)
  eq_proj σ a := funext fun i => (S i).eq_proj σ (a i)

namespace RootOrbitUnits
variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  (τ : Gal(L/F)) (hτ : Function.Involutive τ) (g : Gauge τ Ω)

local notation "P" => RootOrbitUnits F L Ω

/-- Keep the positive coordinates and set the negative ones to one. -/
def positivePart : P →* P where
  toFun x := coord.symm fun i => if i ∈ g.pos then coord x i else 1
  map_one' := by apply ext; intro i; simp
  map_mul' x y := by apply ext; intro i; simp; split <;> simp

theorem coord_positivePart (x : P) (i : L →ₐ[F] Ω) :
    coord (positivePart τ g x) i = if i ∈ g.pos then coord x i else 1 := rfl

/-- Quotient of a coordinate by the opposite coordinate. -/
def pairQuotient : P →* normOne τ Ω where
  toFun x := ⟨x / opposite τ x, by
    change opposite τ (x / opposite τ x) * (x / opposite τ x) = 1
    rw [map_div, opposite_twice τ hτ, div_mul_div_cancel, div_self']⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_div_mul_comm])

theorem opposite_positivePart (x : P) (i : L →ₐ[F] Ω) :
    coord (opposite τ (positivePart τ g x)) i =
      if i ∈ g.pos then 1 else coord (opposite τ x) i := by
  change coord (positivePart τ g x) (i.comp τ.toAlgHom) = _
  rw [coord_positivePart, g.flip]
  by_cases hi : i ∈ g.pos
  · simp [hi]
  · rw [ite_eq_left hi, ite_eq_right hi]
    rfl

theorem norm_section (a : pairs τ Ω) :
    pairNorm τ hτ (positivePart τ g a.val) = a := by
  apply Subtype.ext
  apply coord.injective
  funext i
  change coord (positivePart τ g a.val * opposite τ (positivePart τ g a.val)) i = _
  rw [map_mul, Pi.mul_apply, coord_positivePart, opposite_positivePart,
    show opposite τ a.val = a.val from a.property]
  split <;> simp

theorem quotient_section (t : normOne τ Ω) :
    pairQuotient τ hτ (positivePart τ g t.val) = t := by
  apply Subtype.ext
  apply coord.injective
  funext i
  change coord (positivePart τ g t.val / opposite τ (positivePart τ g t.val)) i = _
  have he : opposite τ t.val = t.val⁻¹ := eq_inv_of_mul_eq_one_left t.property
  rw [map_div, Pi.div_apply, coord_positivePart, opposite_positivePart, he, map_inv, Pi.inv_apply]
  split <;> simp

def normSequence : TorusSequence Gal(Ω/F) (normOne τ Ω) P (pairs τ Ω) where
  inc := (normOne τ Ω).subtype
  inj := Subtype.val_injective
  proj := pairNorm τ hτ
  kernel x := by
    constructor
    · intro h
      have he : x * opposite τ x = 1 := congrArg Subtype.val h
      exact ⟨⟨x, (mul_comm _ _).trans he⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact Subtype.ext ((mul_comm _ _).trans t.property)
  lift := (positivePart τ g).comp (pairs τ Ω).subtype
  section_eq := norm_section τ hτ g
  eq_inc _ _ := rfl
  eq_proj σ x := Subtype.ext (smul_mul' σ x (opposite τ x)).symm

def quotientSequence : TorusSequence Gal(Ω/F) (pairs τ Ω) P (normOne τ Ω) where
  inc := (pairs τ Ω).subtype
  inj := Subtype.val_injective
  proj := pairQuotient τ hτ
  kernel x := by
    constructor
    · intro h
      have he : x / opposite τ x = 1 := congrArg Subtype.val h
      exact ⟨⟨x, (div_eq_one.mp he).symm⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (div_eq_one.mpr (Eq.symm a.property))
  lift := (positivePart τ g).comp (normOne τ Ω).subtype
  section_eq := quotient_section τ hτ g
  eq_inc _ _ := rfl
  eq_proj σ x := Subtype.ext (smul_div' σ x (opposite τ x)).symm

theorem norm_defect (σ : Gal(Ω/F)) (a : pairs τ Ω) (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    coord ((normSequence τ hτ g).defect σ a).val i =
      if σ.symm.toAlgHom.comp i ∈ g.pos then 1 else (coord (σ • a.val) i)⁻¹ := by
  have he : ((normSequence τ hτ g).defect σ a).val =
      σ • positivePart τ g a.val / positivePart τ g (σ • a.val) :=
    (normSequence τ hτ g).inc_defect σ a
  rw [he, map_div, Pi.div_apply, coord_positivePart, ite_eq_left hi]
  change Units.map σ.toMonoidHom (coord (positivePart τ g a.val) (σ.symm.toAlgHom.comp i)) /
    Units.map σ.toMonoidHom (coord a.val (σ.symm.toAlgHom.comp i)) = _
  rw [coord_positivePart]
  split
  · exact div_self' _
  · rw [map_one, one_div]
    rfl

theorem lifted_defect (σ : Gal(Ω/F)) {x : P} {t : normOne τ Ω}
    (h : (quotientSequence τ hτ g).proj x = t) (hx : σ • x = x)
    (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    coord ((normSequence τ hτ g).defect σ ((quotientSequence τ hτ g).coordinate h)).val i =
      if σ.symm.toAlgHom.comp i ∈ g.pos then 1 else (coord x i)⁻¹ := by
  rw [norm_defect τ hτ g σ _ i hi]
  split
  · rfl
  rename_i hn
  let a := (quotientSequence τ hτ g).coordinate h
  have he : a.val * positivePart τ g t.val = x := (quotientSequence τ hτ g).coordinate_eq h
  have hc := congrArg (fun b => coord b (σ.symm.toAlgHom.comp i)) he
  simp only [map_mul, Pi.mul_apply, coord_positivePart, ite_eq_right hn, mul_one] at hc
  change (Units.map σ.toMonoidHom (coord a.val (σ.symm.toAlgHom.comp i)))⁻¹ = _
  rw [hc]
  exact congrArg (fun y => (coord y i)⁻¹) hx

end RootOrbitUnits
end Langlands.Endoscopy.Weighted
