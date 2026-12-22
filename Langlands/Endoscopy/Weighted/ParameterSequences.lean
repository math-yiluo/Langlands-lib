import Langlands.Endoscopy.Weighted.RootParameter
import Langlands.Endoscopy.Weighted.OrbitSequences
import Langlands.Endoscopy.Weighted.TorusPushout

/-! # Weil modules of parameters on pairs of opposite roots -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootParameter

variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  {W : Type*} [Group W] {p : W →* Gal(Ω/F)}
  (τ : Gal(L/F)) (hτ : Function.Involutive τ)

local notation "P" => RootParameter p L

/-- Precomposition with the sign automorphism on the root field. -/
def opposite : P →* P where
  toFun x := axis.symm (fun i => axis x (i.comp τ.toAlgHom))
  map_one' := rfl
  map_mul' _ _ := rfl

include hτ in
theorem opposite_twice (x : P) : opposite τ (opposite τ x) = x := by
  apply ext
  intro i
  change axis x ((i.comp τ.toAlgHom).comp τ.toAlgHom) = _
  rw [show (i.comp τ.toAlgHom).comp τ.toAlgHom = i from AlgHom.ext fun y => congrArg i (hτ y)]

theorem opposite_smul (σ : W) (x : P) :
    opposite τ (σ • x) = σ • opposite τ x := rfl

/-- Units on unordered pairs of opposite embeddings. -/
def pairs (p : W →* Gal(Ω/F)) : Subgroup (RootParameter p L) where
  carrier := {x | opposite τ x = x}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := (map_mul (opposite τ) x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' {x} hx := (map_inv (opposite τ) x).trans (congrArg Inv.inv hx)

/-- Units whose two entries on each pair are reciprocal. -/
def normOne (p : W →* Gal(Ω/F)) : Subgroup (RootParameter p L) where
  carrier := {x | opposite τ x * x = 1}
  one_mem' := by simp
  mul_mem' {x y} hx hy := by
    change opposite τ x * x = 1 at hx
    change opposite τ y * y = 1 at hy
    change opposite τ (x * y) * (x * y) = 1
    rw [map_mul, mul_mul_mul_comm, hx, hy, one_mul]
  inv_mem' {x} hx := by
    change opposite τ x * x = 1 at hx
    change opposite τ x⁻¹ * x⁻¹ = 1
    rw [map_inv, ← mul_inv, hx, inv_one]

instance : MulDistribMulAction W (pairs τ p) where
  smul σ x := ⟨σ • x.val, (opposite_smul τ _ _).trans (congrArg (σ • ·) x.property)⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ ρ x := Subtype.ext (mul_smul σ ρ x.val)
  smul_one σ := Subtype.ext (show σ • (1 : P) = 1 from smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

instance : MulDistribMulAction W (normOne τ p) where
  smul σ x := ⟨σ • x.val, by
    change opposite τ (σ • x.val) * σ • x.val = 1
    rw [opposite_smul, ← smul_mul', show opposite τ x.val * x.val = 1 from x.property, smul_one]⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ ρ x := Subtype.ext (mul_smul σ ρ x.val)
  smul_one σ := Subtype.ext (show σ • (1 : P) = 1 from smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

/-- Product of the two coordinates in each unordered pair. -/
def pairNorm : P →* pairs τ p where
  toFun x := ⟨x * opposite τ x, by
    change opposite τ (x * opposite τ x) = _
    rw [map_mul, opposite_twice τ hτ, mul_comm]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_mul_mul_comm])


variable (g : RootOrbitUnits.Gauge τ Ω)

/-- Keep the negative coordinates and set the positive ones to one. -/
def negativePart : P →* P where
  toFun x := axis.symm fun i => if i ∈ g.pos then 1 else axis x i
  map_one' := by apply ext; intro i; simp
  map_mul' x y := by apply ext; intro i; simp; split <;> simp

theorem axis_negativePart (x : P) (i : L →ₐ[F] Ω) :
    axis (negativePart τ g x) i = if i ∈ g.pos then 1 else axis x i := rfl

/-- Quotient of a coordinate by the opposite coordinate. -/
def pairQuotient : P →* normOne τ p where
  toFun x := ⟨x / opposite τ x, by
    change opposite τ (x / opposite τ x) * (x / opposite τ x) = 1
    rw [map_div, opposite_twice τ hτ, div_mul_div_cancel, div_self']⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_div_mul_comm])

theorem opposite_negativePart (x : P) (i : L →ₐ[F] Ω) :
    axis (opposite τ (negativePart τ g x)) i =
      if i ∈ g.pos then axis (opposite τ x) i else 1 := by
  change axis (negativePart τ g x) (i.comp τ.toAlgHom) = _
  rw [axis_negativePart, g.flip]
  by_cases hi : i ∈ g.pos
  · rw [ite_eq_right (not_not.mpr hi), ite_eq_left hi]
    rfl
  · simp [hi]

theorem norm_section (a : pairs τ p) :
    pairNorm τ hτ (negativePart τ g a.val) = a := by
  apply Subtype.ext
  apply axis.injective
  funext i
  change axis (negativePart τ g a.val * opposite τ (negativePart τ g a.val)) i = _
  rw [map_mul, Pi.mul_apply, axis_negativePart, opposite_negativePart,
    show opposite τ a.val = a.val from a.property]
  split <;> simp

theorem quotient_section (t : normOne τ p) :
    pairQuotient τ hτ (negativePart τ g t.val) = t := by
  apply Subtype.ext
  apply axis.injective
  funext i
  change axis (negativePart τ g t.val / opposite τ (negativePart τ g t.val)) i = _
  have he : opposite τ t.val = t.val⁻¹ := eq_inv_of_mul_eq_one_left t.property
  rw [map_div, Pi.div_apply, axis_negativePart, opposite_negativePart, he, map_inv, Pi.inv_apply]
  split <;> simp

def normSequence (p : W →* Gal(Ω/F)) : TorusSequence W (normOne τ p) (RootParameter p L) (pairs τ p) where
  inc := (normOne τ p).subtype
  inj := Subtype.val_injective
  proj := pairNorm τ hτ
  kernel x := by
    constructor
    · intro h
      have he : x * opposite τ x = 1 := congrArg Subtype.val h
      exact ⟨⟨x, (mul_comm _ _).trans he⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact Subtype.ext ((mul_comm _ _).trans t.property)
  lift := (negativePart τ g).comp (pairs τ p).subtype
  section_eq := norm_section τ hτ g
  eq_inc _ _ := rfl
  eq_proj σ x := Subtype.ext (smul_mul' σ x (opposite τ x)).symm

def quotientSequence (p : W →* Gal(Ω/F)) : TorusSequence W (pairs τ p) (RootParameter p L) (normOne τ p) where
  inc := (pairs τ p).subtype
  inj := Subtype.val_injective
  proj := pairQuotient τ hτ
  kernel x := by
    constructor
    · intro h
      have he : x / opposite τ x = 1 := congrArg Subtype.val h
      exact ⟨⟨x, (div_eq_one.mp he).symm⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact Subtype.ext (div_eq_one.mpr (Eq.symm a.property))
  lift := (negativePart τ g).comp (normOne τ p).subtype
  section_eq := quotient_section τ hτ g
  eq_inc _ _ := rfl
  eq_proj σ x := Subtype.ext (smul_div' σ x (opposite τ x)).symm


theorem pairs_ext {x y : pairs τ p} (h : ∀ i ∈ g.pos, axis x.val i = axis y.val i) : x = y := by
  apply Subtype.ext
  apply ext
  intro i
  by_cases hi : i ∈ g.pos
  · exact h i hi
  · have he := h _ ((g.flip i).mpr hi)
    change axis (opposite τ x.val) i = axis (opposite τ y.val) i at he
    rwa [show opposite τ x.val = x.val from x.property, show opposite τ y.val = y.val from y.property] at he

theorem norm_retract (x : P) (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    axis ((normSequence τ hτ g p).retract x).val i = axis x i := by
  have he := (normSequence τ hτ g p).inc_retract x
  change ((normSequence τ hτ g p).retract x).val = x / negativePart τ g (pairNorm τ hτ x).val at he
  rw [he, map_div, Pi.div_apply, axis_negativePart, ite_eq_left hi, div_one]

theorem norm_defect (w : W) (a : pairs τ p) (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    axis ((normSequence τ hτ g p).defect w a).val i =
      if back p w i ∈ g.pos then 1 else axis a.val (back p w i) := by
  have he : ((normSequence τ hτ g p).defect w a).val =
      w • negativePart τ g a.val / negativePart τ g (w • a.val) :=
    (normSequence τ hτ g p).inc_defect w a
  rw [he, map_div, Pi.div_apply, axis_smul, axis_negativePart, axis_negativePart, ite_eq_left hi, div_one]

theorem quotient_defect (w : W) (t : normOne τ p) (i : L →ₐ[F] Ω) (hi : i ∈ g.pos) :
    axis ((quotientSequence τ hτ g p).defect w t).val i =
      if back p w i ∈ g.pos then 1 else axis t.val (back p w i) := by
  have he : ((quotientSequence τ hτ g p).defect w t).val =
      w • negativePart τ g t.val / negativePart τ g (w • t.val) :=
    (quotientSequence τ hτ g p).inc_defect w t
  rw [he, map_div, Pi.div_apply, axis_smul, axis_negativePart, axis_negativePart, ite_eq_left hi, div_one]

end Langlands.Endoscopy.Weighted.RootParameter
