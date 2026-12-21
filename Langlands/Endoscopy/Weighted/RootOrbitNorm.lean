import Langlands.Endoscopy.Weighted.RootOrbitHilbert

/-! # Norm sequence and sign changes in the orbit of a symmetric root -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted.RootOrbitUnits
open RootCharacter Principal

variable {F L Ω : Type} [Field F] [NormedField L] [Field Ω] [Algebra F L] [Algebra F Ω]
  (τ : Gal(L/F)) (hτ : Function.Involutive τ)

/-- Precomposition with the sign automorphism on the root field. -/
def opposite : RootOrbitUnits F L Ω →* RootOrbitUnits F L Ω where
  toFun x := coord.symm (fun i => coord x (i.comp τ.toAlgHom))
  map_one' := rfl
  map_mul' _ _ := rfl

include hτ in
theorem opposite_twice (x : RootOrbitUnits F L Ω) : opposite τ (opposite τ x) = x := by
  apply ext
  intro i
  change (coord x ((i.comp τ.toAlgHom).comp τ.toAlgHom) : Ω) = _
  rw [show (i.comp τ.toAlgHom).comp τ.toAlgHom = i from AlgHom.ext fun y => congrArg i (hτ y)]

theorem opposite_smul (σ : Gal(Ω/F)) (x : RootOrbitUnits F L Ω) :
    opposite τ (σ • x) = σ • opposite τ x := rfl

theorem opposite_diagonal (x : Lˣ) :
    opposite τ (diagonal F Ω x) = diagonal F Ω (Units.map τ.toMonoidHom x) := rfl

/-- Units on unordered pairs of opposite embeddings. -/
def pairs (Ω : Type) [Field Ω] [Algebra F Ω] : Subgroup (RootOrbitUnits F L Ω) where
  carrier := {x | opposite τ x = x}
  one_mem' := map_one _
  mul_mem' {x y} hx hy := (map_mul (opposite τ) x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' {x} hx := (map_inv (opposite τ) x).trans (congrArg Inv.inv hx)

/-- Units whose two entries on each pair are reciprocal. -/
def normOne (Ω : Type) [Field Ω] [Algebra F Ω] : Subgroup (RootOrbitUnits F L Ω) where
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

instance : MulDistribMulAction Gal(Ω/F) (pairs τ Ω) where
  smul σ x := ⟨σ • x.val, (opposite_smul τ _ _).trans (congrArg (σ • ·) x.property)⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ ρ x := Subtype.ext (mul_smul σ ρ x.val)
  smul_one σ := Subtype.ext (show σ • (1 : RootOrbitUnits F L Ω) = 1 from smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

instance : MulDistribMulAction Gal(Ω/F) (normOne τ Ω) where
  smul σ x := ⟨σ • x.val, by
    change opposite τ (σ • x.val) * σ • x.val = 1
    rw [opposite_smul, ← smul_mul', show opposite τ x.val * x.val = 1 from x.property, smul_one]⟩
  one_smul x := Subtype.ext (one_smul _ x.val)
  mul_smul σ ρ x := Subtype.ext (mul_smul σ ρ x.val)
  smul_one σ := Subtype.ext (show σ • (1 : RootOrbitUnits F L Ω) = 1 from smul_one σ)
  smul_mul σ x y := Subtype.ext (smul_mul' σ x.val y.val)

/-- Product of the two coordinates in each unordered pair. -/
def pairNorm : RootOrbitUnits F L Ω →* pairs τ Ω where
  toFun x := ⟨x * opposite τ x, by
    change opposite τ (x * opposite τ x) = _
    rw [map_mul, opposite_twice τ hτ, mul_comm]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp [mul_mul_mul_comm])

/-- The embedding of the fixed units in the paired coordinates. -/
def onPairs : fixedUnits τ.toRingEquiv →* pairs τ Ω where
  toFun x := ⟨diagonal F Ω x.val, by
    change opposite τ _ = _
    rw [opposite_diagonal, show Units.map τ.toMonoidHom x.val = x.val from Units.ext x.property]⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

theorem pairNorm_diagonal (x : Lˣ) : pairNorm τ hτ (diagonal F Ω x) =
    onPairs τ (Ω := Ω) (relativeNorm τ.toRingEquiv hτ x) := by
  apply Subtype.ext
  change diagonal F Ω x * opposite τ (diagonal F Ω x) = diagonal F Ω (x * Units.map τ.toMonoidHom x)
  rw [opposite_diagonal, map_mul]

/-- Choice of one positive embedding from each pair of opposite roots. -/
structure Gauge (Ω : Type) [Field Ω] [Algebra F Ω] where
  pos : Set (L →ₐ[F] Ω)
  flip : ∀ i, i.comp τ.toAlgHom ∈ pos ↔ i ∉ pos

/-- Existence of a gauge requires only that the sign automorphism is nontrivial. -/
def someGauge (Ω : Type) [Field Ω] [Algebra F Ω] (hn : τ ≠ 1) : Gauge τ Ω where
  pos := {i | WellOrderingRel i (i.comp τ.toAlgHom)}
  flip i := by
    simp only [Set.mem_ofPred_eq, show (i.comp τ.toAlgHom).comp τ.toAlgHom = i from
      AlgHom.ext fun y => congrArg i (hτ y)]
    refine ⟨fun h => asymm_of _ h, fun h => ?_⟩
    rcases trichotomous_of WellOrderingRel i (i.comp τ.toAlgHom) with h' | he | h'
    · exact (h h').elim
    · apply (hn _).elim
      exact AlgEquiv.ext fun x => i.injective (congrArg (fun j : L →ₐ[F] Ω => j x) he.symm)
    · exact h'

variable (g : Gauge τ Ω)

/-- Lift a fixed unit to the positive coordinates only. -/
def positiveLift (x : fixedUnits τ.toRingEquiv) : RootOrbitUnits F L Ω :=
  coord.symm fun i => if i ∈ g.pos then coord (diagonal F Ω x.val) i else 1

theorem norm_positiveLift (x : fixedUnits τ.toRingEquiv) :
    pairNorm τ hτ (positiveLift τ g x) = onPairs τ x := by
  apply Subtype.ext
  apply ext
  intro i
  have he : coord (diagonal F Ω x.val) (i.comp τ.toAlgHom) = coord (diagonal F Ω x.val) i :=
    Units.ext (congrArg i (show τ x.val = x.val from x.property))
  change (coord (positiveLift τ g x) i * coord (positiveLift τ g x) (i.comp τ.toAlgHom) : Ωˣ).val =
    (coord (diagonal F Ω x.val) i : Ω)
  simp only [positiveLift, MulEquiv.apply_symm_apply, he, g.flip]
  split <;> simp_all

variable [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois L Ω] [Normal F Ω]

theorem exists_onPairs (x : pairs τ Ω) (h : ∀ σ : Gal(Ω/F), σ • x = x) :
    ∃ y, onPairs τ y = x := by
  obtain ⟨y, hy⟩ := exists_diagonal x.val (fun σ => congrArg Subtype.val (h σ))
  have he : opposite τ (diagonal F Ω y) = diagonal F Ω y := by rw [hy]; exact x.property
  rw [opposite_diagonal] at he
  exact ⟨⟨y, congrArg Units.val (diagonal_injective he)⟩, Subtype.ext hy⟩

theorem mem_norm_iff (x : fixedUnits τ.toRingEquiv) :
    x ∈ (relativeNorm τ.toRingEquiv hτ).range ↔
      ∃ b : RootOrbitUnits F L Ω, (∀ σ : Gal(Ω/F), σ • b = b) ∧ pairNorm τ hτ b = onPairs τ x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, smul_diagonal y, pairNorm_diagonal τ hτ y⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨y, rfl⟩ := exists_diagonal b hb
    rw [pairNorm_diagonal] at h
    exact ⟨y, Subtype.ext (diagonal_injective (congrArg Subtype.val h))⟩

variable [FiniteDimensional F L]

/-- Geometric norm sequence for a symmetric orbit, with a chosen positive half. -/
def sequence : RootNormSequence Gal(Ω/F) (normOne τ Ω) (RootOrbitUnits F L Ω) (pairs τ Ω)
    τ.toRingEquiv hτ where
  inc := (normOne τ Ω).subtype
  norm := pairNorm τ hτ
  injective := Subtype.val_injective
  equivariant _ _ := rfl
  natural σ x := Subtype.ext (smul_mul' σ x (opposite τ x)).symm
  exactness b := by
    rw [Subgroup.range_subtype, Subtype.ext_iff]
    change b * opposite τ b = 1 ↔ opposite τ b * b = 1
    rw [mul_comm]
  lc := action_lc
  rational := onPairs τ
  fixed x σ := Subtype.ext (smul_diagonal x.val σ)
  onto := exists_onPairs τ
  lift := positiveLift τ g
  norm_lift := norm_positiveLift τ hτ g
  rational_norm := mem_norm_iff τ hτ

/-- At a positive embedding the connecting class of the inverse unit has
exactly the inversion-set coordinate of the unit. -/
theorem delta_positive (x : fixedUnits τ.toRingEquiv) (σ : Gal(Ω/F)) (i : L →ₐ[F] Ω)
    (hi : i ∈ g.pos) :
    coord (((sequence τ hτ g).delta x⁻¹).val σ).val i =
      if σ.symm.toAlgHom.comp i ∈ g.pos then 1 else Units.map i.toMonoidHom x.val := by
  have hc : (((sequence τ hτ g).delta x⁻¹).val σ).val =
      (positiveLift τ g x⁻¹)⁻¹ * σ • positiveLift τ g x⁻¹ := (sequence τ hτ g).inc_delta _ _
  have he : coord (σ • positiveLift τ g x⁻¹) i =
      Units.map σ.toMonoidHom (coord (positiveLift τ g x⁻¹) (σ.symm.toAlgHom.comp i)) := rfl
  have hd : Units.map σ.toMonoidHom (coord (diagonal F Ω (x⁻¹).val) (σ.symm.toAlgHom.comp i)) =
      coord (diagonal F Ω (x⁻¹).val) i := Units.ext (σ.apply_symm_apply _)
  rw [hc, map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, he]
  simp only [positiveLift, MulEquiv.apply_symm_apply, ite_eq_left hi]
  split
  · rw [hd, inv_mul_cancel]
  · rw [map_one, mul_one, Subgroup.coe_inv, map_inv, map_inv, Pi.inv_apply, inv_inv]
    rfl

/-- Evaluation of the inversion-set cocycle for a nontrivial restriction
of the pairing. -/
theorem pair_inversions {W U V U' V' : Type*} [Group W] [CommGroup U] [CommGroup V]
    [CommGroup U'] [CommGroup V'] {X : TorusComplex Gal(Ω/F) U V} {Y : TorusComplex W U' V'}
    (j : KernelTorusMap (normOne τ Ω) X) (P : TorusComplex.Pairing X Y) {z : (W → U') × V'}
    (hz : Y.IsCycle z) (hj : j.character P hz ≠ 1)
    (η : fixedUnits τ.toRingEquiv →* ℂˣ)
    (hk : ∀ x, η x = 1 ↔ x ∈ (relativeNorm τ.toRingEquiv hτ).range) (x : fixedUnits τ.toRingEquiv) :
    P.pair (j.push ((sequence τ hτ g).delta x⁻¹)) z = η x := by
  rw [(sequence τ hτ g).pair_delta j P hz hj (fun b hb => hilbert90 b hb) η hk, map_inv]
  apply inv_eq_of_mul_eq_one_left
  rw [← map_mul, ← pow_two, hk]
  exact ⟨x.val, relativeNorm_fixed τ.toRingEquiv hτ x⟩

end Langlands.Endoscopy.Weighted.RootOrbitUnits
