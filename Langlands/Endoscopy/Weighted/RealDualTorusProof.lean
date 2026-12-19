import Langlands.Endoscopy.Weighted.RealDualTorus
import Langlands.Endoscopy.Weighted.DualNeutralAnnihilatorProof
import Langlands.Topology.ComplexCharacterExtension
import Mathlib.Analysis.Complex.Exponential
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Real directions and finite relative index in a complex dual torus -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Multiplicative

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A character trivial on the inverse image of `A` extends across `f` to one
trivial on `A`, by descending to the image in the quotient. -/
private theorem extend_mod_subgroup (f : X →+ Y) (A : AddSubgroup Y)
    (χ : TorusPoints X) (hχ : χ ∈ latticeAnnihilator (A.comap f)) :
    ∃ ψ ∈ latticeAnnihilator A, ∀ x : X, ψ (ofAdd (f x)) = χ (ofAdd x) := by
  let π := QuotientAddGroup.mk' A
  let g := π.comp f
  have hker : g.rangeRestrict.ker ≤ χ.toAdditiveRight.ker := by
    intro x hx
    have h : (QuotientAddGroup.mk (f x) : Y ⧸ A) = 0 := congrArg Subtype.val hx
    exact congrArg Additive.ofMul (hχ (ofAdd x) ((QuotientAddGroup.eq_zero_iff _).mp h))
  let η := g.rangeRestrict.liftOfSurjective g.rangeRestrict_surjective ⟨χ.toAdditiveRight, hker⟩
  have hη (x : X) : η (g.rangeRestrict x) = χ.toAdditiveRight x :=
    AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hi : Function.Injective g.range.subtype.toMultiplicative :=
    fun _ _ h => ofAdd.injective (Subtype.ext (ofAdd.injective h))
  obtain ⟨ψ, hψ⟩ := Topology.exists_complex_character_extension
    g.range.subtype.toMultiplicative hi η.toMultiplicativeLeft
  refine ⟨ψ.comp π.toMultiplicative, ?_, fun x => ?_⟩
  · intro y hy
    change ψ (ofAdd (QuotientAddGroup.mk y.toAdd)) = 1
    have hz : (QuotientAddGroup.mk y.toAdd : Y ⧸ A) = 0 :=
      (QuotientAddGroup.eq_zero_iff y.toAdd).mpr hy
    rw [hz, ofAdd_zero, map_one]
  · exact (DFunLike.congr_fun hψ (ofAdd (g.rangeRestrict x))).trans
      (congrArg Additive.toMul (hη x))

/-- The annihilator of an intersection is the product of the annihilators. -/
theorem latticeAnnihilator_inf (A C : AddSubgroup X) :
    latticeAnnihilator (A ⊓ C) = latticeAnnihilator A ⊔ latticeAnnihilator C := by
  apply le_antisymm
  · intro χ hχ
    obtain ⟨ψ, hψ, he⟩ := extend_mod_subgroup C.subtype A (χ.comp C.subtype.toMultiplicative)
      (fun x hx => hχ (ofAdd x.toAdd.val) ⟨hx, x.toAdd.property⟩)
    have hd : χ / ψ ∈ latticeAnnihilator C := by
      intro x hx
      exact div_eq_one.mpr (he ⟨x.toAdd, hx⟩).symm
    rw [← div_mul_cancel χ ψ, sup_comm]
    exact Subgroup.mul_mem_sup hd hψ
  · exact sup_le (fun _ ht x hx => ht x hx.1) (fun _ ht x hx => ht x hx.2)

variable (D B : BasedDatum.{0,0,0})

/-- A sum of real subspaces corresponds to the product of their subtori. -/
theorem realSubtorus_sup (U V : Submodule ℝ (DualDirections D)) :
    realSubtorus D (U ⊔ V) = realSubtorus D U ⊔ realSubtorus D V := by
  unfold realSubtorus
  rw [← latticeAnnihilator_inf]
  congr 1
  apply AddSubgroup.ext
  intro y
  constructor
  · intro h
    exact ⟨fun v hv => h v (Submodule.mem_sup_left hv),
      fun w hw => h w (Submodule.mem_sup_right hw)⟩
  · rintro ⟨hu, hv⟩ v hv'
    obtain ⟨u, hu', w, hw, rfl⟩ := Submodule.mem_sup.mp hv'
    rw [AddMonoidHom.add_apply, hu u hu', hv w hw, zero_add]

/-- Restricting characters maps an annihilator onto the annihilator of the inverse image. -/
theorem map_latticeAnnihilator (f : B.Y →+ D.Y) (A : AddSubgroup D.Y) :
    (latticeAnnihilator A).map (dualProjection (D := D) (E := B) f) =
      latticeAnnihilator (A.comap f) := by
  apply le_antisymm
  · rintro _ ⟨ψ, hψ, rfl⟩ x hx
    exact hψ (ofAdd (f x.toAdd)) hx
  · intro χ hχ
    obtain ⟨ψ, hψ, he⟩ := extend_mod_subgroup f A χ hχ
    exact ⟨ψ, hψ, MonoidHom.ext fun x => he x.toAdd⟩

/-- The torus attached to a space of directions commutes with integral projection. -/
theorem map_realSubtorus (f : B.Y →+ D.Y) (U : Submodule ℝ (DualDirections D)) :
    (realSubtorus D U).map (dualProjection (D := D) (E := B) f) =
      realSubtorus B (U.map (restrictDirections (D := D) (B := B) f)) := by
  unfold realSubtorus
  rw [map_latticeAnnihilator]
  congr 1
  apply AddSubgroup.ext
  intro x
  constructor
  · rintro h _ ⟨v, hv, rfl⟩
    exact h v hv
  · intro h v hv
    exact h _ ⟨v, hv, rfl⟩

/-- Exponentiation on the real axis detects vanishing without any periods. -/
theorem mem_torusDirections_latticeAnnihilator (A : AddSubgroup D.Y) (v : DualDirections D) :
    v ∈ torusDirections D (latticeAnnihilator A) ↔ ∀ y ∈ A, v y = 0 := by
  constructor
  · exact fun h y hy => h y (fun t ht => ht (ofAdd y) hy)
  · intro h y hy
    let t := (Complex.ofRealHom.toMonoidHom.comp Real.expMonoidHom).toHomUnits.comp
      v.toMultiplicative
    have ht : t ∈ latticeAnnihilator A := by
      intro x hx
      apply Units.ext
      change (Real.exp (v x.toAdd) : ℂ) = 1
      rw [h x.toAdd hx, Real.exp_zero, Complex.ofReal_one]
    have he : (Real.exp (v y) : ℂ) = 1 := congrArg Units.val (hy t ht)
    exact (Real.exp_eq_one_iff _).mp (Complex.ofReal_injective (he.trans Complex.ofReal_one.symm))

/-- An element outside the saturation has infinite order in the quotient, so a
real character vanishing on the subgroup can take the value one on it. -/
private theorem separate_saturation (A : AddSubgroup X) (x : X) (hx : x ∉ latticeSaturation A) :
    ∃ v : X →+ ℝ, (∀ y ∈ A, v y = 0) ∧ v x = 1 := by
  let q := QuotientAddGroup.mk' A
  have hi : Function.Injective (zmultiplesHom (X ⧸ A) (q x)) := by
    apply injective_zsmul_iff_not_isOfFinAddOrder.mpr
    intro h
    obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp h
    apply hx
    refine ⟨n, hn, (QuotientAddGroup.eq_zero_iff _).mp ?_⟩
    exact (map_nsmul q n x).trans he
  obtain ⟨w, hw⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom _ hi
    (zmultiplesHom ℝ 1)
  refine ⟨w.comp q, fun y hy => ?_, ?_⟩
  · change w (QuotientAddGroup.mk y) = 0
    rw [(QuotientAddGroup.eq_zero_iff y).mpr hy, map_zero]
  · simpa only [AddMonoidHom.comp_apply, zmultiplesHom_apply, one_zsmul] using
      DFunLike.congr_fun hw (1 : ℤ)

/-- The real double annihilator consists exactly of elements with a positive
multiple in the defining lattice. -/
theorem vanishingLattice_torusDirections (A : AddSubgroup D.Y) :
    vanishingLattice D (torusDirections D (latticeAnnihilator A)) = latticeSaturation A := by
  apply le_antisymm
  · intro y hy
    by_contra h
    obtain ⟨v, hv, h1⟩ := separate_saturation A y h
    exact one_ne_zero (h1.symm.trans (hy v ((mem_torusDirections_latticeAnnihilator D A v).mpr hv)))
  · rintro y ⟨n, hn, hy⟩ v hv
    apply (nsmul_eq_zero_iff_right hn.ne').mp
    rw [← map_nsmul]
    exact (mem_torusDirections_latticeAnnihilator D A v).mp hv _ hy

/-- Finite relative index implies inclusion of directions even for arbitrary subgroups. -/
theorem torusDirections_le_of_relIndex_ne_zero {S R : Subgroup (DualTorus D)}
    (h : R.relIndex S ≠ 0) : torusDirections D S ≤ torusDirections D R := by
  intro v hv y hy
  apply (nsmul_eq_zero_iff_right h).mp
  rw [← map_nsmul]
  apply hv
  intro t ht
  rw [ofAdd_nsmul, map_pow, ← MonoidHom.pow_apply]
  have : R.Normal := by
    refine ⟨fun u hu t => ?_⟩
    suffices t * u * t⁻¹ = u by rwa [this]
    apply MonoidHom.ext
    intro x
    change t x * u x * (t x)⁻¹ = u x
    rw [mul_comm, inv_mul_cancel_left]
  exact hy _ (R.pow_relIndex_mem ht)

/-- Real directions identify the neutral component and detect finite relative index. -/
theorem realDualTorus : RealDualTorusStatement D B := by
  refine ⟨realSubtorus_sup D, map_realSubtorus D B, vanishingLattice_torusDirections D, ?_⟩
  rintro _ ⟨A, rfl⟩
  obtain ⟨he, hf⟩ := dualNeutralAnnihilator D A
  have heq : dualNeutral D (latticeAnnihilator A) =
      realSubtorus D (torusDirections D (latticeAnnihilator A)) := by
    rw [realSubtorus, vanishingLattice_torusDirections, he]
  refine ⟨heq, ?_⟩
  rintro _ ⟨C, rfl⟩
  refine ⟨torusDirections_le_of_relIndex_ne_zero D, fun h => ?_⟩
  have hle : dualNeutral D (latticeAnnihilator A) ≤ latticeAnnihilator C := by
    rw [heq]
    intro t ht x hx
    apply ht
    intro v hv
    exact (mem_torusDirections_latticeAnnihilator D C v).mp (h hv) x.toAdd hx
  exact mt (Subgroup.relIndex_eq_zero_of_le_left hle) hf.relIndex_ne_zero

end Langlands.Endoscopy.Weighted
