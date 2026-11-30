import Langlands.MathlibBase

/-!
# The trace of a subfield on a domain

Let `g : S →+* L` be an injective ring homomorphism from a domain `S` to a field `L`, and let `F`
be a subfield of `L`. The subring `R = g⁻¹(F)` of `S` (`F.toSubring.comap g`) is closed under
division in `S` by its nonzero elements, its units are the units of `S` lying in it, and an
element `ϖ ≠ 0` of `R` generates in `R` the contraction of the ideal it generates in `S`. If `S`
is a discrete valuation ring and `ϖ` is a uniformizer of `S` lying in `R`, then `R` is a
discrete valuation ring with uniformizer `ϖ`.
-/

noncomputable section

open IsLocalRing

namespace Langlands.CommutativeAlgebra.DvrSubfieldComap

variable {S L : Type*} [CommRing S] [Field L] (g : S →+* L) (F : Subfield L)

/-- If `a ≠ 0` and `a * b` lie in `g⁻¹(F)`, then so does `b`. -/
theorem mem_of_mul_mem (hg : Function.Injective g) {a b : S} (ha : a ∈ F.toSubring.comap g)
    (ha0 : a ≠ 0) (hab : a * b ∈ F.toSubring.comap g) : b ∈ F.toSubring.comap g := by
  have ha' : g a ∈ F := ha
  have hab' : g (a * b) ∈ F := hab
  have hne : g a ≠ 0 := fun h => ha0 (hg (h.trans (map_zero g).symm))
  have hb : g b = (g a)⁻¹ * g (a * b) := by rw [map_mul, inv_mul_cancel_left₀ hne]
  change g b ∈ F
  rw [hb]
  exact F.mul_mem (F.inv_mem ha') hab'

/-- An element of `g⁻¹(F)` which is a unit of `S` is a unit of `g⁻¹(F)`. -/
theorem isUnit_of_isUnit_val (hg : Function.Injective g) {x : F.toSubring.comap g}
    (hx : IsUnit (x : S)) : IsUnit x := by
  have : Nontrivial S := g.domain_nontrivial
  obtain ⟨v, hv⟩ := hx.exists_right_inv
  have hvmem : v ∈ F.toSubring.comap g :=
    mem_of_mul_mem g F hg x.2 hx.ne_zero (by rw [hv]; exact one_mem _)
  exact IsUnit.of_mul_eq_one (⟨v, hvmem⟩ : F.toSubring.comap g) (Subtype.ext hv)

/-- A nonzero element `ϖ` of `g⁻¹(F)` generates in `g⁻¹(F)` the contraction of the ideal of `S`
it generates. -/
theorem comap_span_singleton (hg : Function.Injective g) {ϖ : S}
    (hϖ : ϖ ∈ F.toSubring.comap g) (hϖ0 : ϖ ≠ 0) :
    (Ideal.span {ϖ}).comap (F.toSubring.comap g).subtype =
      Ideal.span {(⟨ϖ, hϖ⟩ : F.toSubring.comap g)} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · rw [Ideal.mem_comap, Ideal.mem_span_singleton'] at hx
    obtain ⟨y, hy⟩ := hx
    have hymem : y ∈ F.toSubring.comap g :=
      mem_of_mul_mem g F hg hϖ hϖ0 (by rw [mul_comm, hy]; exact x.2)
    exact Ideal.mem_span_singleton'.mpr ⟨⟨y, hymem⟩, Subtype.ext hy⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_comap.mpr (Ideal.subset_span rfl)

/-- An irreducible element of `S` lying in `g⁻¹(F)` is irreducible in `g⁻¹(F)`. -/
theorem irreducible_mk (hg : Function.Injective g) {ϖ : S} (hϖ : ϖ ∈ F.toSubring.comap g)
    (hirr : Irreducible ϖ) : Irreducible (⟨ϖ, hϖ⟩ : F.toSubring.comap g) := by
  refine ⟨fun h => hirr.not_isUnit (h.map (F.toSubring.comap g).subtype), fun a b hab => ?_⟩
  have hab' : ϖ = (a : S) * b := congrArg Subtype.val hab
  rcases hirr.isUnit_or_isUnit hab' with ha | hb
  · exact Or.inl (isUnit_of_isUnit_val g F hg ha)
  · exact Or.inr (isUnit_of_isUnit_val g F hg hb)

variable [IsDomain S] [IsDiscreteValuationRing S]

/-- If `S` is a discrete valuation ring and a uniformizer `ϖ` of `S` lies in `g⁻¹(F)`, every
nonzero element of `g⁻¹(F)` is associated in `g⁻¹(F)` to a power of `ϖ`. -/
theorem hasUnitMulPowIrreducibleFactorization (hg : Function.Injective g) {ϖ : S}
    (hϖ : ϖ ∈ F.toSubring.comap g) (hirr : Irreducible ϖ) {x : F.toSubring.comap g}
    (hx : x ≠ 0) : ∃ n : ℕ, Associated ((⟨ϖ, hϖ⟩ : F.toSubring.comap g) ^ n) x := by
  have hx0 : (x : S) ≠ 0 := fun h => hx (Subtype.ext h)
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hx0 hirr
  obtain ⟨u, hu⟩ := hn.symm
  have hmem : (u : S) ∈ F.toSubring.comap g :=
    mem_of_mul_mem g F hg (pow_mem hϖ n) (pow_ne_zero n hirr.ne_zero) (by rw [hu]; exact x.2)
  have hunit : IsUnit (⟨u, hmem⟩ : F.toSubring.comap g) :=
    isUnit_of_isUnit_val g F hg u.isUnit
  refine ⟨n, hunit.unit, Subtype.ext ?_⟩
  rw [Subring.coe_mul, SubmonoidClass.coe_pow, IsUnit.unit_spec]
  exact hu

/-- **The trace of a subfield on a discrete valuation ring.** If `S` is a discrete valuation
ring and a uniformizer `ϖ` of `S` lies in `g⁻¹(F)`, then `g⁻¹(F)` is a discrete valuation
ring. -/
theorem isDiscreteValuationRing (hg : Function.Injective g) {ϖ : S}
    (hϖ : ϖ ∈ F.toSubring.comap g) (hirr : Irreducible ϖ) :
    IsDiscreteValuationRing (F.toSubring.comap g) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨⟨ϖ, hϖ⟩, irreducible_mk g F hg hϖ hirr,
      fun hx => hasUnitMulPowIrreducibleFactorization g F hg hϖ hirr hx⟩

/-- If a uniformizer `ϖ` of the discrete valuation ring `S` lies in `g⁻¹(F)`, it generates the
maximal ideal of `g⁻¹(F)`. -/
theorem maximalIdeal_eq [IsLocalRing (F.toSubring.comap g)] (hg : Function.Injective g)
    {ϖ : S} (hϖ : ϖ ∈ F.toSubring.comap g) (hirr : Irreducible ϖ) :
    maximalIdeal (F.toSubring.comap g) = Ideal.span {(⟨ϖ, hϖ⟩ : F.toSubring.comap g)} := by
  have := isDiscreteValuationRing g F hg hϖ hirr
  exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp
    (irreducible_mk g F hg hϖ hirr)

end Langlands.CommutativeAlgebra.DvrSubfieldComap
