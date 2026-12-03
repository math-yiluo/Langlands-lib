import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.Sites.DivisorLocal
import Mathlib.RingTheory.DiscreteValuationRing.Basic

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- A function whose affine zero locus is supported at a single point has nonzero
germ if the local ring there is a discrete valuation ring. -/
theorem germ_ne_zero_of_isolated_zero {S : Scheme.{u}} {x : S} {U : S.Opens}
    (hU : IsAffineOpen U) (hx : x ∈ U) [IsDomain (S.presheaf.stalk x)]
    [IsDiscreteValuationRing (S.presheaf.stalk x)] (f : Γ(S, U))
    (hUnique : ∀ q : PrimeSpectrum Γ(S, U), f ∈ q.asIdeal → q = hU.primeIdealOf ⟨x, hx⟩) :
    S.presheaf.germ U x hx f ≠ 0 := by
  intro hf
  let R := S.presheaf.stalk x
  let p := hU.primeIdealOf ⟨x, hx⟩
  let : Algebra Γ(S, U) R := S.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime R p.asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  let e := IsLocalization.AtPrime.primeSpectrumOrderIso R p.asIdeal
  have hp (q : PrimeSpectrum R) : (e q).val = p := by
    apply hUnique
    change (S.presheaf.germ U x hx f) ∈ q.asIdeal
    rw [hf]
    exact q.asIdeal.zero_mem
  let q₀ : PrimeSpectrum R := ⟨⊥, inferInstance⟩
  let q₁ : PrimeSpectrum R := IsLocalRing.closedPoint R
  have hq : q₁ = q₀ := e.injective (Subtype.ext ((hp q₁).trans (hp q₀).symm))
  exact IsDiscreteValuationRing.not_a_field R (congrArg PrimeSpectrum.asIdeal hq)

/-- A function in the prime ideal of a point on an affine open has nonunit germ. -/
theorem not_isUnit_germ_of_mem_primeIdeal {S : Scheme.{u}} {x : S} {U : S.Opens}
    (hU : IsAffineOpen U) (hx : x ∈ U) {f : Γ(S, U)}
    (hf : f ∈ (hU.primeIdealOf ⟨x, hx⟩).asIdeal) :
    ¬ IsUnit (S.presheaf.germ U x hx f) := by
  let R := S.presheaf.stalk x
  let p := hU.primeIdealOf ⟨x, hx⟩
  let : Algebra Γ(S, U) R := S.presheaf.algebra_section_stalk (⟨x, hx⟩ : U)
  have : p.asIdeal.IsPrime := p.isPrime
  have : IsLocalization.AtPrime R p.asIdeal := hU.isLocalization_stalk ⟨x, hx⟩
  intro h
  exact (IsLocalization.AtPrime.isUnit_to_map_iff R p.asIdeal f).mp h hf

/-- A function with a nonzero nonunit germ in a discrete valuation ring factors as a
positive power of a chosen uniformizer times a unit on an affine neighbourhood. -/
theorem exists_isAffineOpen_factor_uniformizer {S : Scheme.{u}} {x : S} {U : S.Opens}
    (hx : x ∈ U) [IsDomain (S.presheaf.stalk x)]
    [IsDiscreteValuationRing (S.presheaf.stalk x)] (t f : Γ(S, U))
    (ht : Irreducible (S.presheaf.germ U x hx t))
    (hf : S.presheaf.germ U x hx f ≠ 0) (hn : ¬ IsUnit (S.presheaf.germ U x hx f)) :
    ∃ (V : S.Opens) (_ : IsAffineOpen V) (_ : x ∈ V) (hVU : V ≤ U)
      (w : Γ(S, V)) (m : ℕ),
      IsUnit w ∧ 0 < m ∧
        S.presheaf.map (homOfLE hVU).op f = w * (S.presheaf.map (homOfLE hVU).op t) ^ m := by
  obtain ⟨m, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hf ht
  have hm : 0 < m := by
    apply Nat.pos_of_ne_zero
    intro hZero
    apply hn
    rw [hu, hZero, pow_zero, mul_one]
    exact u.isUnit
  obtain ⟨W, _, hxW, hWU, w, hwUnit, hw⟩ := Scheme.exists_isAffineOpen_isUnit_germ_eq hx u
  let tW := S.presheaf.map (homOfLE hWU).op t
  have hGerm : S.presheaf.germ U x hx f = S.presheaf.germ W x hxW (w * tW ^ m) := by
    rw [map_mul, map_pow, hw]
    rw [show S.presheaf.germ W x hxW tW = S.presheaf.germ U x hx t from
      S.presheaf.germ_res_apply _ x hxW t]
    exact hu
  obtain ⟨V₀, hxV₀, iU, iW, hV₀⟩ := S.presheaf.germ_eq x hx hxW _ _ hGerm
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVV₀⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open hxV₀ V₀.isOpen
  let j : V ⟶ V₀ := homOfLE hVV₀
  let k : V ⟶ W := j ≫ iW
  have hVU : V ≤ U := leOfHom (j ≫ iU)
  refine ⟨V, hV, hxV, hVU, S.presheaf.map k.op w, m,
    hwUnit.map (S.presheaf.map k.op).hom, hm, ?_⟩
  have hV' := congrArg (fun s : Γ(S, V₀) ↦ S.presheaf.map j.op s) hV₀
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp] at hV'
  change S.presheaf.map (homOfLE hVU).op f = S.presheaf.map k.op (w * tW ^ m) at hV'
  have htV : S.presheaf.map k.op tW = S.presheaf.map (homOfLE hVU).op t := by
    change (S.presheaf.map (homOfLE hWU).op ≫ S.presheaf.map k.op) t = _
    rw [← Functor.map_comp]
    rfl
  rw [hV', map_mul, map_pow, htV]

end Langlands.Henniart.Laumon
