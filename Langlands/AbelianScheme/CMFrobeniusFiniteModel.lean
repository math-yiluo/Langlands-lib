import Langlands.AbelianScheme.CMFrobeniusPowerFactor
import Langlands.AbelianScheme.VirtualFrobeniusFiniteModel
import Langlands.AbelianVariety.FiniteField.RationalTateIntertwinerTransport

/-! # The CM factor on any finite model of a virtual object -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.AbelianScheme

open private virtualFrobeniusP_transport transportVirtualTwistIso from
  Langlands.AbelianScheme.VirtualFrobeniusFiniteModel
open private endPToEnd0_isoConj from
  Langlands.AbelianVariety.FiniteField.RationalTateIntertwinerTransport

universe u

private def conjRing {C : Type*} [Category C] [Preadditive C] {X Y : C}
    (i : X ≅ Y) : CategoryTheory.End X ≃+* CategoryTheory.End Y where
  __ := i.conj
  map_add' x y := by
    apply End.ext
    change i.inv ≫ (x.asHom + y.asHom) ≫ i.hom =
      (i.inv ≫ x.asHom ≫ i.hom) + (i.inv ≫ y.asHom ≫ i.hom)
    rw [Preadditive.add_comp, Preadditive.comp_add]

/-- Conjugate rational endomorphisms by the given isomorphism of abelian schemes. -/
def rationalIsoConj {S : Scheme.{u}} {X Y : AbelianScheme S} (i : X ≅ Y) :
    End0 X ≃+* End0 Y := conjRing ((rationalization S).mapIso i)

namespace CMFrobeniusPowerFactor

variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [Field M] [NumberField M] [IsCMField M]
  {r : ℕ} {g : M} (W : CMFrobeniusPowerFactor p r g)
  {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k] [Algebra.IsAlgebraic F k]

set_option quotPrecheck false
local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)
local notation "baseMap" => Spec.map (CommRingCat.ofHom (algebraMap F k))
local notation "Ak" A:max => (baseChange baseMap).obj A
local notation "frobK" A:max => endToEnd0 (Ak A) (baseChangedFieldFrobenius (L := k) A)

set_option backward.isDefEq.respectTransparency.types false in
/-- On any finite model of the underlying scheme, the CM Weil factor and
field Frobenius agree after powers in the ratio of their degrees. -/
theorem exists_power_eq_on_model
    (φ : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k))
    (hS : (p : Γ(Spec (CommRingCat.of k), ⊤)) = 0)
    (hφ : φ = Scheme.iterateFrobenius (Spec (CommRingCat.of k)) hp.out hS r)
    {X : AbelianScheme (Spec (.of k))} (v : loc ((baseChange φ).obj X) ≅ loc X)
    (ρ : M →+* End0 X) (hρ : Function.Injective ρ)
    (hcen : ∀ x : End0 X, x ∈ Subalgebra.center ℚ (End0 X) → x ∈ ρ.range)
    (hg : ρ g = endPToEnd0 p X (virtualFrobeniusP φ hS r hφ v))
    (hr : 0 < r) (A : AbelianScheme (Spec (.of F))) (i : X ≅ Ak A)
    {a : ℕ} (hcard : Nat.card F = p ^ a) (hpF : ringChar F = p) :
    ∃ t : ℕ, 0 < t ∧ rationalIsoConj i (ρ ((W.π : M) ^ (a * t))) =
      (frobK A) ^ (r * W.s * t) := by
  obtain ⟨s, hs, hc⟩ := hasCentralFieldFrobeniusPower (k := k) A
  let n := a * s
  let d := s * r
  have he : a * d = r * n := by dsimp [n, d]; ring
  let e := rationalIsoConj i
  let ρ' := (e.toRingHom.comp ρ).toRatAlgHom
  have hec : (frobK A) ^ d ∈ Subalgebra.center ℚ (End0 (Ak A)) := by
    dsimp [d]
    rw [pow_mul]
    exact Subalgebra.pow_mem _ hc _
  have hec' : e.symm ((frobK A) ^ d) ∈ Subalgebra.center ℚ (End0 X) := by
    apply Subalgebra.mem_center_iff.mpr
    intro x
    apply e.injective
    rw [map_mul, map_mul, e.apply_symm_apply]
    exact Subalgebra.mem_center_iff.mp hec _
  obtain ⟨z, hz⟩ := hcen _ hec'
  have hz' : ρ' z = (frobK A) ^ d := by
    change e (ρ z) = _
    rw [hz, e.apply_symm_apply]
  obtain ⟨c, h⟩ := exists_virtualFrobeniusP_pow_factor φ hS r hφ baseMap A
    (transportVirtualTwistIso φ i v) n d a hpF hcard he
  have h' : ρ' (g ^ n) = endPToEnd0 p (Ak A) (End.of c.hom) * (frobK A) ^ d := by
    have hgg : ρ' g = endPToEnd0 p (Ak A) (virtualFrobeniusP φ hS r hφ
        (transportVirtualTwistIso φ i v)) := by
      change e (ρ g) = _
      rw [hg, ← virtualFrobeniusP_transport φ hS r hφ i v, endPToEnd0_isoConj]
      rfl
    rw [map_pow, hgg, ← map_pow, h, map_mul, endPToEnd0_endToEndP,
      ← baseChangedFieldFrobenius_pow_asHom]
    exact congrArg (fun x => endPToEnd0 p (Ak A) (End.of c.hom) * x)
      (map_pow (endToEnd0 (Ak A)) (baseChangedFieldFrobenius A) d)
  obtain ⟨m, hm, hm'⟩ := W.exists_power_eq A ρ' (e.injective.comp hρ) hcard
    (Nat.mul_pos hs hr) he z hz' _ h'
  refine ⟨s * m, Nat.mul_pos hs hm, ?_⟩
  rw [← mul_assoc a, show r * W.s * (s * m) = d * (W.s * m) by dsimp [d]; ring]
  exact hm'

end CMFrobeniusPowerFactor
end Langlands.AbelianScheme
