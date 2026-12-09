import Langlands.AbelianScheme.PrimeToPIsogenyFromInverse
import Langlands.AbelianScheme.Tate.AwayLatticeReflection

/-! # Prime-to-prime isogeny presentations in mixed characteristic -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.AbelianScheme

variable {S : Scheme.{u}} [IsLocallyNoetherian S] [ConnectedSpace S]

/-- Inverse maps up to multiplication by a positive integer coprime to `p`
give an actual isogeny of degree coprime to `p` over a connected base. -/
private theorem isPrimeToPIsogeny_of_integralInverse_at (p : ℕ) [Fact p.Prime]
    {A B : AbelianScheme S} (f : A ⟶ B) (g : B ⟶ A)
    {n : ℕ} (hn : n.Coprime p) (hunit : IsUnit (n : Γ(S, ⊤)))
    (hfg : f ≫ g = n • 𝟙 A) (hgf : g ≫ f = n • 𝟙 B)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S) :
    IsPrimeToPIsogeny p f := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    have hp : p = 1 := by simpa using hn
    exact (Fact.out : p.Prime).ne_one hp
  let d : Rationalization.IntegralInverseData A B :=
    ⟨n, Nat.cast_ne_zero.mpr hn0, f, g, by simpa using hfg, by simpa using hgf⟩
  obtain ⟨hf, -, hg, -⟩ := integralInverseData_finiteEtaleIsogenies d
    (by
      change (0 : ℤ) < (n : ℤ)
      exact_mod_cast Nat.pos_of_ne_zero hn0) (by simpa [d] using hunit)
  change IsIsogeny f at hf
  change IsIsogeny g at hg
  let m : A ⟶ A := n • 𝟙 A
  have hm : IsIsogeny m := by
    rw [show m = f ≫ g from hfg.symm]
    exact hf.comp hg
  let A' := (baseChange s).obj A
  let z : A'.X.left := unitSection A' (IsLocalRing.closedPoint Ω)
  let x := pullback.fst A.X.hom s z
  obtain ⟨r, hr⟩ := exists_hasRelativeDimension_of_field A'
  have hcard := (Tate.geometricTorsionRank _ A' r hr n (Nat.pos_of_ne_zero hn0)
    (by simpa using hunit.map s.appTop.hom) Ω (𝟙 _)).2
  have hm' : (hom ((baseChange s).map m)).finrank z = n ^ (2 * r) := by
    rw [show (baseChange s).map m = n • 𝟙 A' by simp [m, A']]
    change (groupHom (n • 𝟙 A')).hom.hom.left.finrank z = _
    have hnΩ : (n : Ω) ≠ 0 := by
      exact IsUnit.ne_zero (by simpa using
        (hunit.map s.appTop.hom).map (Scheme.ΓSpecIso (.of Ω)).hom.hom)
    rw [Tate.groupHom_nsmul_id, ← Tate.natCard_level_eq_multiplicationFinrank A' n hnΩ z]
    exact hcard
  let : IsFinite (hom m) := hm.1
  let : Flat (hom m) := hm.2.1
  have hdeg : (hom m).finrank x = n ^ (2 * r) :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _
      (PolarizedFiniteLevel.hom_baseChange_isPullback s m) z).symm.trans hm'
  let : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace A.X.hom A.X.hom.isOpenMap
  let : ConnectedSpace B.X.left :=
    GeometricallyConnected.connectedSpace B.X.hom B.X.hom.isOpenMap
  let : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  let : IsFinite (hom g) := hg.1
  let : Flat (hom g) := hg.2.1
  refine ⟨hf, fun y => ?_⟩
  have hrankf := PolarizedFiniteLevel.isLocallyConstant_finrank_of_isIsogeny f hf
  have hrankg := PolarizedFiniteLevel.isLocallyConstant_finrank_of_isIsogeny g hg
  have hcomp := Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition
    _ _ _ (hom f) (hom g) ((hom f).finrank y) ((hom g).finrank x)
    (fun y' => hrankf.apply_eq_of_preconnectedSpace y' y)
    (fun x' => hrankg.apply_eq_of_preconnectedSpace x' x) x
  rw [← hom_comp, show f ≫ g = m from hfg, hdeg] at hcomp
  exact (hn.pow_left (2 * r)).coprime_dvd_left
    ⟨(hom g).finrank x, hcomp⟩

variable {p : ℕ} [Fact p.Prime] {A B : AbelianScheme S}

omit [IsLocallyNoetherian S] [ConnectedSpace S] in
/-- A prime-local inverse of an actual map clears to an inverse up to
multiplication by a positive integer coprime to `p`. -/
theorem exists_integralInverse_of_homToHomP (f : A ⟶ B)
    (hf : IsPrimeToPQuasiIsogeny p (homToHomP p f)) :
    ∃ (n : GroupScheme.Tate.Index (fun n => n.Coprime p)) (g : B ⟶ A),
      f ≫ g = n.val • 𝟙 A ∧ g ≫ f = n.val • 𝟙 B := by
  obtain ⟨n, g, hg⟩ := Tate.exists_primeToP_multiple hf.invP
  have hg' : homToHomP p g = (n.val : PrimeLocalIntegers p) • hf.invP := by
    rw [hg, Nat.cast_smul_eq_nsmul]
  have hfg : f ≫ g = n.val • 𝟙 A := by
    apply Tate.homToHomP_injective (p := p)
    rw [← compP_homToHomP, hg', map_smul, hf.compP_invP, map_nsmul,
      homToHomP_id, Nat.cast_smul_eq_nsmul]
  have hgf : g ≫ f = n.val • 𝟙 B := by
    apply Tate.homToHomP_injective (p := p)
    rw [← compP_homToHomP, hg', map_smul, LinearMap.smul_apply, hf.invP_compP,
      map_nsmul, homToHomP_id, Nat.cast_smul_eq_nsmul]
  exact ⟨n, g, hfg, hgf⟩

variable (hu : ∀ n : GroupScheme.Tate.Index (fun n => n.Coprime p),
      IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (CommRingCat.of Ω) ⟶ S)

include hu s in
/-- Invertibility in the localized category detects prime-to-`p` degree for actual maps
when the prime-to-`p` integers are invertible on the base. -/
theorem isPrimeToPIsogeny_of_homToHomP (f : A ⟶ B)
    (hf : IsPrimeToPQuasiIsogeny p (homToHomP p f)) : IsPrimeToPIsogeny p f := by
  obtain ⟨n, g, hfg, hgf⟩ := exists_integralInverse_of_homToHomP f hf
  exact isPrimeToPIsogeny_of_integralInverse_at p f g n.property.2 (hu n) hfg hgf s

/-- A localized isogeny has an actual prime-to-`p` numerator and a positive
prime-to-`p` integer denominator, in every residue characteristic of the base. -/
def primeToPIsogenyPresentationOfAway {f : HomP p A B} (hf : IsPrimeToPQuasiIsogeny p f) :
    PrimeToPIsogenyPresentation p f := Classical.choice (by
  obtain ⟨n, g, hg⟩ := Tate.exists_primeToP_multiple f
  have hrel : (n.val : PrimeLocalIntegers p) • f = homToHomP p g := by
    rw [Nat.cast_smul_eq_nsmul, hg]
  have hqi : IsPrimeToPQuasiIsogeny p (homToHomP p g) := by
    obtain ⟨v, hv⟩ := PrimeLocalIntegers.isUnit_natCast p n.property.2
    rw [← hrel, ← hv]
    exact hf.unit_smul v
  exact ⟨⟨n.val, g, n.property.2, isPrimeToPIsogeny_of_homToHomP hu s g hqi, hrel⟩⟩)

#print axioms isPrimeToPIsogeny_of_integralInverse_at
#print axioms exists_integralInverse_of_homToHomP
#print axioms isPrimeToPIsogeny_of_homToHomP
#print axioms primeToPIsogenyPresentationOfAway

end Langlands.AbelianScheme
