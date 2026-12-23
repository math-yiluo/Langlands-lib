import Langlands.Endoscopy.SimultaneousTransfer.TorusConjugators
import Langlands.GroupScheme.Torus.ConnectedReductive

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
open Langlands.GroupScheme GaloisPointComparison LocalDuality StableRepresentatives
open private EnclosingTorus.coboundary EnclosingTorus.incl from
  Langlands.Endoscopy.SimultaneousTransfer.TorusConjugators

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p q : rationalPoints G} {m : RegularModel α p} (E : m.EnclosingTorus)

local notation "K" => AlgebraicClosure F
local notation "Γ" => (AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
local notation "bc" => GroupScheme.baseChange (baseMap F (AlgebraicClosure F))
local notation "up" => rationalExtend F K G
local notation "C" => baseChangeCoeffEquiv F K
local notation "TK" => rationalPoints (baseChanged F K E.T.toGrp)
local notation "ZK" => rationalPoints (baseChanged F K m.Z)
local notation "J" => rationalPoints.map (CategoryTheory.Functor.map (bc) (CommGroupScheme.groupHom E.j))
local notation "L" => rationalPoints.map (CategoryTheory.Functor.map (bc) E.t)
local notation "Zc" => TwistedConjugacy.Cocycle Γ (affinePoints m.full.toGrp (CommAlgCat.of F K))
local notation "H" => TorusH1 F K m.full
local notation "jK" => affinePointsTarget m.full.toGrp (CommGroupScheme.groupHom E.j) (CommAlgCat.of F K)

/-- Rational points obtained by a geometric torus conjugator whose `n`th
power is rational modulo the full twisted centralizer. -/
def powerOrbit (n : ℕ) : Set (rationalPoints G) :=
  {q | ∃ t : TK, (twistK α).conj (L t) (up p) = up q ∧
    ∃ (z : ZK) (r : rationalPoints E.T.toGrp), J z * t ^ n = rationalExtend F K E.T.toGrp r}

theorem powerOrbit_subset (n : ℕ) : E.powerOrbit n ⊆ E.orbit :=
  fun _ ⟨t, ht, _⟩ => ⟨t, ht⟩

private theorem pow_rep {c : Zc} {a : H} (hc : Quotient.mk _ c = a.val) (n : ℕ) :
    ∃ d : Zc, Quotient.mk _ d = (a ^ n).val ∧ ∀ σ, d.val σ = (c.val σ)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact ⟨⟨fun _ => 1, by intros; simp⟩, rfl, fun _ => (pow_zero _).symm⟩
  | succ n ih =>
    obtain ⟨d, hd, he⟩ := ih
    rw [pow_succ]
    refine ⟨mulCocycle d c, congrArg₂ (· * ·) hd hc, fun σ => ?_⟩
    exact (congrArg (· * c.val σ) (he σ)).trans (pow_succ _ _).symm

private theorem equivariant (σ : Γ) (v : affinePoints m.full.toGrp (CommAlgCat.of F K)) :
    jK (σ • v) = σ • (jK v) := by
  change (_ ≫ v) ≫ (CommGroupScheme.groupHom E.j).hom.hom =
    _ ≫ v ≫ (CommGroupScheme.groupHom E.j).hom.hom
  rw [Category.assoc]

private theorem fixed_power [CharZero F] {a : H} (c : Zc) (hc : Quotient.mk _ c = a.val)
    {n : ℕ} (hn : a ^ n = 1) (t : TK)
    (ht : ∀ σ : Γ, jK (c.val σ) = C E.T.toGrp t * σ • (C E.T.toGrp t)⁻¹) :
    ∃ (z : ZK) (r : rationalPoints E.T.toGrp), J z * t ^ n = rationalExtend F K E.T.toGrp r := by
  obtain ⟨d, hd, hdv⟩ := pow_rep hc n
  rw [hn] at hd
  obtain ⟨v, hv⟩ := Quotient.exact hd.symm
  let z := (C m.full.toGrp).symm v
  have hz : C E.T.toGrp (J z) = jK v := by
    rw [baseChangeCoeffEquiv_map, show C m.full.toGrp z = v from (C m.full.toGrp).apply_symm_apply _]
  have hfixed (σ : Γ) : rationalConjugate F K E.T.toGrp σ (J z * t ^ n) = J z * t ^ n := by
    have hσ : (c.val σ) ^ n = v⁻¹ * σ • v :=
      (hdv σ).symm.trans ((hv σ).trans (by rw [mul_one]))
    have eq := congrArg (jK) hσ
    rw [map_pow, ht, map_mul, map_inv, E.equivariant, mul_pow, smul_inv', inv_pow] at eq
    apply (C E.T.toGrp).injective
    rw [baseChangeCoeffEquiv_rationalConjugate, map_mul, map_pow, hz]
    change σ • (jK v * (C E.T.toGrp t)^n) = _
    rw [smul_mul', smul_pow']
    rw [eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_comm, mul_inv_eq_iff_eq_mul] at eq
    exact eq.symm
  have : IsAffineHom E.T.toGrp.X.hom := E.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  obtain ⟨r, hr⟩ := TorusTransporter.exists_rationalExtend_of_fixed F K (G := E.T.toGrp) _ hfixed
  exact ⟨z, r, hr.symm⟩

private theorem trivial_power {a : H} (c : Zc) (hc : Quotient.mk _ c = a.val)
    {n : ℕ} (t : TK)
    (ht : ∀ σ : Γ, jK (c.val σ) = C E.T.toGrp t * σ • (C E.T.toGrp t)⁻¹)
    (z : ZK) (r : rationalPoints E.T.toGrp) (hr : J z * t ^ n = rationalExtend F K E.T.toGrp r) :
    a ^ n = 1 := by
  obtain ⟨d, hd, hdv⟩ := pow_rep hc n
  have inj : Function.Injective (jK) := by
    intro u v huv
    have : Mono m.i.hom.hom := m.represents.1
    apply (cancel_mono m.i.hom.hom).mp
    rw [← E.fac, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ E.t.hom.hom) huv
  apply Subtype.ext
  rw [← hd]
  symm
  apply Quotient.sound
  let v := C m.full.toGrp z
  refine ⟨v, fun σ => ?_⟩
  change d.val σ = v⁻¹ * 1 * σ • v
  apply inj
  rw [hdv, mul_one, map_pow, ht, map_mul, map_inv, E.equivariant, mul_pow, smul_inv', inv_pow,
    eq_comm, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_comm, mul_inv_eq_iff_eq_mul]
  have hfix : rationalConjugate F K E.T.toGrp σ (J z * t ^ n) = J z * t ^ n := by
    rw [hr, rationalConjugate_rationalExtend]
  have eq := congrArg (C E.T.toGrp) hfix.symm
  rw [baseChangeCoeffEquiv_rationalConjugate, map_mul, map_pow, baseChangeCoeffEquiv_map] at eq
  change jK v * (C E.T.toGrp t)^n = σ • (jK v * (C E.T.toGrp t)^n) at eq
  rw [smul_mul', smul_pow'] at eq
  exact eq

private theorem lift_conjugator {x : rationalPoints (baseChanged F K G)} {t : TK}
    (hx : (twistK α).conj x (up p) = up q) (ht : (twistK α).conj (L t) (up p) = up q) :
    ∃ s : ZK, L (J s * t) = x := by
  have hfix : (twistK α).conj (x * (L t)⁻¹) (up p) = up p := by
    rw [TwistedSpace.conj_mul, hx, ← ht, ← TwistedSpace.conj_mul, mul_inv_cancel,
      twistedSpace_conj_one]
  obtain ⟨s, hs⟩ := mem_range_of_fixed m.represents _ ((conj_eq_self_iff α p _).mp hfix)
  exact ⟨s, by rw [map_mul, EnclosingTorus.incl E, hs, inv_mul_cancel_right]⟩

theorem mem_powerOrbit [CharZero F] {a : H} {h}
    (ha : m.RepresentsClass q ⟨a, h⟩) (hq : q ∈ E.orbit) {n : ℕ}
    (hn : a ^ n = 1) : q ∈ E.powerOrbit n := by
  obtain ⟨t, ht⟩ := hq
  obtain ⟨x, c, hx, hc, he⟩ := ha
  obtain ⟨s, hx'⟩ := E.lift_conjugator hx ht
  rw [← hx'] at he hx
  exact ⟨J s * t, hx, E.fixed_power c hc hn _ ((EnclosingTorus.coboundary E _ c).mp he)⟩

theorem mem_powerOrbit_iff [CharZero F] {a : H} {h}
    (ha : m.RepresentsClass q ⟨a, h⟩) (n : ℕ) :
    q ∈ E.powerOrbit n ↔ q ∈ E.orbit ∧ a ^ n = 1 := by
  refine ⟨fun hq => ⟨E.powerOrbit_subset n hq, ?_⟩, fun h => E.mem_powerOrbit ha h.1 h.2⟩
  obtain ⟨t, ht, z, r, hr⟩ := hq
  obtain ⟨x, c, hx, hc, he⟩ := ha
  obtain ⟨s, hx'⟩ := E.lift_conjugator hx ht
  rw [← hx'] at he
  apply E.trivial_power c hc _ ((EnclosingTorus.coboundary E _ c).mp he) (z * (s^n)⁻¹) r
  rw [map_mul, map_inv, map_pow, mul_pow, ← mul_assoc, inv_mul_cancel_right, hr]

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel.EnclosingTorus
