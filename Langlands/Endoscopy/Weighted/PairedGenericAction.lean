import Langlands.Endoscopy.Weighted.PairedTraceCenters
import Langlands.Endoscopy.Weighted.DiagonalFixedLattice
import Langlands.Endoscopy.Weighted.ToralDatumAction
import Langlands.Endoscopy.Weighted.PairedRootOrders

/-! # Transport of the generic character action and its elliptic element -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard PairedCut
open scoped TensorProduct
open private compatible_mul from Langlands.Endoscopy.Weighted.ToralCentralizersProof
open private PairedPoint.rational_apply from Langlands.Endoscopy.Weighted.PairedToralJets
open private PairedPoint.prime_scales from Langlands.Endoscopy.Weighted.PairedRootOrders
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} {M : LeviPair ρ} {p : ℕ} [Fact p.Prime]
    {K L : Type*} [Field K] [Field L] [Algebra K L] {π : Gal(L/K) →* Γ}
    {X : ToralPoint A L} {Y : ToralPoint B L}

namespace PairedPoint

theorem regular_partner [CharP L p] (h : PairedPoint ψ X Y) (hp : ψ.LatticeCompatible p)
    (hw : ¬ p ∣ Nat.card A.datum.weylGroup) (hx : ToralRegular X) : ToralRegular Y := by
  intro j hj
  have hn : ((scale ψ j).num.natAbs : L) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff L p]
    exact (PairedPoint.prime_scales hp hw j).2
  have hu : ((scale ψ j).num : L) ≠ 0 := by
    rcases Int.natAbs_eq (scale ψ j).num with he | he
    · rwa [he, Int.cast_natCast]
    · rwa [he, Int.cast_neg, Int.cast_natCast, neg_ne_zero]
  have he := h.root_relation j
  rw [hj, mul_zero] at he
  exact mul_ne_zero hu (hx _) he.symm

private theorem rat_inj (D : BasedDatum) : Function.Injective (ratMap D.X) :=
  Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ

private theorem unique_right {a : A.X ≃ₗ[ℤ] A.X} {b c : B.X ≃ₗ[ℤ] B.X}
    (hb : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (hc : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (c.baseChange ℤ ℚ _ _ x)) : b = c := by
  ext x
  apply rat_inj B
  rw [PairedPoint.rational_apply, PairedPoint.rational_apply]
  exact ψ.pull.injective ((hb _).symm.trans (hc _))

private theorem evaluate [CharP L p] (h : PairedPoint ψ X Y) (hp : ψ.LatticeCompatible p)
    {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (σ : Gal(L/K)) (he : ∀ x, X (a x) = σ (X x)) : ∀ x, Y (b x) = σ (Y x) := by
  let s := σ.toAddEquiv.toAddMonoidHom.toIntLinearMap
  have hu : PairedPoint ψ (X.comp a.toLinearMap) (Y.comp b.toLinearMap) := by
    intro x y hxy
    apply h (b x) (a y)
    rw [PairedPoint.rational_apply, PairedPoint.rational_apply, ← hab, hxy]
  have hv : PairedPoint ψ (X.comp a.toLinearMap) (s.comp Y) := by
    intro x y hxy
    exact (congrArg σ (h x y hxy)).trans (he y).symm
  exact LinearMap.congr_fun ((PairedPoint.existsUnique p hp _).unique hu hv)

/-- Integral fixed forms transport after clearing the inverse pullback.
The vanishing condition on roots is unchanged. -/
theorem elliptic_partner (M : LeviPair ρ) (hp : ψ.LatticeCompatible p)
    {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (hab : ∀ x, a.baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x))
    (ha : IsLeviElliptic M.first a) : IsLeviElliptic M.second b := by
  obtain ⟨n, _, g, hn, -, hg⟩ := denominator ψ p ((padicComparison ψ p).mpr hp)
  have hng : n ≠ 0 := fun e => hn (e ▸ dvd_zero _)
  have eq (x : A.X) : ψ.pull (ratMap B.X (g x)) = n • ratMap A.X x := by
    rw [hg, map_nsmul, LinearEquiv.apply_symm_apply]
  have intertwine (x : A.X) : g (a x) = b (g x) := by
    apply rat_inj B
    apply ψ.pull.injective
    rw [eq, PairedPoint.rational_apply, PairedPoint.rational_apply, ← hab, eq, map_nsmul]
  intro f hf j hj
  rw [PairedCut.second] at hj
  have hz := ha (f.comp g) (fun x => by simp only [LinearMap.comp_apply, intertwine, hf])
    (index ψ j) hj
  have hr : (scale ψ j).num • g (A.datum.root (index ψ j)) =
      (scale ψ j).den • n • B.datum.root j := by
    apply rat_inj B
    apply ψ.pull.injective
    rw [map_zsmul, map_zsmul, eq, map_nsmul, map_nsmul, map_nsmul, map_nsmul,
      (scales ψ j).2, smul_comm (scale ψ j).den n, ← Nat.cast_smul_eq_nsmul ℚ (scale ψ j).den,
      smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul, smul_comm]
  have hzero := congrArg f hr
  rw [LinearMap.comp_apply] at hz
  rw [map_zsmul, hz, smul_zero, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul,
    eq_comm, mul_eq_zero_iff_left (Int.natCast_ne_zero.mpr (scale ψ j).den_ne_zero),
    mul_eq_zero_iff_left (Int.natCast_ne_zero.mpr hng)] at hzero
  exact hzero

end PairedPoint

namespace ToralGaloisAction
variable (T : ToralGaloisAction (ρ.first.comp π) M.first X)

/-- A regular representative over the very same field with a rationally
intertwined character action. -/
structure Partner where
  vector : ToralPoint B L
  paired : PairedPoint ψ X vector
  regular : ToralRegular vector
  descent : ToralGaloisAction (ρ.second.comp π) M.second vector
  compat : ∀ σ x, (T.action σ).baseChange ℤ ℚ _ _ (ψ.pull x) =
    ψ.pull ((descent.action σ).baseChange ℤ ℚ _ _ x)

theorem partner_nonempty [CharP L p] (hp : ψ.LatticeCompatible p)
    (hw : ¬ p ∣ Nat.card A.datum.weylGroup) (hx : ToralRegular X) : Nonempty T.Partner := by
  obtain ⟨Y, hy, -⟩ := PairedPoint.existsUnique p hp X
  have hex (σ : Gal(L/K)) : ∃ b : B.X ≃ₗ[ℤ] B.X,
      (∃ w ∈ leviWeyl B M.second, b = w * (ρ.second (π σ)).weightEquiv) ∧
      ∀ x, (T.action σ).baseChange ℤ ℚ _ _ (ψ.pull x) = ψ.pull (b.baseChange ℤ ℚ _ _ x) := by
    obtain ⟨a, ha, he⟩ := T.coset σ
    obtain ⟨w, hw, h⟩ := leviPartnerRight M a ha
    refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
    rw [he]
    exact compatible_mul h (ρ.compat (π σ)).2.2.1
  choose b hb hc using hex
  let u : Gal(L/K) →* (B.X ≃ₗ[ℤ] B.X) :=
    { toFun := b
      map_one' := by
        apply PairedPoint.unique_right (hc 1)
        rw [map_one]
        intro x
        simp
      map_mul' := fun σ τ => by
        apply PairedPoint.unique_right (hc (σ * τ))
        rw [map_mul]
        exact compatible_mul (hc σ) (hc τ) }
  exact ⟨⟨Y, hy, hy.regular_partner hp hw hx, ⟨u, hb, fun σ => PairedPoint.evaluate hy hp
    (hc σ) σ (T.evaluate σ)⟩, hc⟩⟩

variable {T}

theorem Partner.elliptic (U : T.Partner) (hp : ψ.LatticeCompatible p) {σ : Gal(L/K)}
    (h : IsLeviElliptic M.first (T.action σ)) : IsLeviElliptic M.second (U.descent.action σ) :=
  PairedPoint.elliptic_partner M hp (U.compat σ) h

end ToralGaloisAction
end Langlands.Endoscopy.Weighted
