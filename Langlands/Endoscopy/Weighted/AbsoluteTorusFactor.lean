import Langlands.Endoscopy.Weighted.PinnedTorus
import Langlands.Endoscopy.Weighted.RootFactor

/-! # The Weil representative and the absolute product on a matching torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Principal TwistedConjugacy LocalDuality

variable {W U' V' L M : Type*} [Group W] [CommGroup U'] [CommGroup V']
  [Group L] [Group M] [MulDistribMulAction W L] [MulDistribMulAction W M]

/-- Coordinates of the two admissible lifts defining the Weil cochain in
Mœglin–Waldspurger I.6.3. `L` and `M` denote the simply connected and adjoint
dual groups. The second lift incorporates the chosen `gsc`. -/
structure WeilTorus (D : TorusComplex W U' V') (ρ : L →* M) where
  sc : U' →* L
  sc_injective : Function.Injective sc
  ad : V' →* M
  ad_injective : Function.Injective ad
  θ : MulAut M
  differential : ∀ a, ad (D.d a) = ρ (sc a) * (θ (ρ (sc a)))⁻¹
  /-- The lift `r̂_T n̂(ω_T)`. -/
  p : W → L
  /-- The lift `r̂_{T,G'} n̂_{G'}(ω_{T,G'}) gsc`. -/
  q : W → L
  first : ∀ w v, p (w * v) = p w * w • p v
  second : ∀ w v, q (w * v) = q w * w • q v
  fixed : ∀ w, θ (ρ (p w)) = ρ (p w)
  action : ∀ w a, sc (D.act₀ w a) = p w * w • sc a * (p w)⁻¹
  action_ad : ∀ w a, ad (D.act₁ w a) = ρ (p w) * w • ad a * (ρ (p w))⁻¹
  s : V'
  comm : ∀ a, ad s * ρ (sc a) = ρ (sc a) * ad s
  /-- The lift through the endoscopic group stabilizes `s θ` in the adjoint group. -/
  stabilizes : ∀ w, ρ (q w) * w • ad s = ad s * θ (ρ (q w))
  t : W → U'
  coord : ∀ w, sc (t w) = p w * (q w)⁻¹
  regular : D.regular t

variable {D : TorusComplex W U' V'} {ρ : L →* M}
namespace WeilTorus
variable (Z : WeilTorus D ρ)

def representative : (W → U') × V' := (Z.t, Z.s)

theorem cocycle (w v : W) : Z.t (w * v) = Z.t w * D.act₀ w (Z.t v) := by
  apply Z.sc_injective
  rw [mul_comm (Z.t w), map_mul, Z.action, Z.coord, Z.coord, Z.coord,
    Z.first, Z.second, smul_mul', smul_inv']
  group

theorem coboundary (w : W) : D.d (Z.t w) = Z.s⁻¹ * D.act₁ w Z.s := by
  apply Z.ad_injective
  rw [map_mul Z.ad, map_inv, Z.action_ad, Z.differential, eq_inv_mul_iff_mul_eq,
    ← mul_assoc, Z.comm, Z.coord, map_mul ρ, map_inv, map_mul Z.θ, map_inv, Z.fixed]
  have he : w • Z.ad Z.s = (ρ (Z.q w))⁻¹ * (Z.ad Z.s * Z.θ (ρ (Z.q w))) :=
    (eq_inv_mul_iff_mul_eq).mpr (Z.stabilizes w)
  rw [he]
  group

theorem cycle : D.IsCycle Z.representative := ⟨Z.regular, Z.cocycle, Z.coboundary⟩
end WeilTorus

section Formula
variable {Γ U V G H X : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G] [Group H] [MulDistribMulAction Γ G] [MulAction Γ X]
  {C : TorusComplex Γ U V} {B : TwistedSpace H X} {π : G →* H}
  {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, Field (E i)]

/-- On a matching regular torus, the explicit product is a unit. -/
def mwRootUnit (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i)
    (hreg : ∀ i, (r i).Regular (ν i)) : ℂˣ := Units.mk0 (mwDeltaII r ν) (mwDeltaII_ne_zero r ν hreg)

/-- Mœglin–Waldspurger I.6.3 in the notation `(δ₁,γ)` of that source.
`lam₁` is the value on the endoscopic side, `lamZ` on the twisted side.
The absolute product omits the discriminant. -/
def mwAbsolute (P : TorusComplex.Pairing C D) (T : PinnedTorus C B π) (Z : WeilTorus D ρ)
    (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i) (hreg : ∀ i, (r i).Regular (ν i))
    (lam₁ lamZ : ℂˣ) : ℂˣ :=
  mwRootUnit r ν hreg * (lam₁⁻¹ * lamZ * (P.pair T.representative Z.representative)⁻¹)

variable (P : TorusComplex.Pairing C D) (T : PinnedTorus C B π) (Z : WeilTorus D ρ)
  (r : ∀ i, RootFactor (E i)) (ν : ∀ i, E i) (hreg : ∀ i, (r i).Regular (ν i))

/-- Re-express the same absolute scalar with the corrected explicit product.
The compensating sign belongs to this one torus. -/
theorem mwAbsolute_corrected [∀ i, CharZero (E i)] (lam₁ lamZ : ℂˣ) :
    (mwAbsolute P T Z r ν hreg lam₁ lamZ : ℂ) =
      correctedDeltaII r ν * typeThreeCorrection r *
      ((lam₁⁻¹ * lamZ * (P.pair T.representative Z.representative)⁻¹ : ℂˣ) : ℂ) := by
  have hn : typeThreeCorrection r ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => (r i).correction_ne_zero
  rw [correctedDeltaII_eq, div_mul_cancel₀ _ hn]
  rfl

/-- Normalization on an adapted torus when the two extended characters
and the pairing on integral unramified cycles are trivial. -/
theorem mwAbsolute_adapted [∀ i, CharZero (E i)] (v : ∀ i, E i → ℤ)
    (hχ : ∀ i, (r i).Unramified (v i)) (ha : ∀ i, v i (r i).a = 0)
    (h2 : ∀ i, v i 2 = 0) (hm : ∀ i, ν i - 1 ≠ 0 → Even (v i (ν i - 1)))
    (hp : ∀ i, ν i + 1 ≠ 0 → Even (v i (ν i + 1)))
    (hP : P.pair T.representative Z.representative = 1) :
    mwAbsolute P T Z r ν hreg 1 1 = 1 := by
  have he : mwRootUnit r ν hreg = 1 :=
    Units.ext (deltaII_adapted r ν v hχ ha h2 hreg hm hp).1
  simp [mwAbsolute, hP, he]

variable [TopologicalSpace Γ] {A : Type*} [CommGroup A] [MulDistribMulAction Γ A]

theorem mwAbsolute_transport (lam₁ lamZ : ℂˣ) {T' : PinnedTorus C B π} {h : G}
    (t : T.Transport T' h) (j : KernelTorusMap A C) (z : Cocycle Γ A)
    (hlc : IsLocallyConstant z.val) (hz : ∀ σ, T.sc (j.incl (z.val σ)) = h⁻¹ * σ • h) :
    mwAbsolute P T' Z r ν hreg lam₁ lamZ = mwAbsolute P T Z r ν hreg lam₁ lamZ *
      j.character P Z.cycle (lcClass z hlc) := by
  simp only [mwAbsolute, t.inverse_pair j P Z.cycle z hlc hz, mul_assoc]

end Formula
end Langlands.Endoscopy.Weighted
