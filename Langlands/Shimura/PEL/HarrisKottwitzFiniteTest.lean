import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification

/-! # Compact support of the finite test in Kottwitz's geometric trace comparison -/

noncomputable section

set_option autoImplicit false

open Langlands.Global Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.KottwitzLocal (hasCompactSupport_of_finite_translates)

namespace Langlands.Shimura.KottwitzGlobal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
variable {σ : AlgebraInvolution ℚ A}

/-- Representatives of the local test's nonzero cosets, lifted to the finite
adelic group with identity coordinate away from `p`. -/
def splitLocalTestTranslators (p : ℕ) [Fact p.Prime]
    {Lp : Subgroup (σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    (f : LevelHeckeAlgebra ℚ Lp) : Finset σ.FiniteAdelicPoints := by
  classical
  exact f.1.support.image fun q => (localSplit p σ).symm (q.out, 1)

/-- At a split compact open level, the function `f ⊗ 1_{Kaway}` has compact support.
Its nonzero values are contained in finitely many translates of the full level. -/
theorem hasCompactSupport_splitLocalTest (J : CompactOpenLevel σ.FiniteAdelicPoints)
    (p : ℕ) [Fact p.Prime]
    {Lp : Subgroup (σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway : Subgroup (σ.PrimeToPoints p)}
    (hsplit : J.subgroup.map (σ.finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap (σ.dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    (f : LevelHeckeAlgebra ℚ Lp) : HasCompactSupport (splitLocalTest σ p Kaway f) := by
  classical
  let e := localSplit p σ
  let lift (q : σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)) ⧸ Lp) :=
    e.symm (q.out, 1)
  refine hasCompactSupport_of_finite_translates J.isCompact (splitLocalTestTranslators p f)
    (splitLocalTest σ p Kaway f) fun x hx => ?_
  let q : σ.Points (FiniteCompletion ℚ (rationalPrimePlace p)) ⧸ Lp := (e x).1
  change (f.1 q : ℂ) * Set.indicator (Kaway : Set _) (fun _ => (1 : ℂ)) (e x).2 ≠ 0 at hx
  have hq : q ∈ f.1.support :=
    Finsupp.mem_support_iff.mpr fun hzero => hx (by simp [hzero])
  have hxaway : (e x).2 ∈ Kaway := by
    by_contra hn
    exact hx (by rw [Set.indicator_of_notMem hn, mul_zero])
  refine ⟨lift q, Finset.mem_image_of_mem _ hq, ?_⟩
  have hlocal : q.out⁻¹ * (e x).1 ∈ Lp := QuotientGroup.eq.mp (QuotientGroup.out_eq' q)
  have hcoords : e ((lift q)⁻¹ * x) = (q.out⁻¹ * (e x).1, (e x).2) := by
    rw [map_mul, map_inv, show e (lift q) = (q.out, 1) from e.apply_symm_apply _]
    apply Prod.ext
    · rfl
    · simp only [Prod.snd_mul, Prod.snd_inv, inv_one, one_mul]
  let e₀ := σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
  change (lift q)⁻¹ * x ∈ J.subgroup
  have hmem {y : σ.FiniteAdelicPoints} :
      y ∈ J.subgroup ↔ e₀ y ∈ J.subgroup.map e₀.toMulEquiv.toMonoidHom :=
    (Subgroup.mem_map_iff_mem e₀.injective).symm
  rw [hmem,
    show e₀ = σ.finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero from rfl, hsplit]
  simp only [Subgroup.mem_prod, Subgroup.mem_comap]
  change (e ((lift q)⁻¹ * x)).1 ∈ Lp ∧ (e ((lift q)⁻¹ * x)).2 ∈ Kaway
  rw [hcoords]
  exact ⟨hlocal, hxaway⟩

/-- Finite Hecke convolution preserves compact support. Its support is contained in the
union of the translates of `tsupport Φ` indexed by the chosen coset representatives. -/
theorem hasCompactSupport_heckeConvolution {K : Subgroup σ.FiniteAdelicPoints}
    {R : Type*} [CommRing R] (ι : R →+* ℂ) (h : LevelHeckeAlgebra R K)
    {Φ : σ.FiniteAdelicPoints → ℂ} (hΦ : HasCompactSupport Φ) :
    HasCompactSupport (heckeConvolution ι h Φ) := by
  classical
  refine hasCompactSupport_of_finite_translates hΦ (h.1.support.image Quotient.out)
    (heckeConvolution ι h Φ) fun x hx => ?_
  have hterm : ∃ q ∈ h.1.support, Φ (q.out⁻¹ * x) ≠ 0 := by
    by_contra! hzero
    apply hx
    rw [heckeConvolution, Finsupp.sum]
    exact Finset.sum_eq_zero fun q hq => by rw [hzero q hq, mul_zero]
  obtain ⟨q, hq, hqΦ⟩ := hterm
  exact ⟨q.out, Finset.mem_image_of_mem _ hq, subset_tsupport Φ hqΦ⟩

end Langlands.Shimura.KottwitzGlobal
