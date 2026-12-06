import Langlands.Shimura.PEL.HarrisKottwitzFiniteTest
import Langlands.Shimura.PEL.HarrisKottwitzGeometricData

/-! # Normalized geometric data for the Harris finite Hecke test -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open NumberField _root_.Algebra MeasureTheory
open Langlands.Global Langlands.Shimura.LevelHecke Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel Langlands.Shimura.KottwitzReal

namespace Langlands.Shimura.KottwitzGlobal

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

local notation "σ" => D.rationalInvolution

include C in
/-- The product Haar measure and geometric side for a real packet average and the
finite Hecke test at a split level, with unit rational centralizer covolumes. -/
def heckeGeometricSide
    (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)
    (J : CompactOpenLevel (σ).FiniteAdelicPoints) (p : ℕ) [Fact p.Prime]
    {Lp : Subgroup ((σ).Points (FiniteCompletion ℚ (rationalPrimePlace p)))}
    {Kaway : Subgroup ((σ).PrimeToPoints p)}
    (hsplit : J.subgroup.map ((σ).finiteAdelicPointsSplit p
        (Fact.out : p.Prime).ne_zero).toMulEquiv.toMonoidHom =
      (Lp.comap ((σ).dividingLocalMap p
        ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway)
    {R : Type*} [CommRing R] (ι : R →+* ℂ)
    (h : LevelHeckeAlgebra R J.subgroup) (f : LevelHeckeAlgebra ℚ Lp)
    (μ₁ : Measure (normOne σ)) [μ₁.IsHaarMeasure]
    {χ : Subgroup.center ((σ).Points ℝ) →* ℂˣ} {m : ℕ}
    (fInf : Fin m → TestFunction σ χ) :
    Σ μH : {μH : Measure (QuotientPoints σ) // IsProductHaar σ μ₁ J.subgroup μH},
      {S : GeometricSide σ μH.val (packetAverage D fInf)
          (heckeConvolution ι h (splitLocalTest σ p Kaway f)) //
        ∀ i, S.rationalQuotientMeasure i Set.univ = 1} := by
  let μH := productHaarMeasure D C hdiv μ₁ J.subgroup J.openSubgroup.isOpen J.isCompact
  let : μH.val.IsHaarMeasure := μH.property.isHaarMeasure
  let : μH.val.IsMulRightInvariant := μH.property.isMulRightInvariant
  have hφ := hasCompactSupport_heckeConvolution ι h (hasCompactSupport_splitLocalTest J p hsplit f)
  let S := packetGeometricSide D C hdiv μH.val fInf _ hφ
  exact ⟨μH, S⟩

end Langlands.Shimura.KottwitzGlobal
