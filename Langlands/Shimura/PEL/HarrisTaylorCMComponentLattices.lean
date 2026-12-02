import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.PEL.HarrisTaylorCMCompactMultiplier
import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall
import Langlands.Shimura.Unitary.PositiveArithmeticFinite

/-! # Arithmetic subgroups of the complex Harris CM level -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)
  (t : HarrisRealGroup n (E →+* ℝ) C.distinguished)
  (g : D.rationalInvolution.FiniteAdelicPoints)

local notation "νℝ" => AlgebraInvolution.multiplier
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
local notation "G¹" => AlgebraInvolution.unitary
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
local notation "Kf" => CompactOpenLevel.subgroup (CompactOpenLevel.inverseOpposite U.obj)

/-- The multiplier-one rational elements that stabilize the finite-adelic class `g U`. -/
def cmHarrisRationalComponentGroup : Subgroup D.rationalInvolution.similitudes :=
  D.rationalInvolution.arithmeticSubgroup Kf g ⊓ D.rationalInvolution.multiplier.ker

omit [IsScalarTower E F A] in
/-- The membership conditions for the rational subgroup attached to `g`. -/
theorem mem_cmHarrisRationalComponentGroup (γ : D.rationalInvolution.similitudes) :
    γ ∈ cmHarrisRationalComponentGroup D U g ↔
      g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal γ * g ∈ Kf ∧
      D.rationalInvolution.multiplier γ = 1 :=
  and_congr AlgebraInvolution.mem_arithmeticSubgroup_iff Iff.rfl

omit [IsScalarTower E F A] in
/-- A positive rational multiplier of an element stabilizing `g U` is one. -/
theorem cmHarris_component_multiplier_eq_one (γ : D.rationalInvolution.similitudes)
    (hγ : g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal γ * g ∈ Kf)
    (hpos : 0 < (D.rationalInvolution.multiplier γ : ℚˣ).val) :
    D.rationalInvolution.multiplier γ = 1 := by
  let k := g⁻¹ * D.rationalInvolution.finiteAdelicDiagonal γ * g
  have hk : MulOpposite.op k ∈ U.obj.subgroup := by
    have h := (CompactOpenLevel.mem_inverseOpposite U.obj k⁻¹).mp ((Kf).inv_mem hγ)
    simpa only [inv_inv] using h
  apply Units.ext
  change (D.rationalInvolution.multiplier γ : ℚˣ).val = (1 : ℚ)
  rw [← abs_of_pos hpos]
  refine D.rationalInvolution.abs_multiplier_eq_one_of_mem_compact
    U.obj.subgroup U.obj.isCompact hk (D.rationalInvolution.multiplier γ) ?_
  change AlgebraInvolution.Points.multiplier D.rationalInvolution (Global.FiniteAdeles ℚ)
      k = _
  simp [k, AlgebraInvolution.finiteAdelicDiagonal]

omit [IsScalarTower E F A] in
/-- The rational subgroup is torsion-free by the local condition at the small level. -/
theorem cmHarrisRationalComponentGroup_torsionFree :
    IsMulTorsionFree (cmHarrisRationalComponentGroup D U g) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun γ hγ hfin => hγ ?_
  obtain ⟨v, hsmall⟩ := U.property
  let σ := D.rationalInvolution
  let k := (MulAut.conj g⁻¹) (σ.finiteAdelicDiagonal γ.val)
  have hk : k ∈ Kf := by
    simpa only [k, MulAut.conj_apply, inv_inv] using
      ((mem_cmHarrisRationalComponentGroup D U g γ.val).mp γ.property).1
  have hop : MulOpposite.op k ∈ U.obj.subgroup := by
    have h := (CompactOpenLevel.mem_inverseOpposite U.obj k⁻¹).mp ((Kf).inv_mem hk)
    simpa only [inv_inv] using h
  let f := σ.finiteLocalMap v
  have hfinγ : IsOfFinOrder γ.val :=
    (cmHarrisRationalComponentGroup D U g).subtype.isOfFinOrder hfin
  have hfinK : IsOfFinOrder k :=
    ((MulAut.conj g⁻¹).toMonoidHom.comp σ.finiteAdelicDiagonal).isOfFinOrder hfinγ
  have hloc : f k = 1 :=
    hsmall (MulOpposite.op k) hop (f.toMonoidHom.isOfFinOrder hfinK)
  apply Subtype.ext
  change γ.val = (1 : σ.similitudes)
  apply σ.diagonalPoints_injective (Global.FiniteCompletion ℚ v)
  rw [← σ.finiteLocalMap_diagonal, map_one]
  change f (σ.finiteAdelicDiagonal γ.val) = 1
  let c := MulAut.conj ((f g)⁻¹)
  have hc : c (f (σ.finiteAdelicDiagonal γ.val)) = 1 := by
    change (f g)⁻¹ * f (σ.finiteAdelicDiagonal γ.val) * ((f g)⁻¹)⁻¹ = 1
    simpa only [k, MulAut.conj_apply, inv_inv, map_mul, map_inv] using hloc
  exact c.injective (hc.trans (map_one c).symm)

private def cmHarrisRealComponentKernelMap :
    cmHarrisRationalComponentGroup D U g →* MonoidHom.ker νℝ :=
  (((MulAut.conj t⁻¹).toMonoidHom.comp C.rationalMap).comp
    (cmHarrisRationalComponentGroup D U g).subtype).codRestrict (MonoidHom.ker νℝ) fun γ => by
      have hγ := ((mem_cmHarrisRationalComponentGroup D U g γ.val).mp γ.property).2
      change νℝ (t⁻¹ * C.rationalMap γ.val * (t⁻¹)⁻¹) = 1
      simp [hγ, mul_assoc]

/-- The archimedean embedding of the rational subgroup in the multiplier-one group, with
conjugation by `t⁻¹` for the domain represented by `t`. -/
def cmHarrisRealComponentMap :
    cmHarrisRationalComponentGroup D U g →* G¹ :=
  (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryEquivKernel.symm.toMonoidHom.comp
    (cmHarrisRealComponentKernelMap D C U t g)

omit [IsScalarTower E F A] in
/-- The norm-one image maps back to the conjugate of the original rational point. -/
theorem cmHarrisRealComponentMap_inclusion (γ : cmHarrisRationalComponentGroup D U g) :
    (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion
        (cmHarrisRealComponentMap D C U t g γ) = t⁻¹ * C.rationalMap γ.val * t := by
  let σ := harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
  have h := congrArg Subtype.val
    (σ.unitaryEquivKernel.apply_symm_apply (cmHarrisRealComponentKernelMap D C U t g γ))
  change σ.unitaryInclusion (cmHarrisRealComponentMap D C U t g γ) =
    t⁻¹ * C.rationalMap γ.val * (t⁻¹)⁻¹ at h
  simpa only [inv_inv] using h

/-- The archimedean embedding of the rational subgroup is injective. -/
theorem cmHarrisRealComponentMap_injective : Function.Injective (cmHarrisRealComponentMap D C U t g) := by
  intro γ δ h
  have e := congrArg
    ((harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished).unitaryInclusion) h
  simp only [cmHarrisRealComponentMap_inclusion, mul_right_cancel_iff, mul_left_cancel_iff] at e
  apply Subtype.ext
  have e' : Function.Injective C.rationalMap := by
    rw [← C.realSimilitudesEquiv_diagonal D.totallyRealBasis]
    exact (C.realSimilitudesEquiv D.totallyRealBasis).injective.comp
      (D.rationalInvolution.diagonalPoints_injective ℝ)
  exact e' e

/-- The actual norm-one subgroup acting on `G¹ / K_c` for the representatives `(t,g)`. -/
def cmHarrisComponentLattice : Subgroup G¹ :=
  (cmHarrisRealComponentMap D C U t g).range

/-- The norm-one subgroup is torsion-free. -/
theorem cmHarrisComponentLattice_torsionFree : IsMulTorsionFree (cmHarrisComponentLattice D C U t g) := by
  have := cmHarrisRationalComponentGroup_torsionFree D U g
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun δ hδ hfin => hδ ?_
  obtain ⟨γ, hγ⟩ := δ.property
  let f := (cmHarrisRealComponentMap D C U t g).codRestrict
    (cmHarrisComponentLattice D C U t g) fun x => ⟨x, rfl⟩
  have hinj : Function.Injective f :=
    fun x y h => cmHarrisRealComponentMap_injective D C U t g (congrArg Subtype.val h)
  have he : f γ = δ := Subtype.ext hγ
  have hγ' : IsOfFinOrder γ :=
    (hinj.isOfFinOrder_iff (f := f)).mp (by rwa [he])
  rw [← he, (isOfFinOrder_iff_eq_one γ).mp hγ', map_one]

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
