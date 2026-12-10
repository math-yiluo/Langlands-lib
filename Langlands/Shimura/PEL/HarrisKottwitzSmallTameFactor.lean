import Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport
import Langlands.Shimura.PEL.HarrisKottwitzProductRepresentation
import Langlands.Shimura.SplitLevelSubgroups

/-! # The small tame factor of a split Harris level -/

noncomputable section

open NumberField CategoryTheory Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CompactOpenLevel Langlands.Shimura.KottwitzUnramified
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open private mem_level_iff from Langlands.Shimura.PEL.HarrisKottwitzHeckeSupport

set_option autoImplicit false
set_option Elab.async false
set_option hygiene false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Module.Finite ℚ A]
variable {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
variable [Algebra.IsQuadraticExtension ℚ L] [Algebra L F] {τ₀ : L →+* ℂ}
variable {C : HarrisSignatureCharts D.toSecondKindInvolution n
  (harrisCMSection E (algebraMap L F) τ₀)}
variable {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}

local notation "σ" => D.rationalInvolution
local notation "e" => (σ).finiteAdelicPointsSplit p (Fact.out : p.Prime).ne_zero
local notation "vp" => (⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ :
  {v : Global.FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal})

/-- A split rational level small at a place away from `p` is the product of its
specified hyperspecial factor and a sufficiently small tame level. -/
theorem exists_smallTameFactor_of_split (U : SmallCMLevel D)
    (Kp : PrimeLocalHyperspecialLevel D C p Dat) (w : PrimeToFinitePlace p)
    (hw : (σ).LevelSmallAt U.obj w.1) {Kaway : Subgroup ((σ).PrimeToPoints p)}
    (hsplit : (inverseOpposite U.obj).subgroup.map (e).toMulEquiv.toMonoidHom =
      (Kp.level.subgroup.comap ((σ).dividingLocalMap p vp).toMonoidHom).prod Kaway) :
    ∃ V : SmallTameLevel D p, (inverseOpposite V.obj).subgroup = Kaway ∧
      Kp.smallProductLevelFunctor.obj V = U := by
  let J := inverseOpposite U.obj
  let V := awayProjectionLevel e J
  have hinsert (x : (σ).PrimeToPoints p) :
      (e).symm (1, x) ∈ J.subgroup ↔ x ∈ Kaway := by
    rw [← Subgroup.mem_map_iff_mem (f := (e).toMulEquiv.toMonoidHom) (e).injective]
    change (e) ((e).symm (1, x)) ∈ J.subgroup.map (e).toMulEquiv.toMonoidHom ↔ x ∈ Kaway
    rw [hsplit, ContinuousMulEquiv.apply_symm_apply]
    change (σ).dividingLocalMap p vp 1 ∈ Kp.level.subgroup ∧ x ∈ Kaway ↔ x ∈ Kaway
    rw [map_one]
    exact and_iff_right Kp.level.subgroup.one_mem
  have hV : V.subgroup = Kaway := by
    ext x
    constructor
    · rintro ⟨g, hg, rfl⟩
      have h : (e) g ∈ J.subgroup.map (e).toMulEquiv.toMonoidHom := ⟨g, hg, rfl⟩
      rw [hsplit] at h
      exact h.2
    · intro hx
      refine ⟨(e).symm (1, x), (hinsert x).mpr hx, ?_⟩
      change ((e) ((e).symm (1, x))).2 = x
      rw [ContinuousMulEquiv.apply_symm_apply]
  have hmem_op (g : (σ).FiniteAdelicPoints) :
      MulOpposite.op g ∈ U.obj.subgroup ↔ g ∈ J.subgroup := by
    change MulOpposite.op g ∈ U.obj.subgroup ↔ g ∈ (inverseOpposite U.obj).subgroup
    rw [mem_inverseOpposite, MulOpposite.op_inv, Subgroup.inv_mem_iff]
  have hsmall : (σ).PrimeToLevelSufficientlySmall p V.op := by
    refine ⟨w, ?_⟩
    rw [AlgebraInvolution.primeToLevelSmallAt_op_iff]
    intro x hx hfin
    let g := (e).symm (1, x)
    have hg : g ∈ J.subgroup := (hinsert x).mpr (hV ▸ hx)
    have hloc := DefiniteForms.primeToLocalMap_finiteAdelicPointsSplit σ
      (Fact.out : p.Prime).ne_zero w g
    rw [show (e) g = (1, x) from (e).apply_symm_apply _] at hloc
    change DefiniteForms.primeToLocalMap σ p w x = (σ).finiteLocalMap w.1 g at hloc
    rw [hloc] at hfin ⊢
    exact hw (MulOpposite.op g) ((hmem_op g).mpr hg) hfin
  refine ⟨⟨V.op, hsmall⟩, ?_, ?_⟩
  · ext x
    rw [mem_inverseOpposite]
    change x⁻¹ ∈ V.subgroup ↔ x ∈ Kaway
    rw [Subgroup.inv_mem_iff, hV]
  · apply ObjectProperty.FullSubcategory.ext
    change Kp.productLevelFunctor.obj V.op = U.obj
    rw [PrimeLocalHyperspecialLevel.productLevelFunctor_obj_op]
    apply CompactOpenLevel.ext
    ext x
    change x.unop ∈ ((σ).primeAdelicLevel p Fact.out vp Kp.level V).subgroup ↔
      MulOpposite.op x.unop ∈ U.obj.subgroup
    rw [hmem_op, (σ).mem_primeAdelicLevel, hV,
      mem_level_iff σ J p hsplit, localSplit_apply_fst]
    rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
