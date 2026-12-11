import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.CartanRegularCurve
import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.EllipticCartanPhase
import Langlands.Representation.RealReductive.HermitianEllipticRegularStatement

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

private theorem coefficient_mem_realKAlgebra (f : ℂ →ₗ[ℝ] ℝ)
    {E : R.complexLieAlgebra} (hE : E ∈ R.kAlgebra) :
    R.complexLieAlgebraCoefficient f E ∈ R.realKAlgebra := by
  obtain ⟨T, rfl⟩ := hE
  induction T using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, RealReductiveGroup.complexLieAlgebraCoefficient_tmul]
    exact R.realKAlgebra.smul_mem (f z) X.property
  | add T U hT hU => simpa only [map_add] using R.realKAlgebra.add_mem hT hU

private theorem exists_compactCartan_of_hermitianGrading
    (Hg : HermitianGrading R.harishChandraPair) :
    ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan t := by
  obtain ⟨U, V, hUV⟩ := R.exists_eq_one_tmul_add_I_tmul Hg.element
  have hElem : Hg.element ∈ R.kAlgebra := Hg.element_mem_kAlgebra
  have hU : U ∈ R.realKAlgebra := by
    simpa [hUV] using coefficient_mem_realKAlgebra R Complex.reLm hElem
  have hV : V ∈ R.realKAlgebra := by
    simpa [hUV] using coefficient_mem_realKAlgebra R Complex.imLm hElem
  have hbracket (X : R.lieAlgebra) :
      ⁅Hg.element, (1 : ℂ) ⊗ₜ[ℝ] X⁆ =
        (1 : ℂ) ⊗ₜ[ℝ] ⁅U, X⁆ + Complex.I ⊗ₜ[ℝ] ⁅V, X⁆ := by
    rw [hUV, add_lie, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, mul_one, mul_one]
  have hcentral {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra) : ⁅U, X⁆ = 0 ∧ ⁅V, X⁆ = 0 := by
    have hXc : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.kAlgebra :=
      Submodule.tmul_mem_baseChange_of_mem _ hX
    have h := (Hg.mem_kAlgebra_iff _).mp hXc
    rw [hbracket] at h
    exact ⟨by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h,
      by simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) h⟩
  let c := (LieAlgebra.center ℝ R.realKAlgebra).toLieSubalgebra.map R.realKAlgebra.incl
  have hmem {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra)
      (hc : ∀ Y ∈ R.realKAlgebra, ⁅X, Y⁆ = 0) : X ∈ c := by
    refine ⟨⟨X, hX⟩, (LieModule.mem_maxTrivSubmodule _ _ _ _).mpr ?_, rfl⟩
    intro Y
    apply Subtype.ext
    change ⁅(Y : R.lieAlgebra), X⁆ = 0
    rw [← lie_skew (Y : R.lieAlgebra) X, hc _ Y.property, neg_zero]
  have hle : c ≤ R.realKAlgebra := by
    rintro X ⟨Y, _, hY⟩
    exact hY ▸ Y.property
  have hc : ∀ X ∈ c, ∀ Y ∈ c, ⁅X, Y⁆ = 0 := by
    rintro _ ⟨X, _, rfl⟩ _ ⟨Y, hY, rfl⟩
    exact congrArg (fun Z : R.realKAlgebra => (Z : R.lieAlgebra))
      ((LieModule.mem_maxTrivSubmodule _ _ _ Y).mp hY X)
  have hd : ∀ X ∈ c, R.daggerLie X ∈ c := by
    intro X hX
    have h : R.daggerLie X = -X := Subtype.ext (R.mem_realKAlgebra.mp (hle hX))
    rw [h]
    exact c.neg_mem hX
  obtain ⟨t, ht, hct⟩ := R.exists_cartan_of_abelian_of_dagger_stable hc hd
  have hUt : U ∈ t := hct (hmem hU fun _ hX => (hcentral hX).1)
  have hVt : V ∈ t := hct (hmem hV fun _ hX => (hcentral hX).2)
  refine ⟨t, ht, ?_⟩
  intro X hX
  have hcomm {Y : R.lieAlgebra} (hY : Y ∈ t) : ⁅Y, X⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_cartan ht hY hX).eq)
  have hXc : (1 : ℂ) ⊗ₜ[ℝ] X ∈ R.kAlgebra := (Hg.mem_kAlgebra_iff _).mpr (by
    simp [hbracket, hcomm hUt, hcomm hVt])
  simpa using coefficient_mem_realKAlgebra R Complex.reLm hXc

theorem hermitianEllipticRegular : HermitianEllipticRegularStatement R := by
  intro hR ⟨Hg⟩
  obtain ⟨t, ht⟩ := exists_compactCartan_of_hermitianGrading R Hg
  obtain ⟨γ, _, hreg⟩ := R.exists_isRegular_mem_cartanSubgroup_connectedComponent
    hR ht.1 (1 : R.cartanSubgroup t)
  refine ⟨((γ : R.zeroGroup) : G), hreg, ?_⟩
  have ht_fixed := R.eq_fixedSubalgebra_of_mem_cartanSubgroup hR hreg ht.1 γ.property
  have hcompact := RealReductiveGroup.isCompact_cartanSubgroup_of_isEllipticCartan
    (connectedRealPointsInnerType 𝔸 G R hR) ht.isEllipticCartan
  let C := Subgroup.centralizer ({(γ : R.zeroGroup)} : Set R.zeroGroup)
  have hle : R.cartanSubgroup t ≤ C := by
    intro x hx
    exact Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR ht.1 hx γ.property).eq
  have hindex : (R.cartanSubgroup t).relIndex C ≠ 0 := by
    rw [ht_fixed]
    exact R.relIndex_cartanSubgroup_fixedSubalgebra_ne_zero hR hreg
  let Q := C ⧸ (R.cartanSubgroup t).subgroupOf C
  let : Finite Q := Subgroup.index_ne_zero_iff_finite.mp hindex
  let coset (q : Q) : Set G :=
    (fun y : R.zeroGroup => (((q.out : C) : R.zeroGroup) : G) * (y : G)) ''
      (R.cartanSubgroup t : Set R.zeroGroup)
  have hcover :
      ((Subgroup.centralizer ({((γ : R.zeroGroup) : G)} : Set G) ⊓ R.zeroGroup :
        Subgroup G) : Set G) = ⋃ q, coset q := by
    ext x
    constructor
    · rintro ⟨hcomm, hz⟩
      let z : R.zeroGroup := ⟨x, hz⟩
      have hzc : z ∈ C := Subgroup.mem_centralizer_singleton_iff.mpr
        (Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp hcomm))
      let w : C := ⟨z, hzc⟩
      let q : Q := QuotientGroup.mk w
      have hq : q.out⁻¹ * w ∈ (R.cartanSubgroup t).subgroupOf C :=
        QuotientGroup.eq.mp (Quotient.out_eq' q)
      exact Set.mem_iUnion.mpr ⟨q, ⟨(q.out⁻¹ * w : C), hq,
        congrArg (fun c : C => ((c : R.zeroGroup) : G)) (mul_inv_cancel_left q.out w)⟩⟩
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨q, y, hy, rfl⟩
      have hC := C.mul_mem q.out.property (hle hy)
      exact ⟨Subgroup.mem_centralizer_singleton_iff.mpr
          (congrArg (fun z : R.zeroGroup => (z : G))
            (Subgroup.mem_centralizer_singleton_iff.mp hC)),
        R.zeroGroup.mul_mem ((q.out : C) : R.zeroGroup).property y.property⟩
  rw [hcover]
  exact isCompact_iUnion fun q => hcompact.image (continuous_const.mul continuous_subtype_val)

end Langlands.RealReductive
