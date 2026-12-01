import Langlands.BushnellKutzko.GLMaximalSimpleTypeLabelBoundStatement
import Langlands.BushnellKutzko.MaximalSimpleTypeLevelZero
import Langlands.BushnellKutzko.MaximalTypeCuspidalLabels
import Langlands.BushnellKutzko.PairConjugacyEquivalences
import Langlands.BushnellKutzko.SimpleStratumLabelReduction

/-! # Level-zero labels for maximal simple types -/

noncomputable section

open ValuativeRel Langlands.FiniteGeneralLinear

namespace Langlands.BushnellKutzko

universe uF uρ

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {N : ℕ}

local notation "V" => (Fin N → F)
local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ
local notation "Jstd" => IntegralMatrices.subgroup 𝒪[F] F N

private def standardReduction : glSubgroupToAut Jstd →* GeneralLinear N 𝓀[F] :=
  (IntegralMatrices.reduction (IsFractionRing.injective 𝒪[F] F)).comp
    (glSubgroupToAutEquiv Jstd).symm.toMonoidHom

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem matrixEquiv_toLin [IsFractionRing 𝒪[F] F]
    (L : LatticeChain 𝒪[F] F V) (a : Module.Basis (Fin N) 𝒪[F] (L.lattice 0))
    (u : G) : Matrix.GeneralLinearGroup.toLin (L.matrixEquiv a u) =
      LinearMap.GeneralLinearGroup.ofLinearEquiv (L.extendedBasis a).equivFun * u *
        (LinearMap.GeneralLinearGroup.ofLinearEquiv (L.extendedBasis a).equivFun)⁻¹ := by
  let B := L.extendedBasis a
  apply Units.ext
  apply LinearMap.ext
  intro v
  change (LinearMap.toMatrix B B (u : A)).mulVec v = B.equivFun ((u : A) (B.equivFun.symm v))
  have h := LinearMap.toMatrix_mulVec_repr B B (u : A) (B.equivFun.symm v)
  change (LinearMap.toMatrix B B (u : A)).mulVec (B.equivFun (B.equivFun.symm v)) =
    B.equivFun ((u : A) (B.equivFun.symm v)) at h
  rwa [LinearEquiv.apply_symm_apply] at h

private theorem exists_standard_cuspidal (x : glMaximalLevelZeroSimpleTypes.{uF, uρ} N F) :
    ∃ c : CuspidalRep.{uF, 0} N 𝓀[F],
      AreConjugatePairs (glRepresentationToAut x.val.2) (c.obj.ρ.comp standardReduction) := by
  obtain ⟨L, _, hL, f, d, σ, hσ, hc, b, φ, hφ, _, hp⟩ := x.property
  obtain ⟨a, ha⟩ := L.exists_basis_lift_layerZero hL.symm (b 0)
  have hN : f = N := by
    have H := Module.finrank_eq_card_basis (L.extendedBasis a)
    simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using H.symm
  subst f
  refine ⟨CuspidalRep.of σ hσ hc, ?_⟩
  obtain ⟨hJ, ⟨e⟩⟩ := hp
  let c := MulEquiv.subgroupCongr hJ
  let ε := L.latticeMatrixEquiv a hL.symm
  let g := LinearMap.GeneralLinearGroup.ofLinearEquiv (L.extendedBasis a).equivFun
  let e' := e.trans (tensorPowerOneEquiv σ φ)
  have hr := L.layerReduction_eq_matrix_reduction a hL.symm b ha φ hφ
  refine areConjugatePairs_iff_intertwining_equiv.mpr
    ⟨g, c.trans (ε.trans (glSubgroupToAutEquiv Jstd)), e'.toLinearEquiv, ?_, ?_⟩
  · intro j
    change Matrix.GeneralLinearGroup.toLin (ε (c j) : GeneralLinear N F) = g * j * g⁻¹
    rw [L.coe_latticeMatrixEquiv, matrixEquiv_toLin]
    rfl
  · intro j w
    have he := Representation.IntertwiningMap.isIntertwining _ _ e'.toIntertwiningMap (c j) w
    rw [← Representation.Equiv.toLinearEquiv_apply, ← Representation.Equiv.toLinearEquiv_apply] at he
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, show MulEquiv.subgroupCongr hJ = c
      from rfl, MulEquiv.symm_apply_apply, hr] at he
    change e'.toLinearEquiv (glRepresentationToAut x.val.2 j w) =
      σ (standardReduction (glSubgroupToAutEquiv Jstd (ε (c j)))) (e'.toLinearEquiv w)
    simpa only [standardReduction, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply] using he

/-- The reduction of the standard integral matrix subgroup provides level-zero labels for
maximal simple types, with conjugate pairs in every fiber. -/
theorem exists_maximalLevelZeroLabelMap (hN : 1 ≤ N) :
    let T₀ := glMaximalLevelZeroSimpleTypes.{uF, uρ} N F
    ∃ L₀ : T₀ → degenerateLabelSet N (Nat.card 𝓀[F]),
      ∀ x₁ x₂ : T₀, L₀ x₁ = L₀ x₂ →
        AreConjugatePairs x₁.val.2.representation x₂.val.2.representation := by
  intro T₀
  have hq := SimpleStratumLabel.isPrimePow_natCard_residueField (F := F)
  obtain ⟨i⟩ := exists_cuspidalLabelEmbedding.{uF, 0} (k := 𝓀[F]) hN hq 1 (by simp)
  choose C hC using fun x : T₀ => exists_standard_cuspidal x
  let L₀ (x : T₀) : degenerateLabelSet N (Nat.card 𝓀[F]) :=
    ⟨(i (C x).isoClass).val, hq, (i (C x).isoClass).property⟩
  refine ⟨L₀, fun x y h => ?_⟩
  have hl := congrArg (fun z : degenerateLabelSet N (Nat.card 𝓀[F]) => z.val) h
  have he : (C x).isoClass = (C y).isoClass := i.injective (Subtype.ext hl)
  obtain ⟨e⟩ := ((C x).isoClass_eq_iff (C y)).mp he
  have hxy : IsPairIsomorphic ((C x).obj.ρ.comp standardReduction)
      ((C y).obj.ρ.comp standardReduction) := ⟨rfl, ⟨equivComp e _⟩⟩
  exact areConjugatePairs_of_glRepresentationToAut
    ((hC x).trans (hxy.areConjugatePairs.trans (hC y).symm))

end Langlands.BushnellKutzko
