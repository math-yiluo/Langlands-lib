import Langlands.Representation.Archimedean.FiniteSubgroupCharacterExtensionProof
import Langlands.Representation.RealReductive.CompactCentreDerivedSquareIntegrableStatement
import Langlands.Representation.RealReductive.FiniteCentralProductSquareIntegrableProof
import Langlands.Representation.RealReductive.Induction

/-! # Square-integrability in the compact-centre derived product -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private def fullSubgroupEquiv {H : Subgroup G} (h : H = ⊤) : H ≃ₜ* G where
  toFun := Subtype.val
  invFun x := ⟨x, h.symm ▸ Subgroup.mem_top x⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

/-- The square-integrable existence comparison for the compact-centre derived product. -/
theorem compactCentreDerivedSquareIntegrable :
    CompactCentreDerivedSquareIntegrableStatement.{u, v, w} R := by
  rintro ⟨P⟩ _ _ _ _ μ hμ
  let : μ.IsHaarMeasure := hμ
  let D := commutator G
  let T := centreIdentityComponent G
  let : CommGroup T :=
    { Subgroup.toGroup (centreIdentityComponent G) with
      mul_comm := fun x y =>
        Subtype.ext (Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center y.property) x) }
  let : CompactSpace T := P.torus_compact
  let : SecondCountableTopology G := R.secondCountableTopology
  let : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  let : MeasurableSpace P.derivedGroup.zeroGroup := borel P.derivedGroup.zeroGroup
  let : BorelSpace P.derivedGroup.zeroGroup := ⟨rfl⟩
  let eG := fullSubgroupEquiv P.target_zeroGroup
  let eD := fullSubgroupEquiv P.derived_zeroGroup
  obtain ⟨ν₀, τ, hν₀, _, hτ, hprod⟩ :=
    P.haar_product (μ.map eG.symm) (eG.symm.isHaarMeasure_map μ)
  let : ν₀.IsHaarMeasure := hν₀
  let : IsProbabilityMeasure τ := hτ
  let p : D × T →* G := derivedCentreMultiplication G
  let q : P.derivedGroup.zeroGroup × T → R.zeroGroup :=
    fun x => eG.symm (p (eD x.1, x.2))
  have heG : Measurable (eG : R.zeroGroup → G) := eG.continuous.measurable
  have heGs : Measurable (eG.symm : G → R.zeroGroup) := eG.symm.continuous.measurable
  have heD : Measurable (eD : P.derivedGroup.zeroGroup → D) := eD.continuous.measurable
  have hp : IsFiniteCentralCover p := P.finiteCentralCover
  have hpmeas : Measurable p := hp.isLocalHomeomorph.continuous.measurable
  have hqmeas : Measurable q :=
    heGs.comp (hpmeas.comp ((heD.comp measurable_fst).prodMk measurable_snd))
  have hinj : Function.Injective (fun d : D => p (d, 1)) := by
    intro d d' h
    change (d : G) * 1 = (d' : G) * 1 at h
    apply Subtype.ext
    simpa only [mul_one] using h
  let F := ((MonoidHom.snd D T).comp p.ker.subtype).range
  let : Finite p.ker := hp.finite_ker.to_subtype
  let : Finite F := (Set.finite_range ((MonoidHom.snd D T).comp p.ker.subtype)).to_subtype
  have hext (χ : F →* Circle) :
      ∃ ψ : T →ₜ* Circle, ψ.toMonoidHom.comp F.subtype = χ :=
    Archimedean.finiteSubgroupCharacterExtension 𝔸 T P.centralTorus.toUnits
      P.centralTorus.isEmbedding.continuous P.centralTorus.toUnits_injective F χ
  let ν := ν₀.map eD
  have hmap : (ν.prod τ).map p = μ := calc
    (ν.prod τ).map p = ((ν₀.prod τ).map (Prod.map eD id)).map p := by
      rw [← Measure.map_prod_map ν₀ τ heD measurable_id, Measure.map_id]
    _ = ((ν₀.prod τ).map q).map eG := by
      rw [Measure.map_map hpmeas (heD.prodMap measurable_id), Measure.map_map heG hqmeas]
      congr 1
    _ = μ := by
      change (ν₀.prod τ).map q = μ.map eG.symm at hprod
      rw [hprod, Measure.map_map heG heGs]
      simp only [Function.comp_def, eG.apply_symm_apply, Measure.map_id']
  exact ⟨ν, eD.isHaarMeasure_map ν₀,
    finiteCentralProductSquareIntegrable.{v, v, v, w} D T G p hp hinj hpmeas hext ν τ μ hτ hmap⟩

end Langlands.RealReductive
