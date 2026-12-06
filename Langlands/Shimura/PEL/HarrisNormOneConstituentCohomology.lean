import Langlands.Representation.Archimedean.RelativeCohomologyTensorCoefficients
import Langlands.Shimura.PEL.HarrisNormOneConstituentFinitePart

/-! # Cohomology of multiplier-one constituents -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

local notation "U" => normOneUnitary D.rationalInvolution

namespace RealRepresentation

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem nontrivial_cohomology_of_sum_comp
    {K 𝔤 V₀ V₁ V₂ : Type*} [Group K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (B : HarishChandraPair K 𝔤)
    {σ₀ : Representation ℂ K V₀} {τ₀ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V₀}
    {σ₁ : Representation ℂ K V₁} {τ₁ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V₁}
    {σ₂ : Representation ℂ K V₂} {τ₂ : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V₂}
    (f₁ : coefficientIntertwiners σ₀ τ₀ σ₁ τ₁) (g₁ : coefficientIntertwiners σ₁ τ₁ σ₀ τ₀)
    (f₂ : coefficientIntertwiners σ₀ τ₀ σ₂ τ₂) (g₂ : coefficientIntertwiners σ₂ τ₂ σ₀ τ₀)
    (hsum : g₁.1.comp f₁.1 + g₂.1.comp f₂.1 = LinearMap.id)
    (q : ℕ) (hq : Nontrivial (B.cohomology σ₀ τ₀ q)) :
    Nontrivial (B.cohomology σ₁ τ₁ q) ∨ Nontrivial (B.cohomology σ₂ τ₂ q) := by
  classical
  by_contra h
  have := not_nontrivial_iff_subsingleton.mp (not_or.mp h).1
  have := not_nontrivial_iff_subsingleton.mp (not_or.mp h).2
  let p₁ := coefficientIntertwinersComp f₁ g₁
  let p₂ := coefficientIntertwinersComp f₂ g₂
  have h : p₁ + p₂ = coefficientIntertwinersId σ₀ τ₀ := Subtype.ext hsum
  let H := B.cohomologyMapLinear (ρV := σ₀) (πV := τ₀) (ρW := σ₀) (πW := τ₀) q
  have hmaps : B.cohomologyMap p₁ q + B.cohomologyMap p₂ q = LinearMap.id :=
    ((H.map_add p₁ p₂).symm.trans (congrArg H h)).trans (B.cohomologyMap_id q)
  obtain ⟨z, hz⟩ := exists_ne (0 : B.cohomology σ₀ τ₀ q)
  have h₁ : B.cohomologyMap f₁ q z = 0 := Subsingleton.elim _ _
  have h₂ : B.cohomologyMap f₂ q z = 0 := Subsingleton.elim _ _
  have he : 0 = z := by
    simpa only [p₁, p₂, cohomologyMap_comp, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, h₁, h₂, map_zero, add_zero] using LinearMap.congr_fun hmaps z
  exact hz he.symm

variable {P : RealRepresentation.{u,v,w,h} D C}
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hP : P.IsUnitaryOnNormOne)

namespace NormOneUnitarySubspace

variable (V : P.NormOneUnitarySubspace)

private abbrev compactAction :=
  (V.finiteSubrepresentation hχ hP).toRepresentation

private def projectionToFinite :
    coefficientIntertwiners P.compactAction P.lie (V.compactAction hχ hP) (V.finiteLie hχ hP) :=
  ⟨(V.finiteProjection hχ hP).codRestrict _ (V.finiteProjection_mem hχ hP),
    mem_coefficientIntertwiners.mpr
      ⟨fun k x => Subtype.ext (V.finiteProjection_commutes_compact hχ hP k x),
        fun X x => Subtype.ext (V.finiteProjection_commutes_lie hχ hP X x)⟩⟩

private def finiteInclusion :
    coefficientIntertwiners (V.compactAction hχ hP) (V.finiteLie hχ hP) P.compactAction P.lie :=
  ⟨(V.finiteSubrepresentation hχ hP).toSubmodule.subtype,
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

variable (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Relative cohomology with the original Harris pair on the finite vectors of the subspace. -/
abbrev relativeCohomology (q : ℕ) :=
  (D.archimedeanPair C).tensorCohomology (V.compactAction hχ hP) (V.finiteLie hχ hP)
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) q

private theorem nontrivial_cohomology_of_carrier_eq_top
    (hV : V.carrier = ⊤) (q : ℕ)
    (hq : Nontrivial (KottwitzReal.relativeCohomology D C ρ P q)) :
    Nontrivial (V.relativeCohomology hχ hP ρ q) := by
  have hcomp : (V.finiteInclusion hχ hP).1.comp (V.projectionToFinite hχ hP).1 = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change V.projection x.val = x.val
    apply Submodule.starProjection_eq_self_iff.mpr
    rw [hV]
    exact Submodule.mem_top
  let f := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V.projectionToFinite hχ hP)
  let g := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V.finiteInclusion hχ hP)
  have ht : g.1.comp f.1 = LinearMap.id :=
    tensorRightCoefficientIntertwiners_retraction _ _ _ _ hcomp
  exact ((D.archimedeanPair C).cohomologyMap_injective_of_retraction f g ht q).nontrivial

private theorem nontrivial_cohomology_or_orthogonal
    (q : ℕ) (hq : Nontrivial (KottwitzReal.relativeCohomology D C ρ P q)) :
    Nontrivial (V.relativeCohomology hχ hP ρ q) ∨
      Nontrivial ((V.orthogonal hP).relativeCohomology hχ hP ρ q) := by
  let V' := V.orthogonal hP
  let f := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V.projectionToFinite hχ hP)
  let g := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V.finiteInclusion hχ hP)
  let f' := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V'.projectionToFinite hχ hP)
  let g' := tensorRightCoefficientIntertwiners
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) (V'.finiteInclusion hχ hP)
  refine nontrivial_cohomology_of_sum_comp
    (V₀ := ↥P.finitePart.toSubmodule ⊗[ℂ] (ℂ ⊗[L] W))
    (V₁ := ↥(V.finiteSubrepresentation hχ hP).toSubmodule ⊗[ℂ] (ℂ ⊗[L] W))
    (V₂ := ↥(V'.finiteSubrepresentation hχ hP).toSubmodule ⊗[ℂ] (ℂ ⊗[L] W))
    (D.archimedeanPair C) f g f' g' ?_ q hq
  apply TensorProduct.ext'
  intro x y
  change (V.finiteProjection hχ hP x) ⊗ₜ[ℂ] y +
    (V'.finiteProjection hχ hP x) ⊗ₜ[ℂ] y = x ⊗ₜ[ℂ] y
  rw [← TensorProduct.add_tmul, V.finiteProjection_add_orthogonal hχ hP x]

end NormOneUnitarySubspace

/-- An irreducible multiplier-one Hilbert subspace carries nonzero cohomology with
the finite-vector actions of the original Harris pair. -/
theorem exists_normOneUnitarySubspace_irreducible_cohomology
    (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    (q : ℕ) (hq : Nontrivial (relativeCohomology D C ρ P q)) :
    ∃ V : P.NormOneUnitarySubspace,
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.normOneUnitaryAction) V.carrier ∧
      Nontrivial (V.relativeCohomology hχ hP ρ q) := by
  have hirr := P.isTopologicallyIrreducible_normOne hχ
  have hrestrict : IsTopologicallyIrreducible P.normOneUnitaryAction ∨
      Nonempty (UnitaryIndexTwoSplitting P.normOneAction U) := by
    rcases normOneUnitary_eq_top_or_index_eq_two D.rationalInvolution with htop | htwo
    · refine Or.inl ⟨hirr.1, fun M hM hstable => hirr.2 M hM ?_⟩
      intro g x hx
      exact hstable ⟨g, by rw [htop]; exact Subgroup.mem_top g⟩ x hx
    · exact irreducible_or_unitaryIndexTwoSplitting P.normOneAction U htwo hP hirr
  rcases hrestrict with hU | hS
  · let V : P.NormOneUnitarySubspace := ⟨⊤, isClosed_univ, fun _ _ _ => Submodule.mem_top⟩
    have := hU.1
    refine ⟨V, ⟨V.closed, top_ne_bot, V.invariant, ?_⟩,
      V.nontrivial_cohomology_of_carrier_eq_top hχ hP ρ rfl q hq⟩
    exact fun M _ hM hstable => hU.2 M hM hstable
  · rcases hS with ⟨S⟩
    let V : P.NormOneUnitarySubspace :=
      ⟨S.summand, S.irreducible_summand.1, S.irreducible_summand.2.2.1⟩
    rcases V.nontrivial_cohomology_or_orthogonal hχ hP ρ q hq with hV | hV'
    · exact ⟨V, S.irreducible_summand, hV⟩
    · exact ⟨V.orthogonal hP, S.irreducible_orthogonal, hV'⟩

end RealRepresentation

end Langlands.Shimura.KottwitzReal
