import Langlands.Representation.Unitary.Restriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockSmoothVectors
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockMatrixCoefficientReduction
import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.RealReductive.InnerTypeProof
import Langlands.Representation.RealReductive.Instances.GLRealConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.GLComplexConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.GeneralLinearStructureProof

/-!
# Matrix coefficients of the blocks from unitary globalization and analyticity

`blockMatrixCoefficientReduction` proves `BlockMatrixCoefficientReductionStatement`: unitary
globalization (`UnitaryGlobalizationStatement`) and the determination of `K`-finite,
`Z(𝔤_ℂ)`-finite matrix coefficients (`AnalyticMatrixCoefficientStatement`) imply
`BlockMatrixCoefficientStatement` for the blocks of `GL_n(ℝ)` and `GL_n(ℂ)`. For one block
(`Block.matrixCoefficient_of_globalization`), (i) comes from admissibility alone; unitary
globalization gives a unitary representation `H` and an isometry `e` from the block, and the
determination of coefficients, applied against the right regular representation on continuous
functions, gives `⟨e u, H(x) e v⟩ = Λ_{θ_u}(R(x) v)` (`Block.exists_unitary_coefficient`), from
which (ii) follows by unitarity and (iii) by the Cauchy–Schwarz inequality. See the paired
Markdown.
-/

noncomputable section

open scoped TensorProduct InnerProductSpace ComplexConjugate
open MeasureTheory

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive

section Transport

variable {𝔸 : Type} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

open Langlands.Archimedean.HarishChandraPair in
/-- `Z(𝔤_ℂ)`-finiteness is preserved by transport along a linear isomorphism. -/
theorem isEnvelopingCenterFinite_transport {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    (e : V ≃ₗ[ℂ] W) {v : V} (hv : IsEnvelopingCenterFinite R π v) :
    IsEnvelopingCenterFinite R (transportLie e π) (e v) := by
  have hsp : Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
      UniversalEnvelopingAlgebra.lift ℂ (transportLie e π)
        (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (e v)) =
      (Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
        UniversalEnvelopingAlgebra.lift ℂ π
          (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) v)).map e.toLinearMap := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 2
    funext z
    simp [lift_transportLie_apply]
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
      UniversalEnvelopingAlgebra.lift ℂ π
        (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) v)) := hv
  unfold IsEnvelopingCenterFinite
  rw [hsp]
  infer_instance

open Langlands.Archimedean.HarishChandraPair in
/-- The `(𝔤_ℂ, K)`-module transported to the smooth `K`-finite vectors of a unitary
globalization is the Harish-Chandra module of the globalization. -/
theorem isHarishChandraModuleOf_transport {ρ : Representation ℂ R.maximalCompact V}
    {π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} (hGK : R.IsGKModule ρ π)
    {b : Langlands.InvariantPositiveForm ρ} {H : HilbertRepresentation.{0, 0} G}
    {e : V ≃ₗ[ℂ] harishChandraSpace R H.toFrechet} (hH : IsUnitaryGlobalization R ρ π b H e) :
    IsHarishChandraModuleOf R H.toFrechet (Langlands.Clifford.transportRep e ρ) (transportLie e π) := by
  refine ⟨fun k x => ?_, fun X x => ?_, isGKModule_transport _ hGK e⟩
  · rw [transportRep_apply, hH.2.1, LinearEquiv.apply_symm_apply]
  · rw [transportLie_apply, hH.2.2.1, LinearEquiv.apply_symm_apply]

end Transport

end Langlands.RealReductive

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.RealReductive

local instance unitaryCompactSpaceBMR {F : Type} [RCLike F] {n : ℕ} :
    CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n

local instance matrixLocallyCompactBMR {F : Type} [RCLike F] {n : ℕ} :
    LocallyCompactSpace (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → F))

local instance glLocallyCompactBMR {F : Type} [RCLike F] {n : ℕ} :
    LocallyCompactSpace (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).locallyCompactSpace

local instance matrixSecondCountableBMR {F : Type} [RCLike F] {n : ℕ} :
    SecondCountableTopology (Matrix (Fin n) (Fin n) F) :=
  inferInstanceAs (SecondCountableTopology (Fin n → Fin n → F))

local instance glSecondCountableBMR {F : Type} [RCLike F] {n : ℕ} :
    SecondCountableTopology (Langlands.GeneralLinear n F) :=
  (RankinSelberg.isOpenEmbedding_generalLinear_val (K := F) n).isInducing.secondCountableTopology

section Reduction

variable {F : Type} [RCLike F] {n : ℕ} [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
  (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (Langlands.GeneralLinear n F))
  (hK : ∀ g, g ∈ R.maximalCompact ↔ g ∈ unitaryCompact F n)
  (hU : ∀ g, R.toUnits g = g)

/-- A unitary matrix as an element of `R.maximalCompact`: a section of `toUnitaryMatrix`. -/
def unitaryMatrixToMaximalCompact : Matrix.unitaryGroup (Fin n) F →* R.maximalCompact :=
  ((unitaryCompact F n).subtype.comp Block.unitaryMatrixCompact).codRestrict R.maximalCompact
    fun g => (hK _).mpr (Block.unitaryMatrixCompact g).2

theorem toUnitaryMatrix_unitaryMatrixToMaximalCompact (g : Matrix.unitaryGroup (Fin n) F) :
    toUnitaryMatrix R hK (unitaryMatrixToMaximalCompact R hK g) = g :=
  Block.unitaryCompactMatrix_unitaryMatrixCompact g

theorem continuous_unitaryMatrixToMaximalCompact :
    Continuous (unitaryMatrixToMaximalCompact R hK) :=
  (continuous_subtype_val.comp Block.continuous_unitaryMatrixCompact).subtype_mk _

/-- An irreducible block is finitely generated as a `(𝔤_ℂ, K)`-module for `R` when the Lie
algebra of `R` is all of `𝔤𝔩_n(F)`. -/
theorem Block.isFinitelyGeneratedGKModule_comp (hLie : R.lieAlgebra = ⊤) (b : Block F n)
    (hirr : IsIrreducibleGKModule b.gkRep b.gkLie) :
    IsFinitelyGeneratedGKModule (b.gkRep.comp (toUnitaryMatrix R hK))
      (b.gkLie.comp (complexInclusion R)) := by
  obtain ⟨v₀, hv₀⟩ := @exists_ne _ hirr.1 0
  refine ⟨{v₀}, Set.finite_singleton v₀, fun W hsW hρ hπ => ?_⟩
  have hρ' : ∀ (g : Matrix.unitaryGroup (Fin n) F), ∀ x ∈ W, b.gkRep g x ∈ W := by
    intro g x hx
    have := hρ (unitaryMatrixToMaximalCompact R hK g) x hx
    rwa [MonoidHom.comp_apply, toUnitaryMatrix_unitaryMatrixToMaximalCompact] at this
  have hπ' : ∀ (X : ℂ ⊗[ℝ] Matrix (Fin n) (Fin n) F), ∀ x ∈ W, b.gkLie X x ∈ W := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul z m =>
      intro x hx
      have hm : m ∈ R.lieAlgebra := by rw [hLie]; trivial
      have := hπ (z ⊗ₜ[ℝ] (⟨m, hm⟩ : R.lieAlgebra)) x hx
      rwa [LieHom.comp_apply, complexInclusion_tmul] at this
    | add X Y hX hY =>
      intro x hx
      rw [map_add, LinearMap.add_apply]
      exact W.add_mem (hX x hx) (hY x hx)
  rcases hirr.2 W hρ' hπ' with h | h
  · exact absurd (h ▸ hsW rfl : v₀ ∈ (⊥ : Submodule ℂ b.KFinite)) (by simpa using hv₀)
  · exact h

include hK hU in
/-- **Reduction for one block.** Given unitary globalization and the determination of
`K`-finite `Z(𝔤_ℂ)`-finite coefficients, an irreducible admissible block with an invariant
positive skew form `h` embeds isometrically, by `e`, into a unitary representation `H` of
`GL_n(F)`, and for every `u` and every `θ_u` representing `h(u, ·)` the coefficient
`⟨e u, H(x) e v⟩` is `Λ_{θ_u}(R(x) v)`. -/
theorem Block.exists_unitary_coefficient
    (hA : UnitaryGlobalizationStatement.{0, 0, 0})
    (hB : AnalyticMatrixCoefficientStatement.{0, 0, 0, 0})
    (hLie : R.lieAlgebra = ⊤)
    (hZ : ∀ (g : Langlands.GeneralLinear n F), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint g z = z)
    (b : Block F n) (hb : b.IsIrreducibleAdmissible) (h : InvariantPositiveForm b.gkRep)
    (hskew : ∀ (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite),
      h.inner (b.gkLie (1 ⊗ₜ X) v) w + h.inner v (b.gkLie (1 ⊗ₜ X) w) = 0)
    [MeasurableSpace (unitaryCompact F n)] [BorelSpace (unitaryCompact F n)]
    (μK : Measure (unitaryCompact F n)) [IsFiniteMeasure μK] :
    ∃ (H : HilbertRepresentation.{0, 0} (Langlands.GeneralLinear n F))
      (e : b.KFinite → H.Space),
      H.IsUnitary ∧ (∀ v w : b.KFinite, ⟪e v, e w⟫_ℂ = h.inner v w) ∧
      ∀ (u : b.KFinite) (θu : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ)),
        (∀ w : b.KFinite,
          h.inner u w = orbitFunctional μK θu (w : Langlands.GeneralLinear n F → ℂ)) →
        ∀ (x : Langlands.GeneralLinear n F) (v : b.KFinite),
          ⟪e u, H.action x (e v)⟫_ℂ =
            orbitFunctional μK θu (fun y => (v : Langlands.GeneralLinear n F → ℂ) (y * x)) := by
  set ρ := b.gkRep.comp (toUnitaryMatrix R hK) with hρ
  set π := b.gkLie.comp (complexInclusion R) with hπ
  have hGK : R.IsGKModule ρ π := Block.isGKModule_comp R hK hU b
  have hadm : IsAdmissibleGKModule ρ :=
    Block.isAdmissibleGKModule_comp b.gkRep (toUnitaryMatrix R hK)
      (unitaryMatrixToMaximalCompact R hK) (continuous_unitaryMatrixToMaximalCompact R hK)
      (toUnitaryMatrix_unitaryMatrixToMaximalCompact R hK) hb.2
  have hfg := Block.isFinitelyGeneratedGKModule_comp R hK hLie b hb.1
  let h' : InvariantPositiveForm ρ := h.comp (toUnitaryMatrix R hK)
  have hskew' : ∀ (Y : R.lieAlgebra) (x y : b.KFinite),
      h'.inner (π ((1 : ℂ) ⊗ₜ[ℝ] Y) x) y + h'.inner x (π ((1 : ℂ) ⊗ₜ[ℝ] Y) y) = 0 := by
    intro Y x y
    exact hskew (Y : Matrix (Fin n) (Fin n) F) x y
  obtain ⟨H, e, hH⟩ := (hA _ _ R _ ρ π hGK hadm hfg h' hskew').1
  refine ⟨H, fun v => ((e v : H.toFrechet.Space) : H.Space), hH.1, fun v w => hH.2.2.2 v w,
    fun u θu hθu x v => ?_⟩
  let π' := rightRegularFrechet (Langlands.GeneralLinear n F)
  have hHC := isHarishChandraModuleOf_transport R hGK hH
  let T : harishChandraSpace R H.toFrechet →ₗ[ℂ] harishChandraSpace R π' :=
    (b.toRegular R hK hU).comp e.symm.toLinearMap
  have hT : ∀ w, T w = b.toRegular R hK hU (e.symm w) := fun _ => rfl
  let eu : H.Space := (e u : H.toFrechet.Space)
  let ℓ : H.toFrechet.Space →L[ℂ] ℂ := (innerSL ℂ eu : H.Space →L[ℂ] ℂ)
  have hℓ : ∀ y : H.Space, ℓ y = ⟪eu, y⟫_ℂ := fun _ => rfl
  let ℓ' := orbitFunctionalCLM μK θu
  have hZK : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint (k : Langlands.GeneralLinear n F) z = z := fun k => hZ k
  have hZfin : ∀ w ∈ (⊤ : Submodule ℂ (harishChandraSpace R H.toFrechet)),
      IsEnvelopingCenterFinite R (Langlands.Archimedean.HarishChandraPair.transportLie e π) w := by
    intro w _
    have := isEnvelopingCenterFinite_transport R e
      (isEnvelopingCenterFinite_of_admissible R hGK hadm hZK (e.symm w))
    rwa [LinearEquiv.apply_symm_apply] at this
  have hTk : ∀ (k : R.maximalCompact), ∀ w ∈ (⊤ : Submodule ℂ (harishChandraSpace R H.toFrechet)),
      (T (Langlands.Clifford.transportRep e ρ k w) : π'.Space) =
        π'.action (k : Langlands.GeneralLinear n F) (T w) := by
    intro k w _
    rw [hT, hT, Langlands.Archimedean.HarishChandraPair.transportRep_apply,
      LinearEquiv.symm_apply_apply]
    exact Block.toRegular_gkRep R hK hU b k (e.symm w)
  have hTY : ∀ (Y : R.lieAlgebra), ∀ w ∈ (⊤ : Submodule ℂ (harishChandraSpace R H.toFrechet)),
      (T (Langlands.Archimedean.HarishChandraPair.transportLie e π ((1 : ℂ) ⊗ₜ[ℝ] Y) w) :
        π'.Space) = lieDerivativeFrechet R π' Y (T w) := by
    intro Y w _
    rw [hT, hT, Langlands.Archimedean.HarishChandraPair.transportLie_apply,
      LinearEquiv.symm_apply_apply]
    exact Block.toRegular_gkLie R hK hU b Y (e.symm w)
  have hKcoef : ∀ (k : R.maximalCompact),
      ∀ w ∈ (⊤ : Submodule ℂ (harishChandraSpace R H.toFrechet)),
      ℓ (H.toFrechet.action (k : Langlands.GeneralLinear n F) (w : H.toFrechet.Space)) =
        ℓ' (π'.action (k : Langlands.GeneralLinear n F) (T w : π'.Space)) := by
    intro k w _
    have h1 : H.toFrechet.action (k : Langlands.GeneralLinear n F) (w : H.toFrechet.Space) =
        (e (ρ k (e.symm w)) : H.toFrechet.Space) := by
      rw [hH.2.1, LinearEquiv.apply_symm_apply]
    rw [h1, hℓ, hH.2.2.2, hT, ← Block.toRegular_gkRep R hK hU b k (e.symm w),
      orbitFunctionalCLM_apply]
    exact hθu _
  have hmain := (hB _ _ R H.toFrechet _ _ hHC).2 π' ⊤ T ℓ ℓ' hZfin (fun _ _ _ => trivial)
    (fun _ _ _ => trivial) hTk hTY hKcoef x (e v) trivial
  rw [hℓ, hT, LinearEquiv.symm_apply_apply] at hmain
  exact hmain.trans (orbitFunctionalCLM_apply μK θu _)

include hK hU in
/-- **The three properties for one block**, from unitary globalization and the determination
of coefficients: (i) from admissibility, (ii) from unitarity and (iii) from the
Cauchy–Schwarz inequality for the coefficient `⟨e u, H(x) e v⟩`. -/
theorem Block.matrixCoefficient_of_globalization
    (hA : UnitaryGlobalizationStatement.{0, 0, 0})
    (hB : AnalyticMatrixCoefficientStatement.{0, 0, 0, 0})
    (hLie : R.lieAlgebra = ⊤)
    (hZ : ∀ (g : Langlands.GeneralLinear n F), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint g z = z)
    (b : Block F n) (hb : b.IsIrreducibleAdmissible) (h : InvariantPositiveForm b.gkRep)
    (hskew : ∀ (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite),
      h.inner (b.gkLie (1 ⊗ₜ X) v) w + h.inner v (b.gkLie (1 ⊗ₜ X) w) = 0)
    [MeasurableSpace (unitaryCompact F n)] [BorelSpace (unitaryCompact F n)]
    (μK : Measure (unitaryCompact F n)) [μK.IsHaarMeasure] :
    (∀ u : b.KFinite, ∃ θ : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ),
      ∀ v : b.KFinite,
        h.inner u v = orbitFunctional μK θ (v : Langlands.GeneralLinear n F → ℂ)) ∧
    ∀ (u v : b.KFinite) (θu θv : Langlands.GeneralLinear n F →₀ C(unitaryCompact F n, ℂ)),
      (∀ w : b.KFinite,
        h.inner u w = orbitFunctional μK θu (w : Langlands.GeneralLinear n F → ℂ)) →
      (∀ w : b.KFinite,
        h.inner v w = orbitFunctional μK θv (w : Langlands.GeneralLinear n F → ℂ)) →
      ∀ x : Langlands.GeneralLinear n F,
        orbitFunctional μK θu (fun y => (v : Langlands.GeneralLinear n F → ℂ) (y * x)) =
            starRingEnd ℂ (orbitFunctional μK θv
              (fun y => (u : Langlands.GeneralLinear n F → ℂ) (y * x⁻¹))) ∧
          ‖orbitFunctional μK θu (fun y => (v : Langlands.GeneralLinear n F → ℂ) (y * x))‖ ≤
            Real.sqrt (h.inner u u).re * Real.sqrt (h.inner v v).re := by
  refine ⟨fun u => Block.exists_orbitFunctional_inner b μK hb.2 h u, ?_⟩
  obtain ⟨H, e, hUn, hinner, hkey⟩ :=
    Block.exists_unitary_coefficient R hK hU hA hB hLie hZ b hb h hskew μK
  intro u v θu θv hθu hθv x
  rw [← hkey u θu hθu x v, ← hkey v θv hθv x⁻¹ u]
  have hinv : H.action x⁻¹ (H.action x (e v)) = e v := by
    change (H.action x⁻¹ * H.action x) (e v) = e v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  have hn : ∀ y : H.Space, ‖y‖ = Real.sqrt (RCLike.re ⟪y, y⟫_ℂ) := fun y =>
    norm_eq_sqrt_re_inner y
  refine ⟨?_, ?_⟩
  · calc ⟪e u, H.action x (e v)⟫_ℂ
        = ⟪H.action x⁻¹ (e u), H.action x⁻¹ (H.action x (e v))⟫_ℂ := (hUn _ _ _).symm
      _ = ⟪H.action x⁻¹ (e u), e v⟫_ℂ := by rw [hinv]
      _ = starRingEnd ℂ ⟪e v, H.action x⁻¹ (e u)⟫_ℂ := (inner_conj_symm _ _).symm
  · calc ‖⟪e u, H.action x (e v)⟫_ℂ‖ ≤ ‖e u‖ * ‖H.action x (e v)‖ := norm_inner_le_norm _ _
      _ = _ := by
        rw [hn (H.action x (e v)), hUn, hn (e u), hinner, hinner]
        rfl

end Reduction

/-- Every `Ad(g)`, `g ∈ GL_n(ℝ)`, fixes the centre of `U(𝔤_ℂ)`. -/
theorem glReal_envelopingAdjoint_center (n : ℕ) (g : Langlands.GeneralLinear n ℝ) :
    ∀ z ∈ (glReal n).envelopingCenter, (glReal n).envelopingAdjoint g z = z :=
  innerType.{0, 0}.2.1 _ _ (glReal n)
    (innerType.{0, 0}.2.2 _ _ (glReal n) (glRealConnectedRealPoints n)) g

/-- Every `Ad(g)`, `g ∈ GL_n(ℂ)`, fixes the centre of `U(𝔤_ℂ)`. -/
theorem glComplex_envelopingAdjoint_center (n : ℕ) (g : Langlands.GeneralLinear n ℂ) :
    ∀ z ∈ (glComplex n).envelopingCenter, (glComplex n).envelopingAdjoint g z = z :=
  innerType.{0, 0}.2.1 _ _ (glComplex n)
    (innerType.{0, 0}.2.2 _ _ (glComplex n) (glComplexConnectedRealPoints n)) g

/-- The matrix-coefficient statement for `GL_n(ℝ)` from unitary globalization and the
determination of coefficients. -/
theorem blockMatrixCoefficientFor_real_of_globalization
    (hA : UnitaryGlobalizationStatement.{0, 0, 0})
    (hB : AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}) : BlockMatrixCoefficientFor ℝ := by
  intro n b hb h hskew
  let : MeasurableSpace (unitaryCompact ℝ n) := borel _
  have : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩
  intro μK hμ
  exact Block.matrixCoefficient_of_globalization (glReal n) (glReal_mem_maximalCompact_iff n)
    (glReal.toUnits_apply n) hA hB (generalLinearStructure n).1.2.2.2
    (glReal_envelopingAdjoint_center n) b hb h hskew μK

/-- The matrix-coefficient statement for `GL_n(ℂ)` from unitary globalization and the
determination of coefficients. -/
theorem blockMatrixCoefficientFor_complex_of_globalization
    (hA : UnitaryGlobalizationStatement.{0, 0, 0})
    (hB : AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}) : BlockMatrixCoefficientFor ℂ := by
  intro n b hb h hskew
  let : MeasurableSpace (unitaryCompact ℂ n) := borel _
  have : BorelSpace (unitaryCompact ℂ n) := ⟨rfl⟩
  intro μK hμ
  exact Block.matrixCoefficient_of_globalization (glComplex n)
    (glComplex_mem_maximalCompact_iff n) (glComplex.toUnits_apply n) hA hB
    (generalLinearStructure n).2.1.2.2.2 (glComplex_envelopingAdjoint_center n) b hb h hskew μK

/-- Unitary globalization and the determination of coefficients imply the matrix-coefficient
statement for the blocks of `GL_n(ℝ)` and `GL_n(ℂ)`. -/
theorem blockMatrixCoefficientStatement_of_globalization
    (hA : UnitaryGlobalizationStatement.{0, 0, 0})
    (hB : AnalyticMatrixCoefficientStatement.{0, 0, 0, 0}) : BlockMatrixCoefficientStatement :=
  ⟨blockMatrixCoefficientFor_real_of_globalization hA hB,
    blockMatrixCoefficientFor_complex_of_globalization hA hB⟩

/-- **Reduction of the block matrix coefficients** to unitary globalization and the
determination of coefficients. -/
theorem blockMatrixCoefficientReduction : BlockMatrixCoefficientReductionStatement :=
  fun hA hB => blockMatrixCoefficientStatement_of_globalization hA hB

end Langlands.NormalizedIntertwining.Archimedean
