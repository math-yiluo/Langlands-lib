import Langlands.Shimura.Unitary.UnitaryChartAssociatedMeasuresStatement
import Langlands.Shimura.Unitary.UnitaryChartCentralizerConj
import Langlands.Shimura.Unitary.HarrisUnitaryPointTopology
import Langlands.Shimura.Unitary.KottwitzChartLevelCompactOpenProof
import Langlands.Shimura.Unitary.SimilitudeLocalScalarUnitary
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Topological conjugation of the unitary chart centralizers -/

noncomputable section

open NumberField Topology
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula
open Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}

local notation "F₀" => BaseField p
local notation "B" => (F₀ ⊗[ℚ] A)
local notation "σ₀" => D.rationalInvolution.baseChange F₀

private local instance : TopologicalSpace B := moduleTopology F₀ B
private local instance : IsModuleTopology F₀ B := ⟨rfl⟩

variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The unitary chart uses the subspace topology on its image. -/
theorem chartUnit_isEmbedding : IsEmbedding (chartUnit c) := by
  let e := AlgebraInvolution.SchemeModel.unitaryAffinePointsContinuousEquiv
    (S := F₀) D.rationalBasis D.rationalInvolution
  let f : Bˣ ≃ₜ* LinearPoints K n p :=
    { Units.mapEquiv (chartEquiv c.charts).toMulEquiv with
      continuous_toFun := Continuous.units_map _ (chartHomeomorph c.charts).continuous
      continuous_invFun := Continuous.units_map _ (chartHomeomorph c.charts).symm.continuous }
  exact f.toHomeomorph.isEmbedding.comp
    (IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding)

theorem mem_unitaryCentralizer_iff (u g : UnitaryPoints p D) :
    g ∈ UnitaryCentralizer u ↔ Commute g u := by
  rw [UnitaryCentralizer, twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  rfl

private def centralizerChart (u : UnitaryPoints p D) :
    UnitaryCentralizer u →* LinearPoints K n p :=
  (chartUnit c).comp (UnitaryCentralizer u).subtype

private theorem mem_range_centralizerChart (u : UnitaryPoints p D) (y : LinearPoints K n p) :
    y ∈ Set.range (centralizerChart c u) ↔
      Commute (linearUnit c y) (unitaryUnit p D u) ∧
        (linearUnit c y).val * (σ₀) (linearUnit c y).val = 1 := by
  constructor
  · rintro ⟨g, rfl⟩
    change Commute (linearUnit c (chartUnit c g.val)) (unitaryUnit p D u) ∧
      (linearUnit c (chartUnit c g.val)).val * (σ₀) (linearUnit c (chartUnit c g.val)).val = 1
    simp only [linearUnit_chartUnit]
    exact ⟨((mem_unitaryCentralizer_iff u g.val).mp g.2).map (unitaryUnit p D),
      ((σ₀).mem_unitary_iff _).mp (D.unitaryLocalPointsEquiv (rationalPrimePlace p) g.val).2⟩
  · intro ⟨hy, hU⟩
    let b : (σ₀).unitary := ⟨linearUnit c y, ((σ₀).mem_unitary_iff _).mpr hU⟩
    let e := D.unitaryLocalPointsEquiv (rationalPrimePlace p)
    let g := e.symm b
    have hb : unitaryUnit p D g = linearUnit c y := congrArg Subtype.val (e.apply_symm_apply b)
    have hg : Commute g u := by
      apply unitaryUnit_injective
      rw [map_mul, map_mul, hb, hy.eq]
    refine ⟨⟨g, (mem_unitaryCentralizer_iff u g).mpr hg⟩, ?_⟩
    apply (chartLinearEquiv c).injective
    change linearUnit c (chartUnit c g) = linearUnit c y
    rw [linearUnit_chartUnit, hb]

private theorem mem_chartTwistedCentralizer (delta y : LinearPoints K n p) :
    y ∈ twistedCentralizer (chartTwist c) delta ↔
      Commute (linearUnit c y) ((σ₀).twistedNorm (linearUnit c delta)) ∧
        (linearUnit c y).val * (σ₀).twistLinear (linearUnit c delta) (linearUnit c y).val = 1 := by
  refine Iff.trans ?_ ((σ₀).mem_twistedCentralizer_iff_norm (linearUnit c delta) (linearUnit c y))
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  change y⁻¹ * delta * chartTwist c y = delta ↔
    (linearUnit c y)⁻¹ * linearUnit c delta * (σ₀).inverseUnits (linearUnit c y) =
      linearUnit c delta
  rw [← linearUnit_chartTwist, ← map_inv, ← map_mul, ← map_mul]
  exact (chartLinearEquiv c).injective.eq_iff.symm

private def continuousChartConj (h : LinearPoints K n p) :
    LinearPoints K n p ≃ₜ* LinearPoints K n p :=
  { MulAut.conj h with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }

private theorem exists_equiv_of_range_eq {G H W : Type*} [Group G] [Group H] [Group W]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace W]
    (i : G →* W) (j : H →* W) (hi : IsEmbedding i) (hj : IsEmbedding j)
    (he : Set.range i = Set.range j) :
    ∃ e : G ≃ₜ* H, ∀ g, j (e g) = i g := by
  let ei := MonoidHom.ofInjective hi.injective
  let ej := MonoidHom.ofInjective hj.injective
  let k : i.range ≃* j.range := MulEquiv.subgroupCongr (SetLike.coe_injective he)
  let e : G ≃* H := ei.trans (k.trans ej.symm)
  have h (g : G) : j (e g) = i g :=
    congrArg Subtype.val (ej.apply_symm_apply (k (ei g)))
  exact ⟨{ e with
    continuous_toFun := hj.continuous_iff.mpr (hi.continuous.congr fun g => (h g).symm)
    continuous_invFun := hi.continuous_iff.mpr (hj.continuous.congr fun t => by
      change j t = i (e.symm t)
      simpa only [e.apply_symm_apply] using h (e.symm t)) }, h⟩

private theorem map_chart_conj (h y : LinearPoints K n p) :
    linearUnit c (MulAut.conj h y) = MulAut.conj (linearUnit c h) (linearUnit c y) := by
  simp only [MulAut.conj_apply, map_mul, map_inv]

variable {u : UnitaryPoints p D}

/-- Every chart conjugator to an ordinary regular point induces a homeomorphic group
isomorphism of its centralizer with the reference centralizer. -/
theorem exists_unitaryCentralizer_conj
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable)
    {x : UnitaryPoints p D} {h : LinearPoints K n p}
    (hh : h * chartUnit c u * h⁻¹ = chartUnit c x) :
    ∃ e : UnitaryCentralizer u ≃ₜ* UnitaryCentralizer x,
      ∀ g, chartUnit c (e g).val = h * chartUnit c g.val * h⁻¹ := by
  let f := continuousChartConj h
  let i := f.toMulEquiv.toMonoidHom.comp (centralizerChart c u)
  let j := centralizerChart c x
  have hu : IsEmbedding (centralizerChart c u) :=
    (chartUnit_isEmbedding c).comp IsEmbedding.subtypeVal
  have hx : IsEmbedding j := (chartUnit_isEmbedding c).comp IsEmbedding.subtypeVal
  have hv := chartConjugation_unit c hh
  have hi : (σ₀).twistLinear 1 (MulAut.conj (linearUnit c h) (unitaryUnit p D u)).val =
      ((MulAut.conj (linearUnit c h) (unitaryUnit p D u))⁻¹ : Bˣ).val := by
    rw [hv, twistLinear_one_eq]
    exact congrArg Units.val (unitaryUnit_units x)
  apply exists_equiv_of_range_eq i j (f.toHomeomorph.isEmbedding.comp hu) hx
  ext b
  obtain ⟨y, rfl⟩ := f.surjective b
  have hmem : f y ∈ Set.range j ↔ y ∈ Set.range (centralizerChart c u) := by
    change MulAut.conj h y ∈ Set.range (centralizerChart c x) ↔ _
    rw [mem_range_centralizerChart, mem_range_centralizerChart, map_chart_conj, ← hv]
    simpa only [twistLinear_one_eq] using unitConjugation_unitary_iff (σ₀)
      (congrArg Units.val (unitaryUnit_units u)) hi (commute_of_chart_regular c hreg)
      (y := linearUnit c y)
  change (∃ g, f (centralizerChart c u g) = f y) ↔ f y ∈ Set.range j
  simp only [f.injective.eq_iff]
  exact hmem.symm

/-- Every chart conjugator to a regular norm induces a homeomorphic group isomorphism from
the reference centralizer to the twisted centralizer. -/
theorem exists_twistedCentralizer_conj
    (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable)
    {delta h : LinearPoints K n p}
    (hh : h * chartUnit c u * h⁻¹ = twistedNorm c delta) :
    ∃ e : UnitaryCentralizer u ≃ₜ* twistedCentralizer (chartTwist c) delta,
      ∀ g, (e g).val = h * chartUnit c g.val * h⁻¹ := by
  let f := continuousChartConj h
  let i := f.toMulEquiv.toMonoidHom.comp (centralizerChart c u)
  let j := (twistedCentralizer (chartTwist c) delta).subtype
  have hu : IsEmbedding (centralizerChart c u) :=
    (chartUnit_isEmbedding c).comp IsEmbedding.subtypeVal
  have hv := chartConjugation_norm c hh
  have hi : (σ₀).twistLinear (linearUnit c delta) (MulAut.conj (linearUnit c h) (unitaryUnit p D u)).val =
      ((MulAut.conj (linearUnit c h) (unitaryUnit p D u))⁻¹ : Bˣ).val := by
    rw [hv]
    exact (σ₀).twistLinear_twistedNorm _
  apply exists_equiv_of_range_eq i j (f.toHomeomorph.isEmbedding.comp hu) IsEmbedding.subtypeVal
  ext b
  obtain ⟨y, rfl⟩ := f.surjective b
  have hmem : f y ∈ twistedCentralizer (chartTwist c) delta ↔
      y ∈ Set.range (centralizerChart c u) := by
    change MulAut.conj h y ∈ twistedCentralizer (chartTwist c) delta ↔ _
    rw [mem_chartTwistedCentralizer, mem_range_centralizerChart, map_chart_conj, ← hv]
    exact unitConjugation_unitary_iff (σ₀) (congrArg Units.val (unitaryUnit_units u)) hi
      (commute_of_chart_regular c hreg)
  change (∃ g, f (centralizerChart c u g) = f y) ↔
    ∃ z : twistedCentralizer (chartTwist c) delta, z.val = f y
  simp only [f.injective.eq_iff]
  exact hmem.symm.trans ⟨fun hz => ⟨⟨f y, hz⟩, rfl⟩, fun ⟨z, hz⟩ => hz ▸ z.2⟩

/-- The reference centralizer is abelian when the reference unit is placewise regular. -/
theorem unitaryCentralizer_commute (hreg : ∀ w, ((chartUnit c u).val w).charpoly.Separable)
    (x y : UnitaryCentralizer u) : Commute x y := by
  apply Subtype.ext
  apply unitaryUnit_injective
  change unitaryUnit p D (x.val * y.val) = unitaryUnit p D (y.val * x.val)
  rw [map_mul, map_mul]
  apply Units.ext
  exact (commute_of_chart_regular c hreg
    (((mem_unitaryCentralizer_iff u x.val).mp x.2).symm.map (unitaryUnit p D)).units_val
    (((mem_unitaryCentralizer_iff u y.val).mp y.2).symm.map (unitaryUnit p D)).units_val).eq

theorem unitaryCentralizer_t2Space (u : UnitaryPoints p D) :
    T2Space (UnitaryCentralizer u) := by
  let : Module.Finite ℚ A := D.finite_rat
  have := D.rationalInvolution.points_t2Space F₀
  let : T2Space (UnitaryPoints p D) :=
    (D.unitaryLocalInclusion_isClosedEmbedding (rationalPrimePlace p)).isEmbedding.t2Space
  infer_instance

theorem unitaryCentralizer_locallyCompactSpace (u : UnitaryPoints p D) :
    LocallyCompactSpace (UnitaryCentralizer u) := by
  let : Module.Finite ℚ A := D.finite_rat
  have := baseField_locallyCompactSpace p
  have := D.rationalInvolution.points_locallyCompactSpace F₀
  have := D.rationalInvolution.points_t2Space F₀
  have h := D.unitaryLocalInclusion_isClosedEmbedding (rationalPrimePlace p)
  let : T2Space (UnitaryPoints p D) := h.isEmbedding.t2Space
  let : LocallyCompactSpace (UnitaryPoints p D) := h.locallyCompactSpace
  exact (isClosed_twistedCentralizer_of_continuous
    (MonoidHom.id (UnitaryPoints p D)) continuous_id u).locallyCompactSpace

theorem unitaryCentralizer_secondCountableTopology (u : UnitaryPoints p D) :
    SecondCountableTopology (UnitaryCentralizer u) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology F₀ :=
    Langlands.Global.finiteCompletion_secondCountableTopology ℚ (rationalPrimePlace p)
  have := points_secondCountableTopology D.rationalInvolution F₀
  exact ((D.unitaryLocalInclusion_isClosedEmbedding (rationalPrimePlace p)).isEmbedding.comp
    IsEmbedding.subtypeVal).secondCountableTopology

/-- Under a group map compatible with algebra conjugation on the units, a Cayley box in
the conjugated basis pulls back to the original box. -/
theorem preimage_cayleyBox_conjugation {G H : Type*} [Group G] [Group H]
    {C : Subgroup G} {C' : Subgroup H} {unit : G →* Bˣ} {unit' : H →* Bˣ}
    (e : C → C') (k : Bˣ) (he : ∀ x, unit' (e x).val = MulAut.conj k (unit x.val))
    {d : ℕ} (b : Fin d → B) (m : ℕ) :
    e ⁻¹' cayleyBox C' unit' (fun i => unitConjugationAlgEquiv (F := F₀) k (b i)) m =
      cayleyBox C unit b m := by
  let T := unitConjugationAlgEquiv (F := F₀) k
  ext x
  simp only [Set.mem_preimage, cayleyBox, Set.mem_ofPred_eq, he]
  refine exists_congr fun a => ?_
  have hsum : T (∑ i, ((p : F₀) ^ m * (a i : F₀)) • b i) =
      ∑ i, ((p : F₀) ^ m * (a i : F₀)) • T (b i) := by
    simp only [map_sum, map_smul]
  change IsCayleyUnit (∑ i, ((p : F₀) ^ m * (a i : F₀)) • T (b i))
    (MulAut.conj k (unit x.val)) ↔ _
  rw [← hsum, isCayleyUnit_conjugation_iff]

end Langlands.Shimura.UnitaryFundamentalLemma
