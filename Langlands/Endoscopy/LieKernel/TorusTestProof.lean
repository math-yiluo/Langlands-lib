import Langlands.Endoscopy.LieKernel.TorusTest
import Langlands.Endoscopy.LieKernel.OrbitMeasuresProof
import Langlands.Endoscopy.LieKernel.AmbientExponentialProof
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessReduction
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus

/-! # The Fourier kernel of a torus: proof -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MeasureTheory.Measure MulAction
open Langlands.HarmonicAnalysis Langlands.HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances NNReal ENNReal

universe u

namespace Langlands.Endoscopy.LieKernel.TorusTestProof

section Commutative

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

omit [IsAffineHom G.X.hom] in
/-- In a commutative group scheme any two points over the same test commute. -/
theorem commute_points (hG : IsCommMonObj G.X) {U : Over (Spec (CommRingCat.of F))}
    (g h : U ⟶ G.X) : Commute g h := by
  let : CommGroup (U ⟶ G.X) := Hom.commGroup
  exact Commute.all g h

/-- The adjoint action of a commutative group scheme is trivial. -/
theorem adjoint_apply_eq (hG : IsCommMonObj G.X) {A : Type u} [CommRing A]
    [Algebra (CommRingCat.of F) A] (g : Lie.AffinePoints G A) (x : Additive (lieKernel G A)) :
    adjoint G A g x = x := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [adjoint_val, (commute_points hG _ _).eq, inv_mul_cancel_left]

/-- Rational points act trivially on the rational Lie algebra. -/
theorem smul_eq (hG : IsCommMonObj G.X) (g : rationalPoints G) (x : Space G) : g • x = x :=
  adjoint_apply_eq hG _ x

omit [IsAffineHom G.X.hom] in
/-- The centralizer of any Lie element in a commutative group scheme is everything. -/
theorem elementCentralizer_eq_top (hG : IsCommMonObj G.X) (X : lieKernel G (CommRingCat.of F)) :
    Lie.elementCentralizer G X = ⊤ := by
  apply SubgroupFunctor.ext
  intro U
  apply Subgroup.ext
  intro g
  refine ⟨fun _ => Subgroup.mem_top _, fun _ => ?_⟩
  intro A _ _ a
  exact commute_points hG _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 3000 in
/-- The Lie algebra of a commutative group scheme is abelian. -/
theorem lie_eq_zero (hG : IsCommMonObj G.X) [LocallyOfFiniteType G.X.hom] (X Y : Space G) :
    ⁅X, Y⁆ = 0 := by
  let c := Lie.finiteCoordinates G
  have hmem : Additive.ofMul Y.toMul ∈ Lie.elementCentralizerLie G X.toMul := by
    change Y.toMul.val ∈ (Lie.elementCentralizer G X.toMul).carrier _
    rw [elementCentralizer_eq_top hG]
    exact Subgroup.mem_top _
  have h0 := (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul Y.toMul).mp hmem
  let e := c.equiv (.of (CommRingCat.of F) F)
  have hbr : Lie.adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    Lie.adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [← hbr, e.map_zero]
  exact h0

end Commutative

section Discriminant

variable (F : Type u) [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]

/-- An element whose adjoint endomorphism vanishes has discriminant one: the quotient of the
Lie algebra by the kernel of `ad x` is zero. -/
theorem lieDiscriminant_eq_one {x : L} (h : ∀ y : L, ⁅x, y⁆ = 0) : lieDiscriminant F x = 1 := by
  have hk : LinearMap.ker (LieAlgebra.ad F L x) = ⊤ :=
    LinearMap.ker_eq_top.mpr (LinearMap.ext fun y => by
      rw [LieAlgebra.ad_apply, h y, LinearMap.zero_apply])
  have : Subsingleton (L ⧸ LinearMap.ker (LieAlgebra.ad F L x)) :=
    Submodule.Quotient.subsingleton_iff.mpr hk
  unfold lieDiscriminant
  dsimp only
  exact LinearMap.det_eq_one_of_subsingleton _

/-- An element whose adjoint endomorphism vanishes has discriminant factor one. -/
theorem lieDiscriminantFactor_eq_one [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {x : L} (h : ∀ y : L, ⁅x, y⁆ = 0) :
    lieDiscriminantFactor F x = 1 := by
  rw [lieDiscriminantFactor, lieDiscriminant_eq_one F h, map_one, Real.sqrt_one]

end Discriminant

section TopQuotient

open QuotientIntegration SimultaneousTransfer

/-- The left quotient by the full subgroup is a subsingleton. -/
theorem leftQuotient_subsingleton {Γ : Type*} [Group Γ] {P : Subgroup Γ} (h : P = ⊤) :
    Subsingleton (LeftQuotient P) := by
  subst h
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | _ a => ?_
  induction b using Quotient.inductionOn with | _ b => ?_
  exact Quotient.sound (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _))

/-- A left quotient by the full subgroup has one element. -/
theorem card_leftQuotient_eq_one {Γ : Type*} [Group Γ] {P : Subgroup Γ} (h : P = ⊤) :
    Nat.card (LeftQuotient P) = 1 := by
  have := leftQuotient_subsingleton h
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨Quotient.mk _ 1⟩⟩

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [MeasurableSpace Γ]
  [BorelSpace Γ] [SecondCountableTopology Γ] [LocallyCompactSpace Γ]
  {P : Subgroup Γ} {dg : Measure Γ}

omit [SecondCountableTopology Γ] [LocallyCompactSpace Γ] in
/-- For the full subgroup, a compatible quotient measure has finite total mass. -/
theorem orbitMeasure_univ_lt_top (h : P = ⊤) (m : OrbitMeasure dg P) : m.ν Set.univ < ⊤ := by
  have := leftQuotient_subsingleton h
  have := m.compat.regular
  exact Set.subsingleton_of_subsingleton.isCompact.measure_lt_top

omit [SecondCountableTopology Γ] [LocallyCompactSpace Γ] in
/-- The inclusion of the full subgroup carries Haar measures to Haar measures. -/
theorem isHaarMeasure_map_val (h : P = ⊤) (dh : Measure P) [dh.IsHaarMeasure] :
    (dh.map Subtype.val).IsHaarMeasure := by
  subst h
  let e : (⊤ : Subgroup Γ) ≃ₜ* Γ :=
    { Subgroup.topEquiv with
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  have he : (e : (⊤ : Subgroup Γ) → Γ) = Subtype.val := rfl
  have := e.isHaarMeasure_map dh
  rwa [he] at this

/-- For the full subgroup, the group Haar measure is the total mass of the compatible
quotient measure times the image of the subgroup Haar measure. -/
theorem orbitMeasure_eq_smul_map [dg.IsHaarMeasure] (h : P = ⊤) (m : OrbitMeasure dg P) :
    dg = m.ν Set.univ • m.dh.map Subtype.val := by
  subst h
  have hsub := leftQuotient_subsingleton (P := (⊤ : Subgroup Γ)) rfl
  have hfin := orbitMeasure_univ_lt_top rfl m
  have hemb : MeasurableEmbedding (Subtype.val : (⊤ : Subgroup Γ) → Γ) :=
    MeasurableEmbedding.subtype_coe (by rw [Subgroup.coe_top]; exact MeasurableSet.univ)
  let dμ := m.dh.map Subtype.val
  have : dμ.IsHaarMeasure := isHaarMeasure_map_val rfl m.dh
  obtain ⟨φ, hφ1, -, hφc, hφI⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : Γ))) isClosed_empty (Set.disjoint_empty _)
  have hs : dg = haarScalarFactor dg dμ • dμ := isMulLeftInvariant_eq_smul dg dμ
  let f : Γ → ℂ := fun g => (φ g : ℂ)
  have hfc : Continuous f := Complex.continuous_ofReal.comp φ.continuous
  have hfs : HasCompactSupport f := hφc.comp_left Complex.ofReal_zero
  have hform := m.compat.integral_formula f hfc hfs
  have hr : 0 < ∫ y, φ y ∂dμ :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hφc
      (fun y => (hφI y).1) (x := 1) (by rw [hφ1 rfl]; exact one_ne_zero)
  have hint : ∫ y, f y ∂dμ = ((∫ y, φ y ∂dμ : ℝ) : ℂ) := integral_ofReal
  have hconst : ∀ q, quotientAverage (⊤ : Subgroup Γ) m.dh f q = ((∫ y, φ y ∂dμ : ℝ) : ℂ) := by
    intro q
    rw [Subsingleton.elim q (Quotient.mk _ 1), quotientAverage_mk, ← hint,
      hemb.integral_map]
    simp only [mul_one]
  have h2 : ∫ g, f g ∂dg = haarScalarFactor dg dμ • ∫ g, f g ∂dμ := by
    set s := haarScalarFactor dg dμ
    calc ∫ g, f g ∂dg = ∫ g, f g ∂(s • dμ) := by rw [← hs]
      _ = _ := integral_smul_nnreal_measure _ _
  rw [integral_congr_ae (Filter.Eventually.of_forall hconst), integral_const, h2,
    hint, NNReal.smul_def, Complex.real_smul, Complex.real_smul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul] at hform
  have hreal := mul_right_cancel₀ hr.ne' (Complex.ofReal_injective hform)
  have hν : m.ν Set.univ = (haarScalarFactor dg dμ : ℝ≥0∞) := by
    rw [measureReal_def] at hreal
    exact (ENNReal.toReal_eq_toReal_iff' hfin.ne ENNReal.coe_ne_top).mp
      (by rw [hreal, ENNReal.coe_toReal])
  rw [hν, ← ENNReal.smul_def]
  exact hs

end TopQuotient

section Torus

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- In a commutative group scheme the stabilizer of every rational Lie element is everything. -/
theorem torus_eq_top (hc : IsCommMonObj G.X) (x : Space G) : torus G x = ⊤ :=
  (Subgroup.eq_top_iff' _).mpr fun g => mem_stabilizer_iff.mpr (smul_eq hc g x)

/-- In a commutative group scheme every Weyl order is one. -/
theorem weylOrder_eq_one (hc : IsCommMonObj G.X) (x : Space G) : weylOrder G x = 1 := by
  unfold weylOrder
  apply card_leftQuotient_eq_one
  rw [Subgroup.subgroupOf_eq_top, torus_eq_top hc x]
  exact le_top

variable [LocallyOfFiniteType G.X.hom]

/-- In a commutative group scheme every rational Lie centralizer is the whole Lie algebra. -/
theorem cartan_eq_top (hc : IsCommMonObj G.X) (x : Space G) : Cartan G x = ⊤ :=
  LinearMap.ker_eq_top.mpr (LinearMap.ext fun y => by
    rw [LieModule.toEnd_apply_apply, lie_eq_zero hc, LinearMap.zero_apply])

/-- Every rational Lie element of a torus is regular, with the torus itself as centralizer. -/
theorem regular (hT : IsTorus G) (x : Space G) : Regular G x := by
  have hc := hT.isCommMonObj
  refine ⟨?_, { G with comm := hc }, 𝟙 G, Geometry.Building.isMaximalTorus_id_of_isTorus hT, ?_⟩
  · rw [lieDiscriminant_eq_one F (lie_eq_zero hc x)]
    exact one_ne_zero
  · rw [elementCentralizer_eq_top hc]
    exact SubgroupFunctor.top_isRepresentedBy_id G

end Torus

section Value

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F}

omit [CharZero F] in
/-- The self-dual measure of the ambient Lie algebra is an additive Haar measure. -/
theorem dx_haar (P : Kernel G ψ) : P.dx.IsAddHaarMeasure := by
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  exact isAddHaarMeasure_selfDualMeasure
    (isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular)

/-- For a torus the self-dual measure of a Lie centralizer, which is the whole Lie algebra,
is the self-dual measure of the Lie algebra. -/
theorem map_dZ (hT : IsTorus G) (P : Kernel G ψ) (x : Space G) :
    (P.dZ x).map Subtype.val = P.dx := by
  have hcar := cartan_eq_top hT.isCommMonObj x
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hB : (P.pairing.form.restrict (Cartan G x)).IsSymm :=
    ⟨fun v w => P.pairing.symmetric.eq v.val w.val⟩
  exact map_selfDualMeasure_pairing_of_modulus_eq_one ψ _ _ hB P.pairing.symmetric
    (OrbitMeasuresProof.restrict_nondegenerate P.pairing (regular hT x)) P.pairing.nonsingular
    (LinearEquiv.ofTop _ hcar) (LinearEquiv.refl F _) (fun v w => rfl)
    (by rw [LinearEquiv.det_refl, map_one])

omit [CharZero F] in
/-- For a torus the orbital integral is the total quotient mass times evaluation. -/
theorem J_eq (hT : IsTorus G) (P : Kernel G ψ) (x : Space G) (f : SchwartzBruhat (Space G)) :
    P.J x f = ((P.measures x (regular hT x)).ν.real Set.univ : ℂ) * f.val x := by
  have hc := hT.isCommMonObj
  have hconst : ∀ q, ActionOrbital.orbitFunction (rationalPoints G) x f.val q = f.val x := by
    intro q
    induction q using Quotient.inductionOn with
    | h g => exact congrArg f.val (smul_eq hc g⁻¹ x)
  rw [Kernel.J, dite_eq_left (regular hT x), lieDiscriminantFactor_eq_one F (lie_eq_zero hc x),
    ActionOrbital.orbitalIntegral, integral_congr_ae (Filter.Eventually.of_forall hconst),
    integral_const, Complex.real_smul, Complex.ofReal_one, one_mul]

/-- For a torus the total quotient mass is the ratio of the two normalization constants. -/
theorem measureReal_univ (hT : IsTorus G) (P : Kernel G ψ) (N : P.Normalization)
    (x : Space G) : (P.measures x (regular hT x)).ν.real Set.univ = N.a / N.b x := by
  have hc := hT.isCommMonObj
  have hx := regular hT x
  have hcar := cartan_eq_top hc x
  have htor := torus_eq_top hc x
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have hfd : IsFiniteDimensionalOverLocalField F (Cartan G x) := ⟨inferInstance, inferInstance⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  have := IsFiniteDimensionalOverLocalField.locallyCompactSpace (h := hfd)
  let := rationalPoint_locallyCompactSpace F G
  have : P.dg.val.IsHaarMeasure := P.dg.property
  have := OrbitMeasuresProof.selfDual_haar ψ P.pairing hx
  obtain ⟨U, hUo, hU0, -, hU⟩ := N.ambient
  obtain ⟨U', hU'o, hU'0, -, hU'⟩ := N.toral x hx
  obtain ⟨W', hW'o, hW'0, hW'U, hW'U', hW'm⟩ := CartanExponentialProof.exists_small
    (hUo.preimage continuous_subtype_val) hU'o (show (0 : Space G) ∈ U from hU0) hU'0
  obtain ⟨hne, hfin⟩ := hW'm (P.dZ x) this
  have hopen : IsOpen (Cartan G x : Set (Space G)) := by
    rw [hcar, Submodule.top_coe]
    exact isOpen_univ
  let W : Set (Space G) := Subtype.val '' W'
  have hWo : IsOpen W := hopen.isOpenMap_subtype_val W' hW'o
  have hWU : W ⊆ U := by
    rintro _ ⟨V, hV, rfl⟩
    exact hW'U hV
  have hW0 : (0 : Space G) ∈ W := ⟨0, hW'0, rfl⟩
  let E : Set (rationalPoints G) := {g | ∃ V ∈ W, IsLieExponential G V g}
  have hA := hU W hWU hWo hW0
  have hB := hU' W' hW'U' hW'o hW'0
  have hset : {t : torus G x | ∃ V ∈ W', IsLieExponential G V.val t.val} =
      Subtype.val ⁻¹' E := by
    ext t
    constructor
    · rintro ⟨V, hV, he⟩
      exact ⟨V.val, ⟨V, hV, rfl⟩, he⟩
    · rintro ⟨_, ⟨V, hV, rfl⟩, he⟩
      exact ⟨V, hV, he⟩
  have hembC : MeasurableEmbedding (Subtype.val : Cartan G x → Space G) :=
    MeasurableEmbedding.subtype_coe hopen.measurableSet
  have hembT : MeasurableEmbedding (Subtype.val : torus G x → rationalPoints G) :=
    MeasurableEmbedding.subtype_coe (by rw [htor, Subgroup.coe_top]; exact MeasurableSet.univ)
  have hdx : P.dx W = P.dZ x W' := by
    rw [← map_dZ hT P x, hembC.map_apply, Set.preimage_image_eq _ Subtype.val_injective]
  have hdg := orbitMeasure_eq_smul_map htor (P.measures x hx)
  rw [Measure.smul_apply, smul_eq_mul, hdx, hdg, Measure.smul_apply, smul_eq_mul,
    hembT.map_apply, ← hset, ← hB, Measure.smul_apply, smul_eq_mul, ← mul_assoc] at hA
  have hmass := (ENNReal.mul_left_inj hne hfin).mp hA
  have hreal := congrArg ENNReal.toReal hmass
  rw [ENNReal.toReal_ofReal N.positive.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (N.toralPositive x hx).le] at hreal
  rw [measureReal_def]
  exact eq_div_of_mul_eq (N.toralPositive x hx).ne' hreal.symm

omit [CharZero F] [LocallyOfFiniteType G.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
/-- In a commutative group scheme the identity identifies any two Lie stabilizers. -/
theorem sendsTorus_one (hc : IsCommMonObj G.X) (x y : Space G) : SendsTorus G x y 1 := fun t => by
  rw [torus_eq_top hc x, torus_eq_top hc y]
  exact iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)

omit [CharZero F] in
/-- For a torus, coherent quotient measures all have the same total mass. -/
theorem measure_univ_eq (hT : IsTorus G) (P : Kernel G ψ)
    (hcoh : CoherentMeasures G P.dg P.measures) (x y : Space G) :
    (P.measures x (regular hT x)).ν Set.univ = (P.measures y (regular hT y)).ν Set.univ := by
  have hc := hT.isCommMonObj
  have hmap : (P.measures x (regular hT x)).dh.map Subtype.val =
      (P.measures y (regular hT y)).dh.map Subtype.val := by
    rw [← hcoh x y (regular hT x) (regular hT y) 1 (sendsTorus_one hc x y)]
    congr 1
    funext t
    simp
  let := rationalPoint_locallyCompactSpace F G
  have : P.dg.val.IsHaarMeasure := P.dg.property
  have hx := orbitMeasure_eq_smul_map (torus_eq_top hc x) (P.measures x (regular hT x))
  have hy := orbitMeasure_eq_smul_map (torus_eq_top hc y) (P.measures y (regular hT y))
  rw [hmap] at hx
  have : ((P.measures y (regular hT y)).dh.map Subtype.val).IsHaarMeasure :=
    isHaarMeasure_map_val (torus_eq_top hc y) _
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : rationalPoints G)
  have hpos := (measure_pos_of_mem_nhds ((P.measures y (regular hT y)).dh.map Subtype.val)
    hKn).ne'
  have hfin : (P.measures y (regular hT y)).dh.map Subtype.val K ≠ ⊤ := hK.measure_lt_top.ne
  have h := congrArg (fun m : Measure (rationalPoints G) => m K) (hx.symm.trans hy)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  exact (ENNReal.mul_left_inj hpos hfin).mp h

/-- For a torus one regular point represents the single rational class of centralizers. -/
def torusCartans (hT : IsTorus G) : Cartans G where
  n := 1
  point _ := 0
  regular _ := regular hT 0
  covers x _ := ⟨0, 1, sendsTorus_one hT.isCommMonObj 0 x⟩
  unique i j _ _ := Subsingleton.elim i j

/-- For a torus, integration over a Lie centralizer is integration over the Lie algebra. -/
theorem integral_dZ (hT : IsTorus G) (P : Kernel G ψ) (x : Space G) (φ : Space G → ℂ) :
    ∫ v : Cartan G x, φ v.val ∂P.dZ x = ∫ y, φ y ∂P.dx := by
  have hembC : MeasurableEmbedding (Subtype.val : Cartan G x → Space G) :=
    MeasurableEmbedding.subtype_coe (by
      rw [cartan_eq_top hT.isCommMonObj x, Submodule.top_coe]
      exact MeasurableSet.univ)
  rw [← map_dZ hT P x, hembC.integral_map]

/-- For a torus, integrability over a Lie centralizer is integrability over the Lie algebra. -/
theorem integrable_dZ (hT : IsTorus G) (P : Kernel G ψ) (x : Space G) (φ : Space G → ℂ) :
    Integrable (fun v : Cartan G x => φ v.val) (P.dZ x) ↔ Integrable φ P.dx := by
  have hembC : MeasurableEmbedding (Subtype.val : Cartan G x → Space G) :=
    MeasurableEmbedding.subtype_coe (by
      rw [cartan_eq_top hT.isCommMonObj x, Submodule.top_coe]
      exact MeasurableSet.univ)
  rw [← map_dZ hT P x, hembC.integrable_map_iff]
  rfl

/-- For a torus the Fourier kernel of any kernel satisfying the analytic characterization is
the positive-sign bicharacter. -/
theorem iHat_eq (hT : IsTorus G) (P : Kernel G ψ) (hP : P.IsKernel) (x z : Space G) :
    P.iHat x z = ψ.complex (P.pairing.form x z) := by
  have hc := hT.isCommMonObj
  obtain ⟨N⟩ := hP.normalization
  set c : ℂ := ((P.measures x (regular hT x)).ν.real Set.univ : ℂ) with hcdef
  have hc0 : c ≠ 0 := by
    rw [hcdef, measureReal_univ hT P N x]
    exact Complex.ofReal_ne_zero.mpr (div_pos N.positive (N.toralPositive x (regular hT x))).ne'
  have hJ : ∀ y (f : SchwartzBruhat (Space G)), P.J y f = c * f.val y := by
    intro y f
    rw [J_eq hT P y f, hcdef, measureReal_def, measureReal_def,
      measure_univ_eq hT P hP.coherent y x]
  have hkey : ∀ f : SchwartzBruhat (Space G),
      ∫ y, ψ.complex (P.pairing.form x y) * f.val y ∂P.dx =
        ∫ y, f.val y * P.iHat x y ∂P.dx := by
    intro f
    have h := (hP.expansion (torusCartans hT) x (regular hT x) f).2
    change P.J x (P.hat f) = ∑ i : Fin 1, ((weylOrder G 0 : ℂ))⁻¹ *
      ∫ v : Cartan G 0, P.J v.val f * P.iHat x v.val ∂P.dZ 0 at h
    rw [Fin.sum_univ_one, weylOrder_eq_one hc, Nat.cast_one, inv_one, one_mul,
      integral_dZ hT P 0 (fun y => P.J y f * P.iHat x y)] at h
    simp_rw [hJ, mul_assoc] at h
    rw [integral_const_mul] at h
    exact mul_left_cancel₀ hc0 h
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have hpath : Filter.Tendsto (fun y : Space G => (x, y)) (𝓝 z) (𝓝 (x, z)) :=
    (continuous_const.prodMk continuous_id).tendsto z
  have hloc1 : ∀ᶠ y in 𝓝 z,
      ψ.complex (P.pairing.form x y) = ψ.complex (P.pairing.form x z) :=
    hpath.eventually (he.isLocallyConstant.eventually_eq (x, z))
  have hloc2 : ∀ᶠ y in 𝓝 z, P.iHat x y = P.iHat x z :=
    hpath.eventually (hP.locallyConstant x z (regular hT x) (regular hT z))
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  have h0 : (fun v => z + v) ⁻¹' {y | ψ.complex (P.pairing.form x y) =
      ψ.complex (P.pairing.form x z) ∧ P.iHat x y = P.iHat x z} ∈ 𝓝 (0 : Space G) := by
    have hcont : ContinuousAt (fun v : Space G => z + v) 0 :=
      (continuous_const.add continuous_id).continuousAt
    refine hcont.preimage_mem_nhds ?_
    show _ ∈ 𝓝 (z + 0)
    rw [add_zero]
    exact hloc1.and hloc2
  obtain ⟨L, hLc, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset _ h0
  have : ContinuousSub (Space G) := IsTopologicalAddGroup.to_continuousSub
  let S : Set (Space G) := (fun y => y - z) ⁻¹' L
  have hSo : IsOpen S := hLo.preimage (continuous_id.sub continuous_const)
  have hSc : IsCompact S := (Homeomorph.subRight z).isCompact_preimage.mpr hLc
  have hzS : z ∈ S := by
    change z - z ∈ L
    rw [sub_self]
    exact L.zero_mem
  have hSgood : ∀ y ∈ S, ψ.complex (P.pairing.form x y) = ψ.complex (P.pairing.form x z) ∧
      P.iHat x y = P.iHat x z := fun y hy => by
    simpa using hLU hy
  have hf : S.indicator (fun _ => (1 : ℂ)) ∈ schwartzBruhatSubmodule (Space G) := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).mpr fun y => ?_,
      HasCompactSupport.intro hSc fun y hy => Set.indicator_of_notMem hy _⟩
    by_cases hy : y ∈ S
    · filter_upwards [hSo.mem_nhds hy] with w hw
      rw [Set.indicator_of_mem hw, Set.indicator_of_mem hy]
    · filter_upwards [hSc.isClosed.isOpen_compl.mem_nhds hy] with w hw
      rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem hy]
  have hk := hkey ⟨_, hf⟩
  have hl : ∀ y, ψ.complex (P.pairing.form x y) * S.indicator (fun _ => (1 : ℂ)) y =
      S.indicator (fun _ => ψ.complex (P.pairing.form x z)) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, mul_one, (hSgood y hy).1]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]
  have hr : ∀ y, S.indicator (fun _ => (1 : ℂ)) y * P.iHat x y =
      S.indicator (fun _ => P.iHat x z) y := by
    intro y
    by_cases hy : y ∈ S
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy, one_mul, (hSgood y hy).2]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  change ∫ y, ψ.complex (P.pairing.form x y) * S.indicator (fun _ => (1 : ℂ)) y ∂P.dx =
    ∫ y, S.indicator (fun _ => (1 : ℂ)) y * P.iHat x y ∂P.dx at hk
  simp only [hl, hr] at hk
  rw [integral_indicator_const _ hSo.measurableSet,
    integral_indicator_const _ hSo.measurableSet] at hk
  have := dx_haar P
  have hpos : P.dx.real S ≠ 0 := by
    rw [measureReal_def]
    exact (ENNReal.toReal_pos (hSo.measure_pos P.dx ⟨z, hzS⟩).ne' hSc.measure_lt_top.ne).ne'
  exact ((smul_right_injective ℂ hpos) hk).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- On the Lie algebra of a commutative group scheme, the bilinear form whose Gram matrix in a
chosen basis is the identity is a pairing, since the adjoint action is trivial. -/
def basisPairing (hc : IsCommMonObj G.X) : Pairing G where
  form := Matrix.toBilin (Module.finBasis F (Space G)) 1
  symmetric := (_root_.Matrix.isSymm_toBilin_iff_isSymm _).mpr _root_.Matrix.isSymm_one
  nonsingular := (Matrix.nondegenerate_toBilin_iff _).mpr
    (Matrix.nondegenerate_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero))
  invariant g x y := by rw [smul_eq hc, smul_eq hc]

/-- For a torus every Weyl sum has a single term, the integral over the Lie algebra. -/
theorem weylSum_iff (hT : IsTorus G) (P : Kernel G ψ) (C : Cartans G) (φ : Space G → ℂ)
    (v : ℂ) : P.WeylSum C φ v ↔ Integrable φ P.dx ∧ v = ∫ y, φ y ∂P.dx := by
  have hc := hT.isCommMonObj
  obtain ⟨i₀, -, -⟩ := C.covers 0 (regular hT 0)
  have : Unique (Fin C.n) := ⟨⟨i₀⟩, fun i => C.unique i i₀ 1 (sendsTorus_one hc _ _)⟩
  have hsum : ∑ i, (weylOrder G (C.point i) : ℂ)⁻¹ *
      ∫ z : Cartan G (C.point i), φ z.val ∂P.dZ (C.point i) = ∫ y, φ y ∂P.dx := by
    rw [Fintype.sum_unique, weylOrder_eq_one hc, Nat.cast_one, inv_one, one_mul,
      integral_dZ hT]
  unfold Kernel.WeylSum
  rw [hsum]
  exact and_congr_left' ⟨fun h => (integrable_dZ hT P _ φ).mp (h i₀),
    fun h _ => (integrable_dZ hT P _ φ).mpr h⟩

/-- For a torus and every group Haar measure, the kernel whose Fourier kernel is the
positive-sign bicharacter satisfies the analytic characterization. -/
theorem exists_kernel (hT : IsTorus G) (dg : Ambient G) :
    ∃ P : Kernel G ψ, P.dg = dg ∧ P.IsKernel := by
  have hc := hT.isCommMonObj
  have hG := hT.isConnectedReductive
  let B : Pairing G := basisPairing hc
  obtain ⟨-, h⟩ := orbitMeasures G hG ψ B
  obtain ⟨m, hcoh, hm⟩ := h dg
  let P : Kernel G ψ := ⟨B, dg, m, fun x z => ψ.complex (B.form x z)⟩
  obtain ⟨a, ⟨ha, hamb⟩, -⟩ := ambientExponentialExists G hG dg P.dx (dx_haar P)
  let N : P.Normalization :=
    { a := a
      b := fun _ => 1
      positive := ha
      ambient := hamb
      toralPositive := fun _ _ => one_pos
      toral := fun x hx => by
        change CartanExponential G x (ENNReal.ofReal 1 • P.dZ x) (m x hx).dh
        rw [ENNReal.ofReal_one, one_smul]
        exact (hm x hx).2 }
  set c : ℂ := ((P.measures 0 (regular hT 0)).ν.real Set.univ : ℂ) with hcdef
  have hν : ∀ z, ((P.measures z (regular hT z)).ν.real Set.univ : ℂ) = c := fun z => by
    rw [hcdef, measureReal_def, measureReal_def, measure_univ_eq hT P hcoh z 0]
  have hratio : ∀ (N' : P.Normalization) z, ((N'.a / N'.b z : ℝ) : ℂ) = c := fun N' z => by
    rw [← measureReal_univ hT P N' z, hν]
  have hJ : ∀ z (f : SchwartzBruhat (Space G)), P.J z f = c * f.val z := fun z f => by
    rw [J_eq hT P z f, hν]
  have he := isSelfDualBicharacter_pairingCharacter ψ B.symmetric B.nonsingular
  have := dx_haar P
  have hψ : ∀ x, Continuous fun z => ψ.complex (B.form x z) := fun x =>
    (he.isLocallyConstant.comp_continuous (continuous_const.prodMk continuous_id)).continuous
  have hint : ∀ x (f : SchwartzBruhat (Space G)),
      Integrable (fun z => ψ.complex (B.form x z) * f.val z) P.dx := fun x f =>
    ((hψ x).mul f.2.1.continuous).integrable_of_hasCompactSupport f.2.2.mul_left
  refine ⟨P, rfl, ?_⟩
  exact
    { reductive := hG
      coherent := hcoh
      cartans := ⟨torusCartans hT⟩
      weyl := fun x _ => by rw [weylOrder_eq_one hc x]; exact one_pos
      haar := fun x hx => (hm x hx).1
      normalization := ⟨N⟩
      converges := fun x hx f => by
        have : IsFiniteMeasure (P.measures x hx).ν :=
          ⟨orbitMeasure_univ_lt_top (torus_eq_top hc x) (P.measures x hx)⟩
        refine (integrable_const (f.val x)).congr (Eventually.of_forall fun q => ?_)
        induction q using Quotient.inductionOn with
        | h g => exact (congrArg f.val (smul_eq hc g⁻¹ x)).symm
      integration := fun N' C f => by
        have hpt : ∀ z, (↑(N'.b z / N'.a * lieDiscriminantFactor F z) : ℂ) * P.J z f =
            f.val z := fun z => by
          have ha' := N'.positive
          have hb' := N'.toralPositive z (regular hT z)
          rw [J_eq hT P z f, measureReal_univ hT P N' z,
            lieDiscriminantFactor_eq_one F (lie_eq_zero hc z), ← mul_assoc,
            ← Complex.ofReal_mul, show N'.b z / N'.a * 1 * (N'.a / N'.b z) = 1 by field_simp,
            Complex.ofReal_one, one_mul]
        refine (weylSum_iff hT P C _ _).mpr ⟨?_, ?_⟩
        · exact f.2.1.continuous.integrable_of_hasCompactSupport f.2.2 |>.congr
            (Eventually.of_forall fun z => (hpt z).symm)
        · exact (integral_congr_ae (Eventually.of_forall hpt)).symm
      zero := fun x z h => (h.elim (· (regular hT x)) (· (regular hT z))).elim
      locallyConstant := fun x z _ _ => he.isLocallyConstant.eventually_eq (x, z)
      invariant := fun g h x z => by
        change ψ.complex (B.form (g • x) (h • z)) = ψ.complex (B.form x z)
        rw [smul_eq hc g x, smul_eq hc h z]
      represents := fun N' x _ f => by
        have hd : ∀ z, P.density N' x z = c * ψ.complex (B.form x z) := fun z => by
          rw [Kernel.density, lieDiscriminantFactor_eq_one F (lie_eq_zero hc z), div_one,
            hratio N' z]
        refine ⟨(hint x f).const_mul c |>.congr (Eventually.of_forall fun z => ?_), ?_⟩
        · dsimp only
          rw [hd]
          ring
        · rw [hJ x (P.hat f)]
          change c * ∫ y, ψ.complex (B.form x y) * f.val y ∂P.dx = _
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hd]
          ring
      expansion := fun C x _ f => by
        refine (weylSum_iff hT P C _ _).mpr ⟨(hint x f).const_mul c |>.congr
          (Eventually.of_forall fun z => ?_), ?_⟩
        · dsimp only
          rw [hJ]
          ring
        · rw [hJ x (P.hat f)]
          change c * ∫ y, ψ.complex (B.form x y) * f.val y ∂P.dx = _
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only
          rw [hJ]
          ring }

end Value

end Langlands.Endoscopy.LieKernel.TorusTestProof

namespace Langlands.Endoscopy.LieKernel

open TorusTestProof in
/-- Proof of `TorusTestStatement`. -/
theorem torusTest : TorusTestStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hT
  have hc := hT.isCommMonObj
  exact ⟨fun x => ⟨regular hT x, lieDiscriminantFactor_eq_one F (lie_eq_zero hc x),
      weylOrder_eq_one hc x⟩,
    fun ψ => ⟨fun dg => exists_kernel hT dg, fun P hP =>
      ⟨fun N x f => by rw [J_eq hT P x f, measureReal_univ hT P N x],
        fun x z => iHat_eq hT P hP x z⟩⟩⟩

end Langlands.Endoscopy.LieKernel
