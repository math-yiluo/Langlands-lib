import Langlands.Endoscopy.LieKernel.NonstandardChangeTransport

/-! # Invariance of the nonstandard comparison under a change of Fourier data -/

noncomputable section

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis Nonstandard MeasureTheory
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

set_option backward.isDefEq.respectTransparency false

section Haar

variable {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [LocallyCompactSpace V] [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]

/-- Two additive Haar measures that agree on all small open neighbourhoods of zero are
equal. -/
theorem addHaar_eq_of_nhds {m₁ m₂ : Measure V} [m₁.IsAddHaarMeasure] [m₂.IsAddHaarMeasure]
    {U : Set V} (hU : IsOpen U) (h0 : 0 ∈ U)
    (h : ∀ W ⊆ U, IsOpen W → 0 ∈ W → m₁ W = m₂ W) : m₁ = m₂ := by
  obtain ⟨C, hC, hC0, hCU⟩ := exists_compact_subset hU h0
  have hW := h (interior C) (interior_subset.trans hCU) isOpen_interior hC0
  have hk := Measure.isAddLeftInvariant_eq_smul m₁ m₂
  have hpos : m₂ (interior C) ≠ 0 := (isOpen_interior.measure_pos m₂ ⟨0, hC0⟩).ne'
  have hfin : m₂ (interior C) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt hC.measure_lt_top).ne
  rw [hk, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hW
  have h1 : (Measure.addHaarScalarFactor m₁ m₂ : ENNReal) = 1 :=
    (ENNReal.mul_left_inj hpos hfin).mp (hW.trans (one_mul _).symm)
  have h2 : Measure.addHaarScalarFactor m₁ m₂ = 1 := by exact_mod_cast h1
  rw [hk, h2, one_smul]

end Haar

section Measures

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

open Classical in
/-- Two families of torus measures differ on each regular torus by a positive scalar. -/
theorem exists_torus_ratio {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    (P' : Kernel G ψ') :
    ∃ c : Space G → ℝ, ∀ x (hx : Regular G x), 0 < c x ∧
      (P'.measures x hx).dh = ENNReal.ofReal (c x) • (P.measures x hx).dh := by
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  refine ⟨fun x => if hx : Regular G x then
    (Measure.haarScalarFactor (P'.measures x hx).dh (P.measures x hx).dh : ℝ) else 1,
    fun x hx => ?_⟩
  have : LocallyCompactSpace (MulAction.stabilizer (rationalPoints G) x) :=
    (P.measures x hx).closed.locallyCompactSpace
  have : SecondCountableTopology (MulAction.stabilizer (rationalPoints G) x) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  simp only [hx, dite_true]
  refine ⟨NNReal.coe_pos.mpr (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _), ?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact Measure.isMulLeftInvariant_eq_smul _ _

theorem cartanExponential_smul {x : Space G} {dV : Measure (Cartan G x)}
    {dt : Measure (torus G x)} (h : CartanExponential G x dV dt) (c : ENNReal) :
    CartanExponential G x (c • dV) (c • dt) := by
  obtain ⟨U, hU, h0, huniq, hmass⟩ := h
  refine ⟨U, hU, h0, huniq, fun W hW hWo hW0 => ?_⟩
  rw [Measure.smul_apply, Measure.smul_apply, hmass W hW hWo hW0]

/-- The exponential chart determines an additive Haar measure on the Cartan. -/
theorem cartanExponential_unique {x : Space G} {m₁ m₂ : Measure (Cartan G x)}
    [m₁.IsAddHaarMeasure] [m₂.IsAddHaarMeasure] {dt : Measure (torus G x)}
    (h₁ : CartanExponential G x m₁ dt) (h₂ : CartanExponential G x m₂ dt) : m₁ = m₂ := by
  have := ChangeMeasures.isModuleTopology_cartan (G := G) x
  have := IsModuleTopology.isTopologicalAddGroup F (Cartan G x)
  have := locallyCompactSpace_of_finiteDimensional F (Cartan G x)
  have := secondCountableTopology_of_finiteDimensional F (Cartan G x)
  obtain ⟨U₁, hU₁, h₀₁, -, hm₁⟩ := h₁
  obtain ⟨U₂, hU₂, h₀₂, -, hm₂⟩ := h₂
  refine addHaar_eq_of_nhds (hU₁.inter hU₂) ⟨h₀₁, h₀₂⟩ fun W hW hWo hW0 => ?_
  rw [hm₁ W (hW.trans Set.inter_subset_left) hWo hW0,
    hm₂ W (hW.trans Set.inter_subset_right) hWo hW0]

end Measures

section Orbits

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- An equivariant linear automorphism carries an orbit presentation of one set to an orbit
presentation of a set it maps onto. -/
def orbitsTransport {C C' : Set (Space G)} (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (h₁ : ∀ x ∈ C, τ x ∈ C') (h₂ : ∀ y ∈ C', τ.symm y ∈ C) (D : Orbits G C) : Orbits G C' where
  n := D.n
  point i := τ (D.point i)
  reps := by
    refine ⟨fun i => h₁ _ (D.reps.mem i), fun y hy => ?_, fun i j hij => ?_⟩
    · obtain ⟨i, g, hg⟩ := D.reps.covers _ (h₂ y hy)
      refine ⟨i, g, ?_⟩
      change g • τ (D.point i) = y
      have hg' : g • D.point i = τ.symm y := hg
      rw [← hτ, hg']
      exact τ.apply_symm_apply y
    · obtain ⟨g, hg⟩ := hij
      apply D.reps.separates i j
      refine ⟨g, τ.injective ?_⟩
      change τ (g • D.point i) = τ (D.point j)
      rw [hτ]
      exact hg

@[simp] theorem orbitsTransport_point {C C' : Set (Space G)} (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x)
    (h₁ : ∀ x ∈ C, τ x ∈ C') (h₂ : ∀ y ∈ C', τ.symm y ∈ C) (D : Orbits G C) (i : Fin D.n) :
    (orbitsTransport τ hτ h₁ h₂ D).point i = τ (D.point i) := rfl

/-- The inverse of an equivariant automorphism is equivariant. -/
theorem symm_equivariant (τ : Space G ≃ₗ[F] Space G)
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) :
    ∀ (g : rationalPoints G) x, τ.symm (g • x) = g • τ.symm x := by
  intro g x
  apply τ.injective
  rw [hτ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

end Orbits

section Pair

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] {A B : DiagramPinned F K}
  {ψ ψ' : UnitaryAdditiveCharacter F}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 2000000 in
/-- Compatibility of both pairs of kernels at the same Cartan identification forces equal
ratios of torus measures on the two sides. -/
theorem ratio_match {P : Kernel A.group ψ} {Q : Kernel B.group ψ} {P' : Kernel A.group ψ'}
    {Q' : Kernel B.group ψ'} {x : Space A.group} {y : Space B.group}
    {e : Cartan A.group x ≃ₗ[F] Cartan B.group y}
    (hcomp : CompatibleAt P Q x y e) (hcomp' : CompatibleAt P' Q' x y e)
    (hx : Regular A.group x) (hy : Regular B.group y) {cx cy : ℝ} (hcx : 0 < cx) (hcy : 0 < cy)
    (hP : (P'.measures x hx).dh = ENNReal.ofReal cx • (P.measures x hx).dh)
    (hQ : (Q'.measures y hy).dh = ENNReal.ofReal cy • (Q.measures y hy).dh) : cx = cy := by
  obtain ⟨hx₁, hy₁, dV, hdV, hA, hB⟩ := hcomp.2
  obtain ⟨hx₂, hy₂, dV', hdV', hA', hB'⟩ := hcomp'.2
  have := ChangeMeasures.isModuleTopology_cartan (G := A.group) x
  have := ChangeMeasures.isModuleTopology_cartan (G := B.group) y
  have : IsTopologicalAddGroup (Cartan A.group x) :=
    IsModuleTopology.isTopologicalAddGroup F (Cartan A.group x)
  have : IsTopologicalAddGroup (Cartan B.group y) :=
    IsModuleTopology.isTopologicalAddGroup F (Cartan B.group y)
  have : SecondCountableTopology (Cartan A.group x) :=
    secondCountableTopology_of_finiteDimensional F (Cartan A.group x)
  have : SecondCountableTopology (Cartan B.group y) :=
    secondCountableTopology_of_finiteDimensional F (Cartan B.group y)
  have := locallyCompactSpace_of_finiteDimensional F (Cartan B.group y)
  have : MeasurableAdd (Cartan A.group x) := inferInstance
  have : MeasurableAdd (Cartan B.group y) := inferInstance
  have : MeasurableConstVAdd (Cartan A.group x) (Cartan A.group x) := inferInstance
  have : MeasurableConstVAdd (Cartan B.group y) (Cartan B.group y) := inferInstance
  let T := HarmonicAnalysis.linearEquivToContinuousAddEquiv (F := F) e
  have hmap : dV.map e = dV.map T := rfl
  have : (dV.map e).IsAddHaarMeasure := by
    rw [hmap]
    exact T.isAddHaarMeasure_map dV
  have hcx0 : ENNReal.ofReal cx ≠ 0 := ENNReal.ofReal_pos.mpr hcx |>.ne'
  have hcy0 : ENNReal.ofReal cy ≠ 0 := ENNReal.ofReal_pos.mpr hcy |>.ne'
  have : (ENNReal.ofReal cx • dV).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul dV hcx0 ENNReal.ofReal_ne_top
  have : (ENNReal.ofReal cy • dV.map e).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ hcy0 ENNReal.ofReal_ne_top
  have : (dV'.map e).IsAddHaarMeasure := by
    change (dV'.map T).IsAddHaarMeasure
    exact T.isAddHaarMeasure_map dV'
  have e1 : dV' = ENNReal.ofReal cx • dV := by
    refine cartanExponential_unique hA' ?_
    rw [hP]
    exact cartanExponential_smul hA _
  have e2 : dV'.map e = ENNReal.ofReal cy • dV.map e := by
    refine cartanExponential_unique hB' ?_
    rw [hQ]
    exact cartanExponential_smul hB _
  have e3 : (ENNReal.ofReal cx • dV).map e = ENNReal.ofReal cx • dV.map e :=
    Measure.map_smul _ T.continuous.measurable.aemeasurable
  rw [e1, e3] at e2
  obtain ⟨C, hC, hC0, -⟩ := exists_compact_subset isOpen_univ (Set.mem_univ (0 : Cartan B.group y))
  have hpos : dV.map e (interior C) ≠ 0 := (isOpen_interior.measure_pos _ ⟨0, hC0⟩).ne'
  have hfin : dV.map e (interior C) ≠ ⊤ :=
    ((measure_mono interior_subset).trans_lt hC.measure_lt_top).ne
  have h3 := congrArg (fun m : Measure (Cartan B.group y) => m (interior C)) e2
  simp only [Measure.smul_apply, smul_eq_mul] at h3
  have h4 := (ENNReal.mul_left_inj hpos hfin).mp h3
  exact (ENNReal.ofReal_eq_ofReal_iff hcx.le hcy.le).mp h4

/-- Two automorphisms of corresponding Cartans intertwined by a Cartan identification have
the same determinant. -/
theorem det_match {x : Space A.group} {y : Space B.group}
    {e : Cartan A.group x ≃ₗ[F] Cartan B.group y} {τA : Space A.group → Space A.group}
    {τB : Space B.group → Space B.group} (hτA : ∀ v ∈ Cartan A.group x, τA v ∈ Cartan A.group x)
    (hint : ∀ v : Cartan A.group x, (e ⟨τA v.val, hτA _ v.property⟩).val = τB (e v).val)
    {eA : Cartan A.group x ≃ₗ[F] Cartan A.group x} {eB : Cartan B.group y ≃ₗ[F] Cartan B.group y}
    (heA : ∀ v, (eA v).val = τA v.val) (heB : ∀ v, (eB v).val = τB v.val) :
    LinearEquiv.det eB = LinearEquiv.det eA := by
  have h : eB = (e.symm.trans eA).trans e := by
    ext w
    have h1 : eA (e.symm w) = ⟨τA (e.symm w).val, hτA _ (e.symm w).property⟩ :=
      Subtype.ext (heA _)
    simp only [LinearEquiv.trans_apply, h1]
    rw [heB, hint, LinearEquiv.apply_symm_apply]
  rw [h, LinearEquiv.det_conj]

end Pair

section Main

variable {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [IsAlgClosure F K] {A B : DiagramPinned F K}

open NonstandardChangeGamma NonstandardChangeTransport

/-- The point transported from a regular toral point by a change of Fourier pairing is
regular. -/
theorem toralRegular_transport (hW : WeilRootChangeStatement.{0}) {D : DiagramPinned F K}
    (hG : IsConnectedReductive D.group) {ψ ψ' : UnitaryAdditiveCharacter F}
    (P : Kernel D.group ψ) (P' : Kernel D.group ψ')
    {τ : Space D.group ≃ₗ[F] Space D.group}
    (rel : ∀ v w, ψ'.complex (P'.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    {x₀ : D.lie} (hx₀ : Regular D.group x₀) {X : ToralPoint D.datum K} (hX : ToralRegular X)
    {g : Lie.AffinePoints D.group K} (h₀ : AtTorus D g x₀ X) {X'' : ToralPoint D.datum K}
    (h₀' : AtTorus D g (τ x₀) X'') : ToralRegular X'' := by
  obtain ⟨⟨C⟩, hC⟩ := hW (K := K) D.group hG ψ ψ' P P' τ rel x₀ hx₀
  obtain ⟨t', a, a', ht', -, -, hv, -⟩ := hC C
  choose U hU using fun v : lieKernel C.T.toGrp F =>
    IdentifiedCentralizersProof.exists_toral hX h₀ (NonstandardChangeCharts.chart_mem_centralizer C v)
  obtain ⟨Φ, hΦ⟩ := NonstandardChangeCharts.exists_root_equiv hG C
    (isSplitTorus_chart (K := K) C) g U hU hX h₀
  have hUt : U t' = X'' := by
    have h1 := hU t'
    have h2 : Additive.ofMul (Lie.targetMap C.i F t') = τ x₀ := congrArg Additive.ofMul ht'
    rw [h2] at h1
    exact IdentifiedCentralizersProof.atTorus_unique h1 h₀'
  intro j
  have h3 := (hv (Φ.symm j).val (Φ.symm j).property).2
  have h4 := hΦ (Φ.symm j) t'
  rw [Equiv.apply_symm_apply, hUt] at h4
  rw [← h4]
  change NonstandardChangeRoots.chartValue K t' (Φ.symm j).val ≠ 0
  rw [show NonstandardChangeRoots.chartValue K t' (Φ.symm j).val = (a' (Φ.symm j).val : K)
    from h3.symm]
  exact Units.ne_zero _

set_option maxHeartbeats 4000000 in
/-- The comparison for one pair of compatible kernels implies the comparison for any other. -/
theorem comparison_of (hW : WeilRootChangeStatement.{0}) (hK : KernelChangeStatement.{0})
    (T : LeviTriple A B) {ψ ψ' : UnitaryAdditiveCharacter F}
    {P : Kernel A.group ψ} {Q : Kernel B.group ψ} {P' : Kernel A.group ψ'}
    {Q' : Kernel B.group ψ'} (hc : NonstandardCompatible T P Q)
    (hc' : NonstandardCompatible T P' Q') (hPQ : NonstandardComparison T P Q) :
    NonstandardComparison T P' Q' := by
  intro X hX hneA hneB
  obtain ⟨hDne, hEne, -⟩ := hPQ X hX hneA hneB
  refine ⟨hDne, hEne, fun D E z w hzw => ?_⟩
  have hGA := hc.1.reductive
  have hGB := hc.2.1.reductive
  obtain ⟨τA, relA⟩ := (hK A.group ψ ψ' P P' hc.1 hc'.1).1.exists
  obtain ⟨τB, relB⟩ := (hK B.group ψ ψ' Q Q' hc.2.1 hc'.2.1).1.exists
  obtain ⟨eqA, rA, hrA, hlawA⟩ := (hK A.group ψ ψ' P P' hc.1 hc'.1).2 τA relA
  obtain ⟨eqB, rB, hrB, hlawB⟩ := (hK B.group ψ ψ' Q Q' hc.2.1 hc'.2.1).2 τB relB
  obtain ⟨cA, hcA⟩ := exists_torus_ratio P P'
  obtain ⟨cB, hcB⟩ := exists_torus_ratio Q Q'
  -- the scales agree at all compatible pairs
  have hmatch : ∀ X₀, ToralRegular X₀ → ∀ x ∈ stableToralClass A.pin X₀,
      ∀ y ∈ stableToralClass B.pin (T.lieMap X₀),
        Regular A.group x ∧ Regular B.group y ∧ cA x = cB y ∧ rA x = rB y := by
    intro X₀ hX₀ x hx y hy
    obtain ⟨e, hide, hcomp⟩ := hc.2.2 X₀ hX₀ x hx y hy
    obtain ⟨e', hide', hcomp'⟩ := hc'.2.2 X₀ hX₀ x hx y hy
    obtain rfl := identifiesCentralizersUnique T X₀ hX₀ x y e e' hide hide'
    obtain ⟨hxr, hyr, -⟩ := hcomp.2
    refine ⟨hxr, hyr, ratio_match hcomp hcomp' hxr hyr (hcA x hxr).1 (hcB y hyr).1
      (hcA x hxr).2 (hcB y hyr).2, ?_⟩
    obtain ⟨-, -, -, ⟨eA, heA, hrAx⟩, -⟩ := hrA x hxr
    obtain ⟨-, -, -, ⟨eB, heB, hrBy⟩, -⟩ := hrB y hyr
    have hτAx : ∀ v ∈ Cartan A.group x, τA v ∈ Cartan A.group x :=
      fun v hv => mem_cartan_map hGA τA eqA hv
    have hτBy : ∀ v ∈ Cartan B.group y, τB v ∈ Cartan B.group y :=
      fun v hv => mem_cartan_map hGB τB eqB hv
    rw [hrAx, hrBy, det_match hτAx (intertwine hc.2.1 relA relB hcomp hcomp' hτAx hτBy) heA heB]
  -- base points of the two classes and the transported toral point
  obtain ⟨x₀, hx₀⟩ := hneA
  obtain ⟨y₀, hy₀⟩ := hneB
  obtain ⟨e₀, hide₀, hcomp₀⟩ := hc.2.2 X hX x₀ hx₀ y₀ hy₀
  obtain ⟨e₀', hide₀', hcomp₀'⟩ := hc'.2.2 X hX x₀ hx₀ y₀ hy₀
  obtain rfl := identifiesCentralizersUnique T X hX x₀ y₀ e₀ e₀' hide₀ hide₀'
  have hτA₀ : ∀ v ∈ Cartan A.group x₀, τA v ∈ Cartan A.group x₀ :=
    fun v hv => mem_cartan_map hGA τA eqA hv
  have hτB₀ : ∀ v ∈ Cartan B.group y₀, τB v ∈ Cartan B.group y₀ :=
    fun v hv => mem_cartan_map hGB τB eqB hv
  have hint₀ : (e₀ ⟨τA x₀, hτA₀ x₀ (self_mem_centralizer x₀)⟩).val = τB y₀ :=
    (intertwine hc.2.1 relA relB hcomp₀ hcomp₀' hτA₀ hτB₀ ⟨x₀, self_mem_centralizer x₀⟩).trans
      (congrArg τB (identify_point hide₀))
  obtain ⟨g, h, hg₀, hh₀, hdir⟩ := id hide₀
  obtain ⟨X'', hgX, hhX⟩ := hdir ⟨τA x₀, hτA₀ x₀ (self_mem_centralizer x₀)⟩
  have hhX' : AtTorus B h (τB y₀) (T.lieMap X'') := hint₀ ▸ hhX
  have hx₀r : Regular A.group x₀ := (hmatch X hX x₀ hx₀ y₀ hy₀).1
  have hX'' : ToralRegular X'' := toralRegular_transport hW hGA P P' relA hx₀r hX hg₀ hgX
  have hA₁ : ∀ x ∈ stableToralClass A.pin X, τA x ∈ stableToralClass A.pin X'' :=
    fun x hx => class_transport hGA (τ := τA.toLinearMap) eqA hg₀ hgX hx
  have hA₂ : ∀ x ∈ stableToralClass A.pin X'', τA.symm x ∈ stableToralClass A.pin X :=
    fun x hx => class_transport hGA (τ := τA.symm.toLinearMap) (symm_equivariant τA eqA) hgX
      (by simpa using hg₀) hx
  have hB₁ : ∀ y ∈ stableToralClass B.pin (T.lieMap X), τB y ∈
      stableToralClass B.pin (T.lieMap X'') :=
    fun y hy => class_transport hGB (τ := τB.toLinearMap) eqB hh₀ hhX' hy
  have hB₂ : ∀ y ∈ stableToralClass B.pin (T.lieMap X''), τB.symm y ∈
      stableToralClass B.pin (T.lieMap X) :=
    fun y hy => class_transport hGB (τ := τB.symm.toLinearMap) (symm_equivariant τB eqB) hhX'
      (by simpa using hh₀) hy
  have hnew := (hPQ X'' hX'' ⟨_, hA₁ _ hx₀⟩ ⟨_, hB₁ _ hy₀⟩).2.2
    (orbitsTransport τA eqA hA₁ hA₂ D) (orbitsTransport τB eqB hB₁ hB₂ E) z w hzw
  unfold NonstandardAt at hnew ⊢
  simp only [orbitsTransport_point] at hnew
  -- the scales at the corresponding pair
  obtain ⟨X₁, hX₁, hz₁, hw₁⟩ := hzw
  obtain ⟨hzr, hwr, hczw, hrzw⟩ := hmatch X₁ hX₁ z hz₁ w hw₁
  obtain ⟨-, -, hc₀, hr₀⟩ := hmatch X hX x₀ hx₀ y₀ hy₀
  have hcz := (hcA z hzr).1
  have hrz := (hrA z hzr).2.2.1
  have hcx₀ := (hcA x₀ hx₀r).1
  have hrx₀ := (hrA x₀ hx₀r).2.2.1
  set κ : ℝ := cA z / rA z * (rA x₀ / cA x₀) with hκ
  have hP' : ∑ i, P'.iHat (D.point i) z = (κ : ℂ) * ∑ i, P.iHat (τA (D.point i)) z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨hDr, -, hcD, hrD⟩ := hmatch X hX _ (D.reps.mem i) y₀ hy₀
    rw [hlawA cA hcA _ _ hDr hzr]
    congr 2
    rw [hκ, hcD.trans hc₀.symm, hrD.trans hr₀.symm]
    field_simp
  have hQ' : ∑ j, Q'.iHat (E.point j) w = (κ : ℂ) * ∑ j, Q.iHat (τB (E.point j)) w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨-, hEr, hcE, hrE⟩ := hmatch X hX x₀ hx₀ _ (E.reps.mem j)
    rw [hlawB cB hcB _ _ hEr hwr]
    congr 2
    rw [hκ, ← hcE, ← hrE, ← hczw, ← hrzw]
    field_simp
  have hγ := gamma_change hW hK T hc hc' ⟨X₁, hX₁, hz₁, hw₁⟩
  have hPγ : P.gamma ≠ 0 := by
    intro h0
    have := (weil A.group ψ P).2.2.1
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hnew' : P.gamma * ∑ i, P.iHat (τA (D.point i)) z =
      Q.gamma * ∑ j, Q.iHat (τB (E.point j)) w := hnew
  rw [hP', hQ']
  apply mul_left_cancel₀ hPγ
  linear_combination ((κ : ℂ) * P'.gamma) * hnew' +
    ((κ : ℂ) * ∑ j, Q.iHat (τB (E.point j)) w) * hγ

end Main

/-- The single-group change formulas for the Weil index and for the kernel give the
invariance of the nonstandard comparison and the equality of the changes of Weil index. -/
theorem nonstandardChange_of (hW : WeilRootChangeStatement.{0})
    (hK : KernelChangeStatement.{0}) : NonstandardChangeStatement := by
  intro F K _ _ _ _ _ _ _ _ _ A B T ψ ψ' P Q P' Q' hc hc'
  exact ⟨⟨comparison_of hW hK T hc hc', comparison_of hW hK T hc' hc⟩,
    fun ⟨_, _, hzw⟩ => NonstandardChangeGamma.gamma_change hW hK T hc hc' hzw⟩

end Langlands.Endoscopy.LieKernel.NonstandardChangeComparison
