import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.BaseChange.Unitary.RegularUnitCentralizerPowers
import Langlands.BaseChange.Unitary.KottwitzUnitOrbitFormula
import Langlands.BaseChange.Unitary.SimilitudeRegularOrbitalMeasures
import Batteries.Tactic.OpenPrivate

/-! # Integrability of regular unit orbital integrals on similitude groups -/

noncomputable section

set_option autoImplicit false

open Filter Matrix Topology Polynomial MeasureTheory
open Langlands.GaloisCohomology.Local Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis.Distribution

open private SquareMapProperties squareMapProperties_of_equiv squareMapProperties_pi
  squareMapProperties_finiteAlgebra eventually_exists_fixed_sq from
  Langlands.BaseChange.Unitary.RegularUnitCentralizerPowers
open private exists_tendsto_conjugator component_charpoly_conj from Langlands.BaseChange.Unitary.RegularUnitIntegrability

namespace Langlands.BaseChange.Unitary

/-- If an element `x` has its conjugacy class in a closed set `S` on which nearby points are
conjugate by a compact open subgroup `K`, then only finitely many double cosets
`G_x g K` satisfy `g⁻¹ x g ∈ K`. -/
theorem finite_compactOpenDoubleCosets_of_locallyConjugate {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] (K : OpenSubgroup G)
    (hK : IsCompact (K : Set G)) (x : G) {S : Set G} (hS : IsClosed S)
    (hxS : ∀ g : G, g⁻¹ * x * g ∈ S)
    (hloc : ∀ y : S, ∀ᶠ z : S in 𝓝 y, ∃ k ∈ K, k * y.val * k⁻¹ = z.val) :
    Finite (compactOpenTwistedDoubleCosets (MonoidHom.id G) x K) := by
  classical
  let T : Set S := Subtype.val ⁻¹' (K : Set G)
  let C (y : S) : Set S := {z | ∃ k ∈ K, k * y.val * k⁻¹ = z.val}
  have hT : IsCompact T := hS.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  have hC (y : S) : IsOpen (C y) := isOpen_iff_mem_nhds.mpr fun z hz => by
    obtain ⟨a, ha, haz⟩ := hz
    refine (hloc z).mono ?_
    rintro w ⟨b, hb, hbw⟩
    refine ⟨b * a, K.toSubgroup.mul_mem hb ha, ?_⟩
    calc
      _ = b * (a * y.val * a⁻¹) * b⁻¹ := by group
      _ = _ := by rw [haz, hbw]
  have hcover : T ⊆ ⋃ y : S, C y := fun y _ =>
    Set.mem_iUnion.mpr ⟨y, 1, K.toSubgroup.one_mem, by simp⟩
  obtain ⟨F, hF⟩ := hT.elim_finite_subcover C hC hcover
  let J := compactOpenTwistedDoubleCosets (MonoidHom.id G) x K
  let point (d : J) : S := ⟨d.val.out⁻¹ * x * d.val.out, hxS _⟩
  have code_exists (d : J) : ∃ y : (F : Set S), point d ∈ C y.val := by
    have h := hF (show point d ∈ T from d.property)
    obtain ⟨y, hy⟩ := Set.mem_iUnion.mp h
    obtain ⟨hyF, hpy⟩ := Set.mem_iUnion.mp hy
    exact ⟨⟨y, hyF⟩, hpy⟩
  let code (d : J) := (code_exists d).choose
  let := F.finite_toSet.to_subtype
  refine Finite.of_injective code ?_
  intro d e h
  obtain ⟨a, ha, hap⟩ := (code_exists d).choose_spec
  obtain ⟨b, hb, hbp⟩ := (code_exists e).choose_spec
  change a * (code d).val.val * a⁻¹ = (point d).val at hap
  change b * (code e).val.val * b⁻¹ = (point e).val at hbp
  have hcen : (code d).val.val = (code e).val.val := congrArg (fun y => y.val.val) h
  let k := b * a⁻¹
  have hk : k ∈ K := K.toSubgroup.mul_mem hb (K.toSubgroup.inv_mem ha)
  have heq : k * (point d).val * k⁻¹ = (point e).val := by
    rw [← hap, hcen, ← hbp]
    dsimp [k]
    group
  let c := e.val.out * k * d.val.out⁻¹
  have hcx : c * x = x * c := by
    calc
      _ = e.val.out * (k * (point d).val * k⁻¹) * k * d.val.out⁻¹ := by
        dsimp [c, point]
        group
      _ = _ := by rw [heq]; dsimp [point, c]; group
  have hc : c ∈ twistedCentralizer (MonoidHom.id G) x := by
    change c⁻¹ * x * c = x
    rw [mul_assoc, ← hcx, inv_mul_cancel_left]
  have hde : DoubleCoset.mk (twistedCentralizer (MonoidHom.id G) x) K.toSubgroup d.val.out =
      DoubleCoset.mk (twistedCentralizer (MonoidHom.id G) x) K.toSubgroup e.val.out :=
    DoubleCoset.eq.mpr ⟨c, hc, k⁻¹, K.toSubgroup.inv_mem hk, by dsimp [c]; group⟩
  exact Subtype.ext (by simpa only [DoubleCoset.out_eq'] using hde)

namespace UnramifiedUnitaryDatum

universe u v

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u,v} n)

/-- The centralizer of a regular element of the matrix units is commutative. -/
abbrev centralizerCommGroup {γ : D.H} (hγ : D.IsRegularSemisimple γ) :
    CommGroup (Subgroup.centralizer {γ}) where
  __ := (inferInstance : Group (Subgroup.centralizer {γ}))
  mul_comm a b := Subtype.ext (Commute.units_of_val
    (D.commute_of_commute_regular hγ
      (show Commute (a : D.H) γ from
        Subgroup.mem_centralizer_singleton_iff.mp a.property).units_val
      (show Commute (b : D.H) γ from
        Subgroup.mem_centralizer_singleton_iff.mp b.property).units_val)).eq

private abbrev CentralizerComponentAlgebra (γ : D.H) (w : D.W) := AdjoinRoot (γ.val w).charpoly

private instance (γ : D.H) (w : D.W) :
    Module.Finite (D.B w) (CentralizerComponentAlgebra D γ w) :=
  (γ.val w).charpoly_monic.finite_adjoinRoot

private instance (γ : D.H) (w : D.W) : TopologicalSpace (CentralizerComponentAlgebra D γ w) :=
  moduleTopology (D.B w) (CentralizerComponentAlgebra D γ w)

private instance (γ : D.H) (w : D.W) :
    IsModuleTopology (D.B w) (CentralizerComponentAlgebra D γ w) :=
  ⟨rfl⟩

private instance (γ : D.H) (w : D.W) : IsTopologicalRing (CentralizerComponentAlgebra D γ w) :=
  IsModuleTopology.isTopologicalRing (D.B w) (CentralizerComponentAlgebra D γ w)

private theorem centralizerComponentAlgebra_isReduced {γ : D.H} (hγ : D.IsRegularSemisimple γ)
    (w : D.W) : IsReduced (CentralizerComponentAlgebra D γ w) := by
  let := (regularMatrixCentralizerAlgebra (D.B w) n (γ.val w) (hγ w)).1
  exact Algebra.FormallyUnramified.isReduced_of_field (D.B w) _

private theorem centralizer_squareMapProperties {γ : D.H} (hγ : D.IsRegularSemisimple γ) :
    let := D.centralizerCommGroup hγ
    SquareMapProperties (Subgroup.centralizer {γ}) := by
  classical
  let A := CentralizerComponentAlgebra D γ
  let M (w : D.W) := Matrix (Fin n) (Fin n) (D.B w)
  let eval (w : D.W) : A w →ₐ[D.B w] M w := charpolyRootEvaluation (γ.val w)
  have eval_inj (w : D.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (γ.val w) (hγ w)).2.2.1
  have eval_range (w : D.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (γ.val w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (γ.val w) (hγ w)).2.2.2 a
  let _ (w : D.W) : T2Space (A w) := (finiteAlgebraTopology (D.B w) (A w)).1
  have eval_emb (w : D.W) : IsClosedEmbedding (eval w) := by
    let : NontriviallyNormedField (D.B w) := LocalGalois.localNormedField (D.B w)
    let : CompleteSpace (D.B w) := LocalGalois.localNormedField_complete (D.B w)
    exact LinearMap.isClosedEmbedding_of_injective (f := (eval w).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (eval_inj w))
  let f (w : D.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let g : (∀ w, (A w)ˣ) →* D.H := ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hg (x : ∀ w, (A w)ˣ) : g x ∈ Subgroup.centralizer {γ} := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let fC := g.codRestrict (Subgroup.centralizer {γ}) hg
  have hfC : IsEmbedding fC := IsEmbedding.subtypeVal.of_comp_iff.mp
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding.comp
      (IsEmbedding.piMap fun w => (eval_emb w).units_map.isEmbedding))
  have hsurj : Function.Surjective fC := by
    intro c
    have preimage (t : Subgroup.centralizer {γ}) (w : D.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr
        (congrFun (show Commute (t : D.H) γ from
          Subgroup.mem_centralizer_singleton_iff.mp t.property).units_val.eq w)
    choose a ha using preimage c
    choose b hb using preimage c⁻¹
    have hab (w : D.W) : a w * b w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.val_inv w)
    have hba (w : D.W) : b w * a w = 1 := eval_inj w (by
      rw [map_mul, map_one, ha, hb]
      exact congrFun c.val.inv_val w)
    exact ⟨fun w => ⟨a w, b w, hab w, hba w⟩, Subtype.ext (Units.ext (funext ha))⟩
  let e := MulEquiv.ofBijective fC ⟨hfC.injective, hsurj⟩
  let eTop : (∀ w, (A w)ˣ) ≃ₜ* Subgroup.centralizer {γ} :=
    { e with
      continuous_toFun := hfC.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hfC.isInducing).continuous_invFun }
  let := D.centralizerCommGroup hγ
  apply squareMapProperties_of_equiv eTop.symm
  apply squareMapProperties_pi
  intro w
  let := centralizerComponentAlgebra_isReduced D hγ w
  exact squareMapProperties_finiteAlgebra (D.B w) (A w)

end UnramifiedUnitaryDatum

namespace SimilitudeModel

universe r u v

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

open Langlands.Shimura in
/-- The inverse adjoint of a similitude is its matrix divided by its multiplier. -/
theorem twist_matrixUnit (g : C.G) :
    C.unitary.twist (C.matrixUnit g) =
      (AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g))⁻¹ * C.matrixUnit g := by
  have h : C.matrixUnit g * C.unitary.involution.units (C.matrixUnit g) =
      AlgebraInvolution.scalarUnits (A := C.unitary.R) (C.multiplier g) :=
    (C.adjoint.mem_similitudes_iff_units g.val).mp g.property
  change C.unitary.involution.units (C.matrixUnit g)⁻¹ = _
  rw [AlgebraInvolution.units_inv, eq_inv_mul_of_mul_eq h, _root_.mul_inv_rev, inv_inv]

/-- Similitudes with the multiplier and the componentwise characteristic polynomials of `x`. -/
def regularFibre (x : C.G) : Set C.G :=
  {y | C.multiplier y = C.multiplier x ∧
    ∀ w, ((C.matrixUnit y).val w).charpoly = ((C.matrixUnit x).val w).charpoly}

theorem conj_mem_regularFibre (x g : C.G) : g⁻¹ * x * g ∈ C.regularFibre x := by
  refine ⟨?_, fun w => ?_⟩
  · rw [map_mul, map_mul, map_inv, mul_comm (C.multiplier g)⁻¹ (C.multiplier x), mul_assoc,
      inv_mul_cancel, mul_one]
  · have h := component_charpoly_conj C.unitary (C.matrixUnit g)⁻¹ (C.matrixUnit x) w
    rw [inv_inv] at h
    rw [map_mul, map_mul, map_inv]
    exact h

theorem isClosed_regularFibre [T2Space S] (x : C.G) : IsClosed (C.regularFibre x) := by
  let f (y : C.G) (w : C.unitary.W) :=
    charpolyCoeffs n (ContinuousMulEquiv.piUnits (C.matrixUnit y) w)
  have hf : Continuous f := continuous_pi fun w =>
    (continuous_charpolyCoeffs n).comp ((continuous_apply w).comp
      (ContinuousMulEquiv.piUnits.continuous_toFun.comp C.continuous_matrixUnit))
  have hm : Continuous C.multiplier := continuous_snd.comp continuous_subtype_val
  have h1 : IsClosed {y : C.G | C.multiplier y = C.multiplier x} :=
    isClosed_eq hm continuous_const
  have h2 : IsClosed {y : C.G | f y = f x} := isClosed_eq hf continuous_const
  convert h1.inter h2 using 1
  ext y
  change (_ ∧ ∀ w, _ = _) ↔ (_ ∧ f y = f x)
  exact and_congr Iff.rfl
    ⟨fun h => funext fun w => funext fun i => congrArg (fun p => p.coeff i.val) (h w),
      fun h w => charpoly_eq_of_coeff_eq _ _ (congrFun (congrFun h w))⟩

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

open Langlands.Shimura in
private theorem eventually_level_conjugate {x : C.G}
    (hx : C.unitary.IsRegularSemisimple (C.matrixUnit x)) (y : C.regularFibre x) :
    ∀ᶠ z : C.regularFibre x in 𝓝 y,
      ∃ k ∈ C.K.openSubgroup, k * y.val * k⁻¹ = z.val := by
  classical
  let D := C.unitary
  let my : D.H := C.matrixUnit y.val
  have hy : D.IsRegularSemisimple my := fun w => (y.property.2 w) ▸ hx w
  let f (z : C.regularFibre x) : D.H := C.matrixUnit z.val
  have hf : Tendsto f (𝓝 y) (𝓝 my) :=
    (C.continuous_matrixUnit.comp continuous_subtype_val).continuousAt
  obtain ⟨a, ha, he⟩ := exists_tendsto_conjugator D hy hf
    (Filter.Eventually.of_forall fun z w => (z.property.2 w).trans (y.property.2 w).symm)
  let s : D.H := AlgebraInvolution.scalarUnits (A := D.R) (C.multiplier y.val)
  have hs (t : D.H) : Commute s t := AlgebraInvolution.scalarUnits_commute _ t
  have htm : D.twist my = s⁻¹ * my := C.twist_matrixUnit y.val
  have hcomm (z : C.regularFibre x) (hz : a z * my * (a z)⁻¹ = f z) :
      Commute ((a z)⁻¹ * D.twist (a z)) my := by
    have htz : D.twist (f z) = s⁻¹ * f z := by
      have h := C.twist_matrixUnit z.val
      rwa [z.property.1, ← y.property.1] at h
    have e := congrArg D.twist hz
    rw [map_mul, map_mul, map_inv, htm, htz, ← hz] at e
    have e' : D.twist (a z) * my * (D.twist (a z))⁻¹ = a z * my * (a z)⁻¹ := by
      have h2 : s⁻¹ * (D.twist (a z) * my * (D.twist (a z))⁻¹) = s⁻¹ * (a z * my * (a z)⁻¹) := by
        rw [← e]
        simp only [mul_assoc]
        rw [← mul_assoc, (hs (D.twist (a z))).inv_left.eq, mul_assoc]
      exact mul_left_cancel h2
    change (a z)⁻¹ * D.twist (a z) * my = my * ((a z)⁻¹ * D.twist (a z))
    calc
      _ = (a z)⁻¹ * (D.twist (a z) * my * (D.twist (a z))⁻¹) * D.twist (a z) := by group
      _ = _ := by rw [e']; group
  let cen := Subgroup.centralizer ({my} : Set D.H)
  have mem_cen (t : D.H) : t ∈ cen ↔ Commute t my := Subgroup.mem_centralizer_singleton_iff
  have twist_mem (t : D.H) (ht : Commute t my) : Commute (D.twist t) my := by
    have h := ht.map D.twist
    rw [htm] at h
    have h3 := (hs (D.twist t)).symm.mul_right h
    rwa [mul_inv_cancel_left] at h3
  let σ0 (c : cen) : cen :=
    ⟨(D.twist c.val)⁻¹, (mem_cen _).mpr (twist_mem _ ((mem_cen _).mp c.property)).inv_left⟩
  have σ0_σ0 (c : cen) : σ0 (σ0 c) = c := Subtype.ext (by
    change (D.twist (D.twist c.val)⁻¹)⁻¹ = c.val
    simp)
  let σ : MulAut cen :=
    { toFun := σ0
      invFun := σ0
      left_inv := σ0_σ0
      right_inv := σ0_σ0
      map_mul' := fun c d => by
        have h : σ0 (c * d) = σ0 d * σ0 c := Subtype.ext (by
          change (D.twist (c.val * d.val))⁻¹ = (D.twist d.val)⁻¹ * (D.twist c.val)⁻¹
          rw [map_mul, _root_.mul_inv_rev])
        exact h.trans ((D.centralizerCommGroup hy).mul_comm _ _) }
  have hσ : Continuous σ := ((D.continuous_twist.comp continuous_subtype_val).inv).subtype_mk _
  let pH (z : C.regularFibre x) : D.H := (a z)⁻¹ * D.twist (a z)
  have hpH : Tendsto pH (𝓝 y) (𝓝 1) := by
    have ht := D.continuous_twist.continuousAt.tendsto.comp ha
    change Tendsto (fun z => D.twist (a z)) (𝓝 y) (𝓝 (D.twist 1)) at ht
    rw [map_one] at ht
    simpa only [inv_one, mul_one] using ha.inv.mul ht
  have pfix (z : C.regularFibre x) (hz : a z * my * (a z)⁻¹ = f z) :
      σ ⟨pH z, (mem_cen _).mpr (hcomm z hz)⟩ = ⟨pH z, (mem_cen _).mpr (hcomm z hz)⟩ :=
    Subtype.ext (by
      change (D.twist ((a z)⁻¹ * D.twist (a z)))⁻¹ = (a z)⁻¹ * D.twist (a z)
      simp)
  let p (z : C.regularFibre x) : fixedSubgroup σ :=
    if hz : a z * my * (a z)⁻¹ = f z then
      ⟨⟨pH z, (mem_cen _).mpr (hcomm z hz)⟩, pfix z hz⟩
    else 1
  have hp : Tendsto p (𝓝 y) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_subtype_rng.mpr
    refine hpH.congr' ?_
    exact he.mono fun z hz => by
      change pH z = (p z).val.val
      dsimp only [p]
      rw [dite_eq_left hz]
  have hK : (D.KH.subgroup : Set D.H) ∈ 𝓝 1 :=
    D.KH.openSubgroup.isOpen.mem_nhds D.KH.subgroup.one_mem
  let U : Set cen := Subtype.val ⁻¹' (D.KH.subgroup : Set D.H)
  have hU : U ∈ 𝓝 1 := continuous_subtype_val.continuousAt.tendsto hK
  let := D.centralizerCommGroup hy
  have hsq := hp.eventually
    (eventually_exists_fixed_sq σ hσ (D.centralizer_squareMapProperties hy) hU)
  filter_upwards [he, ha.eventually hK, hsq] with z hz haK hs
  obtain ⟨t, htK, ht⟩ := hs
  let v : D.H := t.val.val
  have hv : D.twist v = v⁻¹ := by
    have e := congrArg (fun q : cen => q.val) t.property
    change (D.twist v)⁻¹ = v at e
    exact inv_eq_iff_eq_inv.mp e
  have hs' : v ^ 2 = pH z := by
    have h := congrArg (fun q : fixedSubgroup σ => q.val.val) ht
    change v ^ 2 = (p z).val.val at h
    dsimp only [p] at h
    rwa [dite_eq_left hz] at h
  let k := a z * v
  have hk : k ∈ D.G := by
    apply (D.mem_G_iff k).mpr
    change D.twist (a z * v) = a z * v
    rw [map_mul, hv]
    calc
      _ = a z * (pH z) * v⁻¹ := by dsimp [pH]; group
      _ = _ := by rw [← hs', pow_two]; group
  have hkK : C.unitaryInclusion ⟨k, hk⟩ ∈ C.K.openSubgroup :=
    show k ∈ D.KH.subgroup from D.KH.subgroup.mul_mem haK htK
  refine ⟨C.unitaryInclusion ⟨k, hk⟩, hkK, C.matrixUnit_injective ?_⟩
  rw [map_mul, map_mul, map_inv]
  change k * my * k⁻¹ = f z
  have hc : Commute v my := (mem_cen _).mp t.val.property
  calc
    _ = a z * (v * my * v⁻¹) * (a z)⁻¹ := by dsimp [k]; group
    _ = f z := by rw [hc.eq, mul_assoc my, mul_inv_cancel, mul_one, hz]

/-- The ordinary unit orbital integral of a regular similitude has finite double-coset
support. -/
theorem finite_regularUnitDoubleCosets (x : C.G)
    (hx : C.unitary.IsRegularSemisimple (C.matrixUnit x)) :
    Finite (compactOpenTwistedDoubleCosets (MonoidHom.id C.G) x C.K.openSubgroup) :=
  finite_compactOpenDoubleCosets_of_locallyConjugate C.K.openSubgroup C.K.isCompact x
    (C.isClosed_regularFibre x) (C.conj_mem_regularFibre x) (C.eventually_level_conjugate hx)

section Integrability

attribute [local instance high] borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] borelSpace leftQuotient_borelSpace

/-- The ordinary orbital integral of the unit of the spherical Hecke algebra at a regular
similitude is integrable for every compatible quotient measure, when the ambient Haar measure
gives the hyperspecial level volume one. -/
theorem integrable_regularUnit {X : Set C.G} (x : X) (hx : C.IsRegularSemisimple x.val)
    (μ : Measure C.G) [μ.IsHaarMeasure] (hμ : μ (C.K.subgroup : Set C.G) = 1)
    (o : RegularOrbitalMeasures (MonoidHom.id C.G) μ X) :
    Integrable (twistedOrbitFunction (MonoidHom.id C.G) x.val
      (C.sphericalUnit : C.G → ℂ)) (o.quotient x) := by
  let : SecondCountableTopology C.G := C.secondCountableTopology_similitudes
  have hC := isClosed_twistedCentralizer (MonoidHom.id C.G)
    (continuous_id : Continuous (id : C.G → C.G)) x.val
  let : LocallyCompactSpace (twistedCentralizer (MonoidHom.id C.G) x.val) :=
    hC.locallyCompactSpace
  let : SecondCountableTopology (twistedCentralizer (MonoidHom.id C.G) x.val) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let := o.haar x
  let := o.rightInvariant x
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : (o.centralizer x).Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact (unitOrbitFormula_of_compatible (MonoidHom.id C.G) x.val C.K.openSubgroup (fun _ h => h)
    C.K.isCompact hC μ (o.centralizer x) (o.quotient x) (o.compatible x) hμ).2.2
    (C.finite_regularUnitDoubleCosets x.val hx)

end Integrability

end SimilitudeModel

end Langlands.BaseChange.Unitary
