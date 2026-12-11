import Langlands.BaseChange.Unitary.SimilitudeRegularCentralizers
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Closed conjugacy classes of regular semisimple unitary similitudes

The conjugacy class of a regular semisimple element `γ` of the similitude group is closed.
It lies in the closed fibre of elements with the multiplier of `γ` and the characteristic
polynomials of `γ` in every component. Each conjugacy class meets this fibre in a relatively
open set. An element `z` of the fibre near a regular `y` is `a y a⁻¹` for a unit `a` near `1`.
The self-adjoint unit `a* a` commutes with `y` and is near `1`, so it is the square `s²` of a
self-adjoint unit `s` of the centralizer of `y`. Then `a s⁻¹` is unitary and conjugates `y`
to `z`. Closedness gives integrability of regular orbital integrals of continuous compactly
supported functions. -/

noncomputable section

set_option autoImplicit false

open Filter Matrix Topology
open Langlands.Shimura Langlands.TraceFormula Langlands.HarmonicAnalysis.Distribution
open Langlands.GaloisCohomology.Local MeasureTheory

namespace Langlands.BaseChange.Unitary

universe u v r

/-- Squaring has finitely many square roots of one and is an open map. -/
private def SquareRootData (A : Type*) [CommGroup A] [TopologicalSpace A] : Prop :=
  Finite {a : A // a ^ 2 = 1} ∧ IsOpenMap (fun a : A => a ^ 2)

private theorem squareRootData_of_equiv
    {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ* B) (hB : SquareRootData B) : SquareRootData A := by
  let := hB.1
  refine ⟨?_, ?_⟩
  · refine Finite.of_injective (fun a : {a : A // a ^ 2 = 1} =>
      (⟨e a.val, by rw [← map_pow, a.property, map_one]⟩ : {b : B // b ^ 2 = 1})) ?_
    exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  · have heq : (fun a : A => a ^ 2) = e.symm ∘ (fun b : B => b ^ 2) ∘ e := by
      funext a
      simp
    rw [heq]
    exact e.symm.toHomeomorph.isOpenMap.comp (hB.2.comp e.toHomeomorph.isOpenMap)

private theorem squareRootData_pi {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    (h : ∀ i, SquareRootData (A i)) : SquareRootData (∀ i, A i) := by
  classical
  let _ (i : ι) := (h i).1
  refine ⟨?_, ?_⟩
  · let code (a : {a : (∀ i, A i) // a ^ 2 = 1}) : ∀ i, {x : A i // x ^ 2 = 1} :=
      fun i => ⟨a.val i, congrFun a.property i⟩
    refine Finite.of_injective code fun a b hab => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun hab i)
  · exact IsOpenMap.piMap (f := fun i (a : A i) => a ^ 2) (fun i => (h i).2)
      (by simp [Filter.cofinite_eq_bot])

private theorem squareRootData_field (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] :
    SquareRootData Kˣ := by
  let : NontriviallyNormedField K := LocalGalois.localNormedField K
  have h2 : (2 : K) ≠ 0 := by norm_num
  refine ⟨?_, ?_⟩
  · have h : Set.Finite ({1, -1} : Set Kˣ) := by simp
    exact (h.subset fun x hx => by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using
        Units.sq_eq_sq_iff_eq_or_eq_neg.mp (hx.trans (one_pow 2).symm)).to_subtype
  · let p : Kˣ →* Kˣ := powMonoidHom 2
    let f : Kˣ →* p.range := p.codRestrict p.range fun x => ⟨x, rfl⟩
    have hopen : IsOpen (p.range : Set Kˣ) := isOpen_range_powMonoidHom h2
    let : LocallyCompactSpace p.range := hopen.locallyCompactSpace
    let : ProperSpace K := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
    let : SigmaCompactSpace Kᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.isClosedEmbedding.sigmaCompactSpace
    let : SigmaCompactSpace Kˣ := Units.isClosedEmbedding_embedProduct.sigmaCompactSpace
    have hsurj : Function.Surjective f :=
      fun y => y.property.imp fun _ hy => Subtype.ext hy
    have hcont : Continuous f := (continuous_pow 2).subtype_mk _
    exact hopen.isOpenEmbedding_subtypeVal.isOpenMap.comp
      (f.isOpenMap_of_sigmaCompact hsurj hcont)

private theorem squareRootData_finiteAlgebra
    (F A : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    [TopologicalSpace A] [IsModuleTopology F A] : SquareRootData Aˣ := by
  let : IsArtinianRing A := IsArtinianRing.of_finite F A
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  let K (I : MaximalSpectrum A) := A ⧸ I.asIdeal
  let _ (I : MaximalSpectrum A) : Field (K I) := Ideal.Quotient.field I.asIdeal
  let _ (I : MaximalSpectrum A) : CharZero (K I) :=
    charZero_of_injective_algebraMap (algebraMap F (K I)).injective
  let _ (I : MaximalSpectrum A) : Module.Finite F (K I) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom F A (K I)).toLinearMap
      Ideal.Quotient.mk_surjective
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let _ (I : MaximalSpectrum A) : NontriviallyNormedField (K I) :=
    LocalField.FiniteExtension.normedField F (K I)
  let _ (I : MaximalSpectrum A) : TopologicalSpace (K I) :=
    (LocalField.FiniteExtension.normedField F (K I)).toUniformSpace.toTopologicalSpace
  let _ (I : MaximalSpectrum A) : NormedAlgebra F (K I) :=
    LocalField.FiniteExtension.normedAlgebra F (K I)
  let _ (I : MaximalSpectrum A) : IsModuleTopology F (K I) :=
    isModuleTopologyOfFiniteDimensional
  let e : A ≃ₐ[F] (∀ I, K I) := (IsArtinianRing.equivPi A).restrictScalars F
  let eTop : A ≃ₜ* (∀ I, K I) :=
    { e.toRingEquiv.toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearEquiv.toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }
  apply squareRootData_of_equiv
    ((Units.mapContinuousMulEquiv eTop).trans ContinuousMulEquiv.piUnits)
  apply squareRootData_pi
  intro I
  let : ValuativeRel (K I) := LocalField.FiniteExtension.valuativeRel F (K I)
  let : IsNonarchimedeanLocalField (K I) := LocalField.FiniteExtension.isLocalField F (K I)
  exact squareRootData_field (K I)

/-- Near `1`, every element fixed by a continuous automorphism is the square of a fixed
element in a prescribed neighborhood of `1`. -/
private theorem eventually_exists_fixed_sq {A : Type*} [CommGroup A]
    [TopologicalSpace A] [T1Space A] [IsTopologicalGroup A] (σ : MulAut A)
    (hσ : Continuous σ) (h : SquareRootData A)
    {U : Set A} (hU : U ∈ 𝓝 (1 : A)) :
    ∀ᶠ a : A in 𝓝 1, σ a = a → ∃ s : A, s ∈ U ∧ σ s = s ∧ s ^ 2 = a := by
  let E : Set A := {a | a ^ 2 = 1}
  let : Finite E := h.1
  have hE : IsClosed (E \ {1}) := (Set.toFinite E).sdiff.isClosed
  let d (p : A × A) := p.1⁻¹ * p.2
  have hd : Continuous d := continuous_fst.inv.mul continuous_snd
  have hN : d ⁻¹' (E \ {1})ᶜ ∈ 𝓝 ((1 : A), (1 : A)) := by
    apply (hE.isOpen_compl.preimage hd).mem_nhds
    change (1 : A)⁻¹ * 1 ∉ E \ {1}
    simp
  rw [nhds_prod_eq] at hN
  obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.mp hN
  let V := (U ∩ S) ∩ σ ⁻¹' T
  have hV : V ∈ 𝓝 (1 : A) := Filter.inter_mem (Filter.inter_mem hU hS)
    (hσ.continuousAt.preimage_mem_nhds (by simpa only [map_one] using hT))
  have hsq : (fun a : A => a ^ 2) '' V ∈ 𝓝 (1 : A) := by
    have hh := h.2.nhds_le (1 : A) (Filter.image_mem_map hV)
    simpa only [one_pow] using hh
  filter_upwards [hsq] with a ha hfix
  obtain ⟨s, hs, hsa⟩ := ha
  change s ^ 2 = a at hsa
  have he : s⁻¹ * σ s ∈ E := by
    change (s⁻¹ * σ s) ^ 2 = 1
    rw [mul_pow, inv_pow, ← map_pow, hsa, hfix, inv_mul_cancel]
  have hnot : s⁻¹ * σ s ∉ E \ {1} := hST (show (s, σ s) ∈ S ×ˢ T from ⟨hs.1.2, hs.2⟩)
  have heq : s⁻¹ * σ s = 1 := Set.mem_singleton_iff.mp (by
    by_contra hn
    exact hnot ⟨he, hn⟩)
  have hfixed : σ s = s := by
    calc
      σ s = s * (s⁻¹ * σ s) := by group
      _ = s := by rw [heq, mul_one]
  exact ⟨s, hs.1.1, hfixed, hsa⟩

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

/-- The centralizer of a unit in the ambient unit group. -/
abbrev unitCommutant (g : D.H) : Subgroup D.H := Subgroup.centralizer {g}

theorem mem_unitCommutant_iff {g s : D.H} : s ∈ D.unitCommutant g ↔ Commute s g :=
  Subgroup.mem_centralizer_singleton_iff

/-- The centralizer of a regular semisimple unit is commutative. -/
abbrev unitCommutantCommGroup {g : D.H} (hg : D.IsRegularSemisimple g) :
    CommGroup (D.unitCommutant g) where
  __ := (inferInstance : Group (D.unitCommutant g))
  mul_comm a b := Subtype.ext (Commute.units_of_val
    (D.commute_of_commute_regular hg
      (D.mem_unitCommutant_iff.mp a.property).units_val
      (D.mem_unitCommutant_iff.mp b.property).units_val)).eq

private abbrev CommutantAlgebra (g : D.H) (w : D.W) := AdjoinRoot (g.val w).charpoly

private instance (g : D.H) (w : D.W) : Module.Finite (D.B w) (CommutantAlgebra D g w) :=
  (g.val w).charpoly_monic.finite_adjoinRoot

private instance (g : D.H) (w : D.W) : TopologicalSpace (CommutantAlgebra D g w) :=
  moduleTopology (D.B w) (CommutantAlgebra D g w)

private instance (g : D.H) (w : D.W) : IsModuleTopology (D.B w) (CommutantAlgebra D g w) :=
  ⟨rfl⟩

private instance (g : D.H) (w : D.W) : IsTopologicalRing (CommutantAlgebra D g w) :=
  IsModuleTopology.isTopologicalRing (D.B w) (CommutantAlgebra D g w)

private theorem commutantAlgebra_isReduced {g : D.H} (hg : D.IsRegularSemisimple g) (w : D.W) :
    IsReduced (CommutantAlgebra D g w) := by
  let := (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).1
  exact Algebra.FormallyUnramified.isReduced_of_field (D.B w) _

private theorem unitCommutant_squareRootData {g : D.H} (hg : D.IsRegularSemisimple g) :
    let := D.unitCommutantCommGroup hg
    SquareRootData (D.unitCommutant g) := by
  classical
  let A := CommutantAlgebra D g
  let M (w : D.W) := Matrix (Fin n) (Fin n) (D.B w)
  let eval (w : D.W) : A w →ₐ[D.B w] M w := charpolyRootEvaluation (g.val w)
  have eval_inj (w : D.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).2.2.1
  have eval_range (w : D.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (g.val w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (g.val w) (hg w)).2.2.2 a
  let _ (w : D.W) : T2Space (A w) := (finiteAlgebraTopology (D.B w) (A w)).1
  have eval_emb (w : D.W) : IsClosedEmbedding (eval w) := by
    let : NontriviallyNormedField (D.B w) := LocalGalois.localNormedField (D.B w)
    let : CompleteSpace (D.B w) := LocalGalois.localNormedField_complete (D.B w)
    exact LinearMap.isClosedEmbedding_of_injective (f := (eval w).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (eval_inj w))
  let f (w : D.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let φ : (∀ w, (A w)ˣ) →* D.H := ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hφ (x : ∀ w, (A w)ˣ) : φ x ∈ D.unitCommutant g := by
    apply Subgroup.mem_centralizer_singleton_iff.mpr
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let fC := φ.codRestrict (D.unitCommutant g) hφ
  have hfC : IsEmbedding fC := IsEmbedding.subtypeVal.of_comp_iff.mp
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding.comp
      (IsEmbedding.piMap fun w => (eval_emb w).units_map.isEmbedding))
  have hsurj : Function.Surjective fC := by
    intro c
    have preimage (t : D.unitCommutant g) (w : D.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr
        (congrFun (D.mem_unitCommutant_iff.mp t.property).units_val.eq w)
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
  let eTop : (∀ w, (A w)ˣ) ≃ₜ* D.unitCommutant g :=
    { e with
      continuous_toFun := hfC.continuous
      continuous_invFun :=
        (e.toEquiv.toHomeomorphOfIsInducing hfC.isInducing).continuous_invFun }
  let := D.unitCommutantCommGroup hg
  apply squareRootData_of_equiv eTop.symm
  apply squareRootData_pi
  intro w
  let := commutantAlgebra_isReduced D hg w
  exact squareRootData_finiteAlgebra (D.B w) (A w)

private abbrev component (w : D.W) (y : D.H) :
    Matrix.GeneralLinearGroup (Fin n) (D.B w) :=
  ContinuousMulEquiv.piUnits y w

/-- Units with the characteristic polynomials of a regular semisimple unit that converge to
it are its conjugates by units converging to one. -/
theorem exists_tendsto_conjugator {Z : Type*} {l : Filter Z} {f : Z → D.H}
    {x : D.H} (hx : D.IsRegularSemisimple x) (hf : Tendsto f l (𝓝 x))
    (hchar : ∀ᶠ z in l, ∀ w, ((f z).val w).charpoly = (x.val w).charpoly) :
    ∃ a : Z → D.H, Tendsto a l (𝓝 1) ∧ ∀ᶠ z in l, a z * x * (a z)⁻¹ = f z := by
  classical
  have local_conjugator (w : D.W) :
      ∃ g : Z → Matrix.GeneralLinearGroup (Fin n) (D.B w), Tendsto g l (𝓝 1) ∧
        ∀ᶠ z in l, g z * D.component w x * (g z)⁻¹ = D.component w (f z) := by
    let M := Matrix (Fin n) (Fin n) (D.B w)
    let : IsModuleTopology (D.B w) M :=
      inferInstanceAs (IsModuleTopology (D.B w) (Fin n → Fin n → D.B w))
    obtain ⟨v, hv⟩ := regularCyclicBasis (D.B w) n (x.val w) (hx w)
    let C (y : D.H) := cyclicBasisMatrix (y.val w) v
    have hC : Continuous C := by
      have hcyc : Continuous (fun A : M => cyclicBasisMatrix A v) :=
        continuous_matrix fun i j => (continuous_apply i).comp
          ((continuous_id.pow (j : ℕ)).matrix_mulVec continuous_const)
      exact hcyc.comp ((continuous_apply w).comp Units.continuous_val)
    have hb : Tendsto (C ∘ f) l (𝓝 (hv.unit : M)) := by
      rw [hv.unit_spec]
      exact hC.continuousAt.tendsto.comp hf
    obtain ⟨b, hb, he⟩ := finiteAlgebra_exists_tendsto_unit (F := D.B w) hb
    refine ⟨fun z => b z * hv.unit⁻¹, ?_, ?_⟩
    · simpa only [mul_inv_cancel] using hb.mul (tendsto_const_nhds (x := hv.unit⁻¹))
    · filter_upwards [he, hchar] with z hz hcp
      change (b z : M) = C (f z) at hz
      have hu : IsUnit (C (f z)) := hz ▸ (b z).isUnit
      have hunit : hu.unit = b z := Units.ext (hu.unit_spec.trans hz.symm)
      have heq : D.component w (f z) * (b z * hv.unit⁻¹) =
          (b z * hv.unit⁻¹) * D.component w x := Units.ext (by
        have h := cyclicBasis_conjugator hu hv (hcp w)
        rw [hunit] at h
        exact h)
      rw [← heq, mul_assoc, mul_inv_cancel, mul_one]
  choose g ht he using local_conjugator
  let e : D.H ≃ₜ* (∀ w, Matrix.GeneralLinearGroup (Fin n) (D.B w)) :=
    ContinuousMulEquiv.piUnits
  refine ⟨fun z => e.symm (fun w => g w z), ?_, ?_⟩
  · have hh : Tendsto (fun z w => g w z) l (𝓝 1) := tendsto_pi_nhds.mpr ht
    have h := e.symm.continuous_toFun.continuousAt.tendsto.comp hh
    change Tendsto (fun z => e.symm (fun w => g w z)) l (𝓝 (e.symm 1)) at h
    rwa [map_one] at h
  · filter_upwards [Filter.eventually_all.mpr he] with z hz
    apply e.injective
    simp only [map_mul, map_inv, e.apply_symm_apply]
    exact funext hz

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

theorem continuous_adjointUnits : Continuous C.adjoint.units :=
  C.unitary.continuous_twist.inv

/-- The similitude equation of an element of the similitude group. -/
theorem matrixUnit_mul_adjointUnits (g : C.G) :
    C.matrixUnit g * C.adjoint.units (C.matrixUnit g) =
      AlgebraInvolution.scalarUnits (C.multiplier g) :=
  (C.adjoint.mem_similitudes_iff_units g.val).mp g.property

/-- The adjoint of a unit commuting with the matrix of a similitude commutes with it. -/
theorem adjoint_commute_matrixUnit (γ : C.G) {x : C.H} (hx : Commute x (C.matrixUnit γ)) :
    Commute (C.adjoint.units x) (C.matrixUnit γ) := by
  have h1 : Commute (C.adjoint.units (C.matrixUnit γ)) (C.adjoint.units x) := by
    have := congrArg C.adjoint.units hx.eq
    rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_mul] at this
    exact this
  have hιg : C.adjoint.units (C.matrixUnit γ) =
      (C.matrixUnit γ)⁻¹ * AlgebraInvolution.scalarUnits (C.multiplier γ) := by
    rw [eq_inv_mul_iff_mul_eq]
    exact C.matrixUnit_mul_adjointUnits γ
  rw [hιg] at h1
  have h2 : Commute (C.adjoint.units x) (AlgebraInvolution.scalarUnits (C.multiplier γ)) :=
    (AlgebraInvolution.scalarUnits_commute _ _).symm
  have h3 := h1.symm.mul_right h2.inv_right
  rw [mul_inv_cancel_right] at h3
  exact Commute.inv_right_iff.mp h3

/-- The adjoint as a continuous automorphism of the commutative centralizer of a regular
similitude. -/
def commutantAdjoint {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    MulAut (C.unitary.unitCommutant (C.matrixUnit γ)) where
  toFun x := ⟨C.adjoint.units x.val, C.unitary.mem_unitCommutant_iff.mpr
    (C.adjoint_commute_matrixUnit γ (C.unitary.mem_unitCommutant_iff.mp x.property))⟩
  invFun x := ⟨C.adjoint.units x.val, C.unitary.mem_unitCommutant_iff.mpr
    (C.adjoint_commute_matrixUnit γ (C.unitary.mem_unitCommutant_iff.mp x.property))⟩
  left_inv x := Subtype.ext (AlgebraInvolution.units_units _ _)
  right_inv x := Subtype.ext (AlgebraInvolution.units_units _ _)
  map_mul' x y := Subtype.ext (by
    change C.adjoint.units (x.val * y.val) = C.adjoint.units x.val * C.adjoint.units y.val
    rw [AlgebraInvolution.units_mul]
    exact Units.ext (C.unitary.commute_of_commute_regular hγ
      (C.adjoint_commute_matrixUnit γ
        (C.unitary.mem_unitCommutant_iff.mp y.property)).units_val
      (C.adjoint_commute_matrixUnit γ
        (C.unitary.mem_unitCommutant_iff.mp x.property)).units_val).eq)

theorem continuous_commutantAdjoint {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    Continuous (C.commutantAdjoint hγ) :=
  (C.continuous_adjointUnits.comp continuous_subtype_val).subtype_mk _

/-- The fibre of elements with a fixed multiplier and fixed characteristic polynomials. -/
def classFibre (x : C.G) : Set C.G :=
  {y | C.multiplier y = C.multiplier x ∧
    ∀ w, ((C.matrixUnit y).val w).charpoly = ((C.matrixUnit x).val w).charpoly}

theorem isClosed_classFibre [T2Space S] (x : C.G) : IsClosed (C.classFibre x) := by
  let f (y : C.G) (w : C.unitary.W) :=
    charpolyCoeffs n (ContinuousMulEquiv.piUnits (C.matrixUnit y) w)
  have hf : Continuous f := continuous_pi fun w =>
    (continuous_charpolyCoeffs n).comp ((continuous_apply w).comp
      (ContinuousMulEquiv.piUnits.continuous_toFun.comp C.continuous_matrixUnit))
  have hm : Continuous C.multiplier := continuous_snd.comp continuous_subtype_val
  have hchar : {y : C.G | ∀ w, ((C.matrixUnit y).val w).charpoly =
      ((C.matrixUnit x).val w).charpoly} = f ⁻¹' {f x} := by
    ext y
    change (∀ w, ((C.matrixUnit y).val w).charpoly = ((C.matrixUnit x).val w).charpoly) ↔
      f y = f x
    exact ⟨fun h => funext fun w => funext fun i => congrArg (fun p => p.coeff i.val) (h w),
      fun h w => charpoly_eq_of_coeff_eq _ _ (congrFun (congrFun h w))⟩
  have hset : C.classFibre x = {y | C.multiplier y = C.multiplier x} ∩
      {y : C.G | ∀ w, ((C.matrixUnit y).val w).charpoly =
        ((C.matrixUnit x).val w).charpoly} := rfl
  rw [hset, hchar]
  exact (isClosed_eq hm continuous_const).inter (isClosed_singleton.preimage hf)

/-- In a group, if `X B = ν` and `(a X a⁻¹) (A⁻¹ B A) = ν` for a central `ν`, then `A a`
commutes with `X`. -/
private theorem commute_of_conj_similitude {G : Type*} [Group G] {a X B A ν : G}
    (hν : ∀ t, Commute ν t) (hX : X * B = ν) (hZ : a * X * a⁻¹ * (A⁻¹ * (B * A)) = ν) :
    Commute (A * a) X := by
  have hB : B = X⁻¹ * ν := by rw [← hX]; group
  subst hB
  have hνA : ν * A = A * ν := (hν A).eq
  have h1 : a * X * a⁻¹ * A⁻¹ * X⁻¹ * A = 1 := by
    have : a * X * a⁻¹ * (A⁻¹ * (X⁻¹ * ν * A)) = (a * X * a⁻¹ * A⁻¹ * X⁻¹ * A) * ν := by
      calc a * X * a⁻¹ * (A⁻¹ * (X⁻¹ * ν * A))
          = a * X * a⁻¹ * A⁻¹ * X⁻¹ * (ν * A) := by group
        _ = a * X * a⁻¹ * A⁻¹ * X⁻¹ * (A * ν) := by rw [hνA]
        _ = _ := by group
    rw [this] at hZ
    exact mul_right_cancel (hZ.trans (one_mul ν).symm)
  have : A * a * X = A * (a * X * a⁻¹ * A⁻¹ * X⁻¹ * A) * A⁻¹ * (X * (A * a)) := by group
  change A * a * X = X * (A * a)
  rw [this, h1]
  group

/-- The self-adjoint unit `a* a` of a linear conjugator between two similitudes with the same
multiplier commutes with the conjugated matrix. -/
theorem frameGram_commute {y z : C.G} (hm : C.multiplier z = C.multiplier y) {a : C.H}
    (ha : a * C.matrixUnit y * a⁻¹ = C.matrixUnit z) :
    Commute (C.adjoint.units a * a) (C.matrixUnit y) := by
  have hZ := C.matrixUnit_mul_adjointUnits z
  rw [hm, ← ha, AlgebraInvolution.units_mul, AlgebraInvolution.units_mul,
    AlgebraInvolution.units_inv] at hZ
  exact commute_of_conj_similitude (fun t => AlgebraInvolution.scalarUnits_commute _ t)
    (C.matrixUnit_mul_adjointUnits y) hZ

private theorem charpoly_conj (a y : C.H) (w : C.unitary.W) :
    ((a * y * a⁻¹).val w).charpoly = (y.val w).charpoly := by
  change ((ContinuousMulEquiv.piUnits a w * ContinuousMulEquiv.piUnits y w *
      (ContinuousMulEquiv.piUnits a w)⁻¹).val).charpoly =
    (ContinuousMulEquiv.piUnits y w).val.charpoly
  simp only [Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Elements of the fibre of a regular semisimple similitude near it are its conjugates. -/
theorem eventually_conj_of_mem_classFibre {y : C.G} (hy : C.IsRegularSemisimple y) :
    ∀ᶠ z in 𝓝[C.classFibre y] y, ∃ k : C.G, k * y * k⁻¹ = z := by
  classical
  let l := 𝓝[C.classFibre y] y
  have hf : Tendsto C.matrixUnit l (𝓝 (C.matrixUnit y)) :=
    C.continuous_matrixUnit.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hchar : ∀ᶠ z in l, ∀ w, ((C.matrixUnit z).val w).charpoly =
      ((C.matrixUnit y).val w).charpoly :=
    eventually_nhdsWithin_of_forall fun z hz => hz.2
  have hmul : ∀ᶠ z in l, C.multiplier z = C.multiplier y :=
    eventually_nhdsWithin_of_forall fun z hz => hz.1
  obtain ⟨a, ha, he⟩ := C.unitary.exists_tendsto_conjugator hy hf hchar
  let Z := C.unitary.unitCommutant (C.matrixUnit y)
  let := C.unitary.unitCommutantCommGroup hy
  let p (z : C.G) : Z :=
    if h : a z * C.matrixUnit y * (a z)⁻¹ = C.matrixUnit z ∧ C.multiplier z = C.multiplier y
    then ⟨C.adjoint.units (a z) * a z,
      C.unitary.mem_unitCommutant_iff.mpr (C.frameGram_commute h.2 h.1)⟩
    else 1
  have hp : Tendsto p l (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    have hq : Tendsto (fun z => C.adjoint.units (a z) * a z) l (𝓝 1) := by
      have h := (C.continuous_adjointUnits.continuousAt.tendsto.comp ha).mul ha
      rw [AlgebraInvolution.units_one, one_mul] at h
      exact h
    refine hq.congr' ?_
    filter_upwards [he, hmul] with z hz hm
    change C.adjoint.units (a z) * a z = (p z).val
    dsimp only [p]
    rw [dite_eq_left ⟨hz, hm⟩]
  have hsq := hp.eventually (eventually_exists_fixed_sq (C.commutantAdjoint hy)
    (C.continuous_commutantAdjoint hy) (C.unitary.unitCommutant_squareRootData hy)
    Filter.univ_mem)
  filter_upwards [he, hmul, hsq] with z hz hm hs
  have hpz : (p z).val = C.adjoint.units (a z) * a z := by
    dsimp only [p]
    rw [dite_eq_left ⟨hz, hm⟩]
  have hfix : C.commutantAdjoint hy (p z) = p z := by
    apply Subtype.ext
    change C.adjoint.units (p z).val = (p z).val
    rw [hpz, AlgebraInvolution.units_mul, AlgebraInvolution.units_units]
  obtain ⟨s, -, hsfix, hs2⟩ := hs hfix
  let v : C.H := s.val
  have hv : C.adjoint.units v = v := congrArg Subtype.val hsfix
  have hv2 : v * v = C.adjoint.units (a z) * a z := by
    rw [← hpz, ← hs2, pow_two]
    rfl
  have hvc : Commute v (C.matrixUnit y) := C.unitary.mem_unitCommutant_iff.mp s.property
  let k : C.H := a z * v⁻¹
  have hk : k * C.adjoint.units k = AlgebraInvolution.scalarUnits (1 : Sˣ) := by
    rw [map_one]
    change a z * v⁻¹ * C.adjoint.units (a z * v⁻¹) = 1
    rw [AlgebraInvolution.units_mul, AlgebraInvolution.units_inv, hv]
    calc a z * v⁻¹ * (v⁻¹ * C.adjoint.units (a z))
        = a z * (v * v)⁻¹ * C.adjoint.units (a z) := by group
      _ = 1 := by rw [hv2]; group
  let kG : C.G := ⟨(k, 1), (C.adjoint.mem_similitudes_iff_units _).mpr hk⟩
  refine ⟨kG, C.matrixUnit_injective ?_⟩
  rw [map_mul, map_mul, map_inv]
  change a z * v⁻¹ * C.matrixUnit y * (a z * v⁻¹)⁻¹ = C.matrixUnit z
  rw [← hz]
  calc a z * v⁻¹ * C.matrixUnit y * (a z * v⁻¹)⁻¹
      = a z * (v⁻¹ * C.matrixUnit y * v) * (a z)⁻¹ := by group
    _ = a z * C.matrixUnit y * (a z)⁻¹ := by
      have hv1 : v⁻¹ * C.matrixUnit y * v = C.matrixUnit y := by
        rw [mul_assoc, ← hvc.eq, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hv1]

/-- The conjugacy class of a regular semisimple similitude is closed. -/
theorem isClosed_conjugacyClass {γ : C.G} (hγ : C.IsRegularSemisimple γ) :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl C.G) γ) := by
  have hsub : TwistedOrbit (ContinuousMulEquiv.refl C.G) γ ⊆ C.classFibre γ := by
    rintro _ ⟨x, rfl⟩
    refine ⟨?_, fun w => ?_⟩
    · change C.multiplier (x⁻¹ * γ * x) = C.multiplier γ
      rw [map_mul, map_mul, map_inv, mul_comm (C.multiplier x)⁻¹, mul_assoc, inv_mul_cancel,
        mul_one]
    · change ((C.matrixUnit (x⁻¹ * γ * x⁻¹⁻¹)).val w).charpoly = _
      rw [map_mul, map_mul, map_inv, map_inv]
      exact C.charpoly_conj _ _ w
  rw [← closure_subset_iff_isClosed]
  intro z hz
  have hzF : z ∈ C.classFibre γ := (C.isClosed_classFibre γ).closure_subset_iff.mpr hsub hz
  have hzreg : C.IsRegularSemisimple z := fun w => (hzF.2 w) ▸ hγ w
  have hfib : C.classFibre z = C.classFibre γ := by
    ext y
    exact ⟨fun h => ⟨h.1.trans hzF.1, fun w => (h.2 w).trans (hzF.2 w)⟩,
      fun h => ⟨h.1.trans hzF.1.symm, fun w => (h.2 w).trans (hzF.2 w).symm⟩⟩
  have hev := C.eventually_conj_of_mem_classFibre hzreg
  rw [hfib] at hev
  obtain ⟨W, hW, hWsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨y, hyW, x, rfl⟩ := mem_closure_iff_nhds.mp hz W hW
  obtain ⟨k, hk⟩ := hWsub ⟨hyW, hsub ⟨x, rfl⟩⟩
  refine ⟨x * k, ?_⟩
  change (x * k)⁻¹ * γ * (x * k) = z
  have hk' : z = k⁻¹ * (x⁻¹ * γ * x) * k := by
    rw [← show k * z * k⁻¹ = x⁻¹ * γ * x from hk]
    group
  rw [hk']
  group

/-- Orbital functions of continuous compactly supported functions at regular semisimple
similitudes are integrable for every quotient measure that is finite on compact sets. -/
theorem integrable_orbitFunction [SigmaCompactSpace C.G] {γ : C.G}
    (hγ : C.IsRegularSemisimple γ)
    [mq : MeasurableSpace
      (Langlands.Induction.LeftQuotient (twistedCentralizer (MonoidHom.id C.G) γ))]
    [bq : BorelSpace
      (Langlands.Induction.LeftQuotient (twistedCentralizer (MonoidHom.id C.G) γ))]
    (ν : Measure (Langlands.Induction.LeftQuotient (twistedCentralizer (MonoidHom.id C.G) γ)))
    [hν : IsFiniteMeasureOnCompacts ν] (φ : C.G → ℂ) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Integrable (twistedOrbitFunction (MonoidHom.id C.G) γ φ) ν :=
  @twistedOrbitFunction_integrable_of_isClosed _ _ _ (ContinuousMulEquiv.refl C.G) γ _ _ _ _
    (C.isClosed_conjugacyClass hγ) mq bq ν hν φ hφ hc

end SimilitudeModel

end Langlands.BaseChange.Unitary
