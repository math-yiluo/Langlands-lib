import Langlands.BaseChange.Unitary.RegularUnitClasses
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.LocalField.FiniteExtension
import Mathlib.RingTheory.Etale.Field
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! Square classes and small square roots in a regular unitary centralizer. -/

noncomputable section

set_option autoImplicit false

open Topology Polynomial
open Langlands.GaloisCohomology.Local

namespace Langlands.BaseChange.Unitary

/-- Data about squaring used in the regular centralizer argument. -/
private def SquareMapProperties (A : Type*) [CommGroup A] [TopologicalSpace A] : Prop :=
  Finite (A ⧸ squareSubgroup A) ∧ Finite {a : A // a ^ 2 = 1} ∧
    IsOpenMap (fun a : A => a ^ 2)

private theorem squareMapProperties_of_equiv
    {A B : Type*} [CommGroup A] [CommGroup B] [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ* B) (hB : SquareMapProperties B) : SquareMapProperties A := by
  let := hB.1
  let := hB.2.1
  refine ⟨?_, ?_, ?_⟩
  · refine Finite.of_injective
      (fun q : A ⧸ squareSubgroup A => (e q.out : B ⧸ squareSubgroup B)) ?_
    intro a b hab
    obtain ⟨s, hs⟩ := QuotientGroup.eq.mp hab
    change s ^ 2 = (e a.out)⁻¹ * e b.out at hs
    have hs' : (e.symm s) ^ 2 = a.out⁻¹ * b.out := by
      apply e.injective
      simpa only [map_pow, map_mul, map_inv, e.apply_symm_apply] using hs
    have heq : (a.out : A ⧸ squareSubgroup A) = b.out :=
      QuotientGroup.eq.mpr ⟨e.symm s, hs'⟩
    simpa only [Quotient.out_eq] using heq
  · refine Finite.of_injective (fun a : {a : A // a ^ 2 = 1} =>
      (⟨e a.val, by rw [← map_pow, a.property, map_one]⟩ : {b : B // b ^ 2 = 1})) ?_
    exact fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))
  · have heq : (fun a : A => a ^ 2) = e.symm ∘ (fun b : B => b ^ 2) ∘ e := by
      funext a
      simp
    rw [heq]
    exact e.symm.toHomeomorph.isOpenMap.comp (hB.2.2.comp e.toHomeomorph.isOpenMap)

private theorem squareMapProperties_pi {ι : Type*} [Finite ι] {A : ι → Type*}
    [∀ i, CommGroup (A i)] [∀ i, TopologicalSpace (A i)]
    (h : ∀ i, SquareMapProperties (A i)) : SquareMapProperties (∀ i, A i) := by
  classical
  let _ (i : ι) := (h i).1
  let _ (i : ι) := (h i).2.1
  refine ⟨?_, ?_, ?_⟩
  · let code (q : (∀ i, A i) ⧸ squareSubgroup (∀ i, A i)) :
        ∀ i, A i ⧸ squareSubgroup (A i) := fun i => q.out i
    refine Finite.of_injective code ?_
    intro a b hab
    have hs (i : ι) : ∃ s : A i, s ^ 2 = (a.out i)⁻¹ * b.out i :=
      QuotientGroup.eq.mp (congrFun hab i)
    choose s hs using hs
    have heq : (a.out : (∀ i, A i) ⧸ squareSubgroup (∀ i, A i)) = b.out :=
      QuotientGroup.eq.mpr ⟨s, funext hs⟩
    simpa only [Quotient.out_eq] using heq
  · let code (a : {a : (∀ i, A i) // a ^ 2 = 1}) : ∀ i, {x : A i // x ^ 2 = 1} :=
      fun i => ⟨a.val i, congrFun a.property i⟩
    refine Finite.of_injective code fun a b hab => Subtype.ext (funext fun i => ?_)
    exact congrArg Subtype.val (congrFun hab i)
  · exact IsOpenMap.piMap (f := fun i (a : A i) => a ^ 2) (fun i => (h i).2.2)
      (by simp [Filter.cofinite_eq_bot])

private theorem squareMapProperties_field (K : Type*) [Field K] [CharZero K]
    [TopologicalSpace K] [ValuativeRel K] [IsNonarchimedeanLocalField K] :
    SquareMapProperties Kˣ := by
  let : NontriviallyNormedField K := LocalGalois.localNormedField K
  have h2 : (2 : K) ≠ 0 := by norm_num
  refine ⟨finite_quotient_range_powMonoidHom h2, ?_, ?_⟩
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

private theorem squareMapProperties_finiteAlgebra
    (F A : Type*) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    [CommRing A] [Algebra F A] [Module.Finite F A] [IsReduced A]
    [TopologicalSpace A] [IsModuleTopology F A] : SquareMapProperties Aˣ := by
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
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearEquiv.toLinearMap }
  apply squareMapProperties_of_equiv
    ((Units.mapContinuousMulEquiv eTop).trans ContinuousMulEquiv.piUnits)
  apply squareMapProperties_pi
  intro I
  let : ValuativeRel (K I) := LocalField.FiniteExtension.valuativeRel F (K I)
  let : IsNonarchimedeanLocalField (K I) := LocalField.FiniteExtension.isLocalField F (K I)
  exact squareMapProperties_field (K I)

private theorem finite_fixedSubgroup_sqClasses {A : Type*} [CommGroup A]
    [Finite (A ⧸ squareSubgroup A)] [Finite {a : A // a ^ 2 = 1}] (σ : MulAut A) :
    Finite (fixedSubgroup σ ⧸ squareSubgroup (fixedSubgroup σ)) := by
  classical
  let B := fixedSubgroup σ
  let f (a : B) : A ⧸ squareSubgroup A := a.val
  let i (a : B) : Set.range f := ⟨f a, a, rfl⟩
  let r (j : Set.range f) : B := j.property.choose
  have root_exists (a : B) : ∃ s : A, s ^ 2 = (r (i a)).val⁻¹ * a.val :=
    QuotientGroup.eq.mp (show f (r (i a)) = f a from (i a).property.choose_spec)
  let root (a : B) := (root_exists a).choose
  have root_sq (a : B) : root a ^ 2 = (r (i a)).val⁻¹ * a.val :=
    (root_exists a).choose_spec
  let obstruction (a : B) : {t : A // t ^ 2 = 1} := ⟨σ (root a) * (root a)⁻¹, by
    have ha : σ a.val = a.val := a.property
    have hr : σ (r (i a)).val = (r (i a)).val := (r (i a)).property
    rw [mul_pow, inv_pow, ← map_pow, root_sq, map_mul, map_inv, hr, ha, mul_inv_cancel]⟩
  let code (q : B ⧸ squareSubgroup B) := (i q.out, obstruction q.out)
  refine Finite.of_injective code ?_
  intro a b hab
  let s := root a.out
  let t := root b.out
  have hrep : r (i a.out) = r (i b.out) := congrArg r (congrArg Prod.fst hab)
  have he : σ s * s⁻¹ = σ t * t⁻¹ := congrArg Subtype.val (congrArg Prod.snd hab)
  have ht : σ t = σ s * s⁻¹ * t := by rw [he]; group
  have hfixed : σ (s⁻¹ * t) = s⁻¹ * t := by rw [map_mul, map_inv, ht]; group
  let u : B := ⟨s⁻¹ * t, hfixed⟩
  have hu : u ^ 2 = a.out⁻¹ * b.out := by
    apply Subtype.ext
    change (s⁻¹ * t) ^ 2 = a.out.val⁻¹ * b.out.val
    rw [mul_pow, inv_pow, root_sq a.out, root_sq b.out, hrep]
    group
  have hq : (a.out : B ⧸ squareSubgroup B) = b.out := QuotientGroup.eq.mpr ⟨u, hu⟩
  simpa only [Quotient.out_eq] using hq

private theorem eventually_exists_fixed_sq {A : Type*} [CommGroup A]
    [TopologicalSpace A] [T1Space A] [IsTopologicalGroup A] (σ : MulAut A)
    (hσ : Continuous σ) (h : SquareMapProperties A)
    {U : Set A} (hU : U ∈ 𝓝 (1 : A)) :
    ∀ᶠ a : fixedSubgroup σ in 𝓝 1,
      ∃ s : fixedSubgroup σ, s.val ∈ U ∧ s ^ 2 = a := by
  let E : Set A := {a | a ^ 2 = 1}
  let : Finite E := h.2.1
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
    have hh := h.2.2.nhds_le (1 : A) (Filter.image_mem_map hV)
    simpa only [one_pow] using hh
  have hnear : ∀ᶠ a : fixedSubgroup σ in 𝓝 1, a.val ∈ (fun a : A => a ^ 2) '' V :=
    continuous_subtype_val.continuousAt.tendsto hsq
  filter_upwards [hnear] with a ha
  obtain ⟨s, hs, hsa⟩ := ha
  change s ^ 2 = a.val at hsa
  have ha : σ a.val = a.val := a.property
  have he : s⁻¹ * σ s ∈ E := by
    change (s⁻¹ * σ s) ^ 2 = 1
    rw [mul_pow, inv_pow, ← map_pow, hsa, ha, inv_mul_cancel]
  have hnot : s⁻¹ * σ s ∉ E \ {1} := hST (show (s, σ s) ∈ S ×ˢ T from ⟨hs.1.2, hs.2⟩)
  have heq : s⁻¹ * σ s = 1 := Set.mem_singleton_iff.mp (by
    by_contra hn
    exact hnot ⟨he, hn⟩)
  have hfixed : σ s = s := by
    calc
      σ s = s * (s⁻¹ * σ s) := by group
      _ = s := by rw [heq, mul_one]
  exact ⟨⟨s, hfixed⟩, hs.1.1, Subtype.ext hsa⟩

namespace UnramifiedUnitaryDatum

universe u v

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u,v} n)
    (γ : D.G) (hγ : D.IsRegularSemisimple γ.val)

private abbrev ComponentAlgebra (w : D.W) := AdjoinRoot (γ.val.val w).charpoly

private instance (w : D.W) : Module.Finite (D.B w) (ComponentAlgebra D γ w) :=
  (γ.val.val w).charpoly_monic.finite_adjoinRoot

private instance (w : D.W) : TopologicalSpace (ComponentAlgebra D γ w) :=
  moduleTopology (D.B w) (ComponentAlgebra D γ w)

private instance (w : D.W) : IsModuleTopology (D.B w) (ComponentAlgebra D γ w) :=
  ⟨rfl⟩

private instance (w : D.W) : IsTopologicalRing (ComponentAlgebra D γ w) :=
  IsModuleTopology.isTopologicalRing (D.B w) (ComponentAlgebra D γ w)

include hγ in
private theorem componentAlgebra_isReduced (w : D.W) : IsReduced (ComponentAlgebra D γ w) := by
  let := (regularMatrixCentralizerAlgebra (D.B w) n (γ.val.val w) (hγ w)).1
  exact Algebra.FormallyUnramified.isReduced_of_field (D.B w) _

private theorem linearCentralizer_squareMapProperties :
    let := D.linearCentralizerCommGroup hγ
    SquareMapProperties (D.linearCentralizer γ) := by
  classical
  let A := ComponentAlgebra D γ
  let M (w : D.W) := Matrix (Fin n) (Fin n) (D.B w)
  let eval (w : D.W) : A w →ₐ[D.B w] M w := charpolyRootEvaluation (γ.val.val w)
  have eval_inj (w : D.W) : Function.Injective (eval w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (γ.val.val w) (hγ w)).2.2.1
  have eval_range (w : D.W) (a : M w) : a ∈ Set.range (eval w) ↔ Commute a (γ.val.val w) :=
    (regularMatrixCentralizerAlgebra (D.B w) n (γ.val.val w) (hγ w)).2.2.2 a
  let _ (w : D.W) : T2Space (A w) := (finiteAlgebraTopology (D.B w) (A w)).1
  have eval_emb (w : D.W) : IsClosedEmbedding (eval w) := by
    let : NontriviallyNormedField (D.B w) := LocalGalois.localNormedField (D.B w)
    let : CompleteSpace (D.B w) := LocalGalois.localNormedField_complete (D.B w)
    exact LinearMap.isClosedEmbedding_of_injective (f := (eval w).toLinearMap)
      (LinearMap.ker_eq_bot.mpr (eval_inj w))
  let f (w : D.W) : (A w)ˣ →* (M w)ˣ := Units.map (eval w).toMonoidHom
  let g : (∀ w, (A w)ˣ) →* D.H := ContinuousMulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun w => (f w).comp (Pi.evalMonoidHom (fun w => (A w)ˣ) w))
  have hg (x : ∀ w, (A w)ˣ) : g x ∈ D.linearCentralizer γ := by
    apply (D.mem_linearCentralizer_iff).mpr
    apply Commute.units_of_val
    funext w
    exact ((eval_range w _).mp ⟨(x w).val, rfl⟩).eq
  let fC := g.codRestrict (D.linearCentralizer γ) hg
  have hfC : IsEmbedding fC := IsEmbedding.subtypeVal.of_comp_iff.mp
    (ContinuousMulEquiv.piUnits.symm.toHomeomorph.isEmbedding.comp
      (IsEmbedding.piMap fun w => (eval_emb w).units_map.isEmbedding))
  have hsurj : Function.Surjective fC := by
    intro c
    have preimage (t : D.linearCentralizer γ) (w : D.W) :
        ∃ a : A w, eval w a = t.val.val w :=
      (eval_range w _).mpr (congrFun ((D.mem_linearCentralizer_iff).mp t.property).units_val.eq w)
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
  let eTop : (∀ w, (A w)ˣ) ≃ₜ* D.linearCentralizer γ :=
    { e with
      continuous_toFun := hfC.continuous
      continuous_invFun := (e.toEquiv.toHomeomorphOfIsInducing hfC.isInducing).continuous_invFun }
  let := D.linearCentralizerCommGroup hγ
  apply squareMapProperties_of_equiv eTop.symm
  apply squareMapProperties_pi
  intro w
  let := componentAlgebra_isReduced D γ hγ w
  exact squareMapProperties_finiteAlgebra (D.B w) (A w)

/-- The square classes of self-adjoint units in a regular centralizer are finite. -/
theorem finite_selfAdjointSquareClasses :
    Finite (selfAdjointCentralizer γ hγ ⧸ squareSubgroup (selfAdjointCentralizer γ hγ)) := by
  let := D.linearCentralizerCommGroup hγ
  let := (linearCentralizer_squareMapProperties D γ hγ).1
  let := (linearCentralizer_squareMapProperties D γ hγ).2.1
  exact finite_fixedSubgroup_sqClasses (centralizerAdjoint γ hγ)

/-- Every sufficiently small self-adjoint unit has a self-adjoint square root
in any prescribed neighborhood of the identity in the linear centralizer. -/
theorem eventually_exists_selfAdjoint_sq {U : Set (D.linearCentralizer γ)}
    (hU : U ∈ 𝓝 1) :
    ∀ᶠ a : selfAdjointCentralizer γ hγ in 𝓝 1,
      ∃ s : selfAdjointCentralizer γ hγ, s.val ∈ U ∧ s ^ 2 = a := by
  let := D.linearCentralizerCommGroup hγ
  refine eventually_exists_fixed_sq (centralizerAdjoint γ hγ) ?_
    (linearCentralizer_squareMapProperties D γ hγ) hU
  exact ((D.continuous_twist.comp continuous_subtype_val).inv).subtype_mk _

end UnramifiedUnitaryDatum
end Langlands.BaseChange.Unitary
