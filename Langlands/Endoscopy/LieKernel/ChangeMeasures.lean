import Langlands.Endoscopy.LieKernel.ChangeCartan
import Langlands.Endoscopy.LieKernel.Fourier

/-! # Self-dual Cartan measures under a change of Fourier pairing -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory HarmonicAnalysis
open HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u v

namespace ChangeMeasures

section Abstract

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type v} [AddCommGroup V] [Module F V]
  [FiniteDimensional F V] [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F V] [TopologicalSpace V]
  [IsModuleTopology F V] in
/-- A bicharacter that is invariant under translation by `r` in the first slot gives a
Fourier transform invariant under translation by `r`. -/
theorem bicharacterFourier_add (m : Measure V) (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F V) {r : V} (hr : ∀ w, B r w = 0) (φ : V → ℂ) (v : V) :
    bicharacterFourier m (fun v w => ψ.complex (B v w)) φ (v + r) =
      bicharacterFourier m (fun v w => ψ.complex (B v w)) φ v := by
  simp only [bicharacterFourier_apply, map_add, LinearMap.add_apply, hr, add_zero]

/-- A symmetric form whose character pairing has a nonzero self-dual measure is
nondegenerate. -/
theorem nondegenerate_of_selfDualMeasure_ne_zero (ψ : UnitaryAdditiveCharacter F)
    (B : LinearMap.BilinForm F V) (hs : B.IsSymm)
    (h : selfDualMeasure (fun v w => ψ.complex (B v w)) ≠ 0) : B.Nondegenerate := by
  classical
  have hex : ∃ m : Measure V, m.IsAddHaarMeasure ∧ ∀ φ ∈ schwartzBruhatSubmodule V, ∀ x,
      bicharacterFourier m (fun v w => ψ.complex (B v w))
        (bicharacterFourier m (fun v w => ψ.complex (B v w)) φ) x = φ (-x) := by
    by_contra hne
    refine h ?_
    rw [selfDualMeasure]
    split_ifs
    rfl
  obtain ⟨m, -, hm⟩ := hex
  have hL : B.SeparatingLeft := by
    intro r hr
    by_contra hr0
    have := IsModuleTopology.isTopologicalAddGroup F V
    have : T2Space V := t2Space_of_finiteDimensional F V
    have : CompactOpenExhaustion V := compactOpenExhaustion_of_finiteDimensional F V
    obtain ⟨L, hLc, hLo, hLU⟩ := CompactOpenExhaustion.exists_subset ({-r}ᶜ : Set V)
      (isOpen_compl_singleton.mem_nhds (by simpa [eq_comm, neg_eq_zero] using hr0))
    have hφ := indicator_one_mem_schwartzBruhatSubmodule L hLc hLo
    have h1 := hm _ hφ (0 + r)
    rw [bicharacterFourier_add m ψ B hr, hm _ hφ 0, zero_add, neg_zero] at h1
    have hr' : -r ∉ (L : Set V) := fun hm => hLU hm rfl
    rw [Set.indicator_of_mem L.zero_mem, Set.indicator_of_notMem hr'] at h1
    simp at h1
  exact ⟨hL, fun y hy => hL y fun x => (hs.eq y x).trans (hy x)⟩

end Abstract

section Group

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- The Cartan subspace carries its module topology. -/
theorem isModuleTopology_cartan (x : Space G) : IsModuleTopology F (Cartan G x) :=
  isModuleTopology_submodule _

/-- The form of a pairing restricted to the Cartan subspace of `x`. -/
abbrev cartanForm {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (x : Space G) :
    LinearMap.BilinForm F (Cartan G x) :=
  P.pairing.form.restrict (Cartan G x)

theorem cartanForm_isSymm {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (x : Space G) :
    (cartanForm P x).IsSymm :=
  ⟨fun v w => P.pairing.symmetric.eq v.val w.val⟩

/-- The self-dual Cartan measure is the self-dual measure of the restricted form. -/
theorem dZ_eq {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (x : Space G) :
    P.dZ x = selfDualMeasure (pairingCharacter ψ (cartanForm P x)) := rfl

/-- When the self-dual Cartan measure is a Haar measure, the restricted form is
nondegenerate. -/
theorem cartanForm_nondegenerate {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)
    {x : Space G} (h : (P.dZ x).IsAddHaarMeasure) : (cartanForm P x).Nondegenerate := by
  have := isModuleTopology_cartan (G := G) x
  refine nondegenerate_of_selfDualMeasure_ne_zero ψ _ (cartanForm_isSymm P x) fun h0 => ?_
  have : (P.dZ x).IsOpenPosMeasure := h.toIsOpenPosMeasure
  have hpos := isOpen_univ.measure_pos (P.dZ x) Set.univ_nonempty
  have h0' : P.dZ x = 0 := h0
  rw [h0', Measure.coe_zero, Pi.zero_apply] at hpos
  exact lt_irrefl _ hpos

/-- The self-dual Cartan measures of the two kernels differ by the square root of the
absolute determinant of `τ` on the Cartan subspace. -/
theorem dZ_change (hSD : SelfDualChangeStatement.{u}) [CharZero F] (hG : IsConnectedReductive G)
    {ψ ψ' : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel G ψ')
    (τ : Space G ≃ₗ[F] Space G)
    (hrel : ∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w)))
    (hτ : ∀ (g : rationalPoints G) x, τ (g • x) = g • τ x) {x : Space G}
    (hP : (P.dZ x).IsAddHaarMeasure) (hQ : (Q.dZ x).IsAddHaarMeasure) :
    Q.dZ x = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (LinearEquiv.det (ChangeCartan.restrictEquiv τ (ChangeCartan.map_lie hG τ hτ) x) : F))) •
        P.dZ x := by
  have := isModuleTopology_cartan (G := G) x
  rw [dZ_eq, dZ_eq]
  exact hSD ψ ψ' (cartanForm P x) (cartanForm Q x) (cartanForm_isSymm P x)
    (cartanForm_nondegenerate P hP) (cartanForm_isSymm Q x) (cartanForm_nondegenerate Q hQ)
    (ChangeCartan.restrictEquiv τ (ChangeCartan.map_lie hG τ hτ) x)
    (fun v w => hrel v.val w.val)

end Group

end ChangeMeasures

end Langlands.Endoscopy.LieKernel
