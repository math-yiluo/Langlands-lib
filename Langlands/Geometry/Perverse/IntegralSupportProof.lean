import Langlands.Geometry.Perverse.IntegralSupport
import Langlands.Geometry.Perverse.ImmersionSupportProof
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! # Dimensions of point closures and geometric stalks along integral maps -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {X Y : Scheme.{u}}

private lemma t1_of_integral_over_field {k : Type u} [Field k]
    (a : X ⟶ Spec (.of k)) [IsIntegralHom a] : T1Space X := by
  have : IsAffine X := isAffine_of_isAffineHom a
  let g := X.isoSpec.inv ≫ a
  have hg : IsIntegralHom g := by unfold g; infer_instance
  obtain ⟨φ, hφ⟩ := Spec.map_surjective g
  rw [← hφ, IsIntegralHom.SpecMap_iff] at hg
  have : T1Space (Spec Γ(X, ⊤)) := by
    change T1Space (PrimeSpectrum Γ(X, ⊤))
    constructor
    intro x
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).mpr
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap φ.hom hg
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal (PrimeSpectrum.comap φ.hom x)).mp
      isClosed_singleton
  exact X.isoSpec.hom.isOpenEmbedding.isEmbedding.t1Space

private lemma eq_of_integral_specializes (p : Y ⟶ X) [IsIntegralHom p] {y y' : Y}
    (h : y ⤳ y') (he : p y = p y') : y = y' := by
  have ha : IsIntegralHom (p.fiberToSpecResidueField (p y')) :=
    inferInstanceAs (IsIntegralHom (pullback.snd p (X.fromSpecResidueField (p y'))))
  have : T1Space (p.fiber (p y')) := @t1_of_integral_over_field _ (X.residueField (p y')) _
    (p.fiberToSpecResidueField (p y')) ha
  have : T1Space (p ⁻¹' {p y'}) := (p.fiberHomeo (p y')).t1Space
  have h' : (⟨y, he⟩ : p ⁻¹' {p y'}) ⤳ ⟨y', rfl⟩ := IsInducing.subtypeVal.specializes_iff.mp h
  exact congrArg Subtype.val h'.eq

open Order in
lemma dim_closure_integral (p : Y ⟶ X) [IsIntegralHom p] (y : Y) :
    topologicalKrullDim (closure ({y} : Set Y)) =
      topologicalKrullDim (closure ({p y} : Set X)) := by
  have hp : StrictMono p := by
    intro a b hab
    rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at hab ⊢
    refine ⟨hab.1.map p.continuous, fun h ↦ hab.2 ?_⟩
    have := eq_of_integral_specializes p hab.1 (h.antisymm (hab.1.map p.continuous)).eq.symm
    rw [this]
  rw [topologicalKrullDim_closure_singleton, topologicalKrullDim_closure_singleton]
  refine congrArg _ (height_eq_of_strictMono p hp (fun a b hab ↦ ?_) y)
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes] at hab
  obtain ⟨a', ha', rfl⟩ := p.isClosedMap.specializingMap hab.1
  refine ⟨a', ?_, rfl⟩
  rw [lt_iff_le_not_ge, Scheme.le_iff_specializes, Scheme.le_iff_specializes]
  exact ⟨ha', fun h ↦ hab.2 (h.map p.continuous)⟩

variable (ℓ : ℕ) [Fact ℓ.Prime]

private lemma stalkZeroLocus_pull_iff (p : Y ⟶ X) (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M) (y : Y) :
    p y ∈ stalkZeroLocus ℓ M ↔
      y ∈ stalkZeroLocus ℓ ((p)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M) := by
  constructor
  · intro h Ω _ _ s hs
    exact (h Ω (s ≫ p) (congrArg p hs)).of_iso
      ((upperStarComp _ s p).app M).symm
  · intro h
    obtain ⟨Ω, _, _, s, rfl⟩ := exists_spec_sepClosure Y y
    exact mem_stalkZeroLocus_of_isZero_upperStar hM (s ≫ p)
      ((h Ω s rfl).of_iso ((upperStarComp _ s p).app M))

set_option maxHeartbeats 1000000 in
lemma stalkZero_pull_iff (p : Y ⟶ X) (K : Db ℓ X) (y : Y) (q : ℤ) :
    IsZero ((stalk ℓ X (p y) q).obj K) ↔
      IsZero ((stalk ℓ Y y q).obj ((pull ℓ p).obj K)) := by
  let M := (ordinary ℓ X q).obj K
  have hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M := K.property.2 q
  have hN := IsConstructibleModuleObject.upperStar (Profinite.padicAlgClRingObj ℓ) p hM
  let e := (fiber ℓ Y y).mapIso (pullOrdinaryIso ℓ p K q)
  exact (isZero_fiber_iff ℓ X (p y) M hM).trans ((stalkZeroLocus_pull_iff ℓ p M hM y).trans <|
    (isZero_fiber_iff ℓ Y y _ hN).symm.trans
      ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩)

lemma le_pull_integral (p : Y ⟶ X) [IsIntegralHom p] (K : Db ℓ X) (n : ℤ)
    (h : le ℓ X n K) : le ℓ Y n ((pull ℓ p).obj K) := by
  intro y q hq
  rw [dim_closure_integral p y]
  exact h (p y) q (fun hz ↦ hq ((stalkZero_pull_iff ℓ p K y q).mp hz))

lemma le_pull_integral_iff (p : Y ⟶ X) [IsIntegralHom p] [Surjective p]
    (K : Db ℓ X) (n : ℤ) : le ℓ X n K ↔ le ℓ Y n ((pull ℓ p).obj K) := by
  refine ⟨le_pull_integral ℓ p K n, fun h x q ↦ ?_⟩
  obtain ⟨y, rfl⟩ := p.surjective x
  intro hq
  rw [← dim_closure_integral p y]
  exact h y q (fun hz ↦ hq ((stalkZero_pull_iff ℓ p K y q).mpr hz))

theorem integralSupport : IntegralSupportStatement.{u} := by
  intro ℓ _ X Y p K
  refine ⟨stalkZero_pull_iff ℓ p K, ?_⟩
  intro _
  refine ⟨dim_closure_integral p, le_pull_integral ℓ p K, ?_⟩
  intro _ n
  exact le_pull_integral_iff ℓ p K n

end Langlands.Geometry.Perverse
