import Langlands.Endoscopy.GeometricTransfer.TwistedTraceCoordinates
import Langlands.GroupScheme.StabilizerImageDichotomy

/-! # Separating closed twisted orbits -/

noncomputable section
open Set CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
set_option autoImplicit false

namespace Langlands.Endoscopy.GeometricTransfer.TwistedTrace
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme.AffineLinearEmbedding

universe u
variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {B : CommAlgCat.{u} (CommRingCat.of F)}
  (j : (algSpec (CommRingCat.of F)).obj (Opposite.op B) ≅ G.X)

include j in
theorem finiteType [LocallyOfFiniteType G.X.hom] : Algebra.FiniteType F B := by
  have h : LocallyOfFiniteType ((algSpec (CommRingCat.of F)).obj (Opposite.op B)).hom := by
    have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
    rw [← Over.w j.hom]
    exact MorphismProperty.comp_mem _ _ _ inferInstance (inferInstanceAs (LocallyOfFiniteType G.X.hom))
  exact RingHom.finiteType_algebraMap.mp
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType).mp h)

theorem evaluate_surjective : Function.Surjective (evaluate j) := by
  intro f
  let e := (corepresentableBy G j).homEquiv (Y := CommAlgCat.of F F)
  let a : B ⟶ CommAlgCat.of F F := CommAlgCat.ofHom f
  refine ⟨(rationalPointEquiv F G.X).symm (e a), ?_⟩
  unfold evaluate
  erw [(rationalPointEquiv F G.X).apply_symm_apply, e.symm_apply_apply]
  rfl

theorem point_eq (x : rationalPoints G) :
    x.left (IsLocalRing.closedPoint F) = j.hom.left
      (PrimeSpectrum.comap (evaluate j x).toRingHom (IsLocalRing.closedPoint F)) := by
  let e := (corepresentableBy G j).homEquiv (Y := CommAlgCat.of F F)
  have h := e.apply_symm_apply (rationalPointEquiv F G.X x)
  have h' := congrArg (fun y : (algSpec (CommRingCat.of F)).obj
    (Opposite.op (CommAlgCat.of F F)) ⟶ G.X => y.left (IsLocalRing.closedPoint F)) h
  dsimp only at h'
  rw [rationalPointEquiv_left] at h'
  exact h'.symm

variable (α : G ≅ G)

/-- Ideal of regular functions vanishing along a twisted orbit. -/
def orbitIdeal (p : rationalPoints G) : Ideal B :=
  ⨅ g, RingHom.ker (evaluate j ((rationalTwist α).conj g p))

theorem mem_orbitIdeal {p : rationalPoints G} {z : B} :
    z ∈ orbitIdeal j α p ↔ ∀ g, evaluate j ((rationalTwist α).conj g p) z = 0 := by
  simp only [orbitIdeal, Ideal.mem_iInf, RingHom.mem_ker]

/-- The rational points of some Zariski closed subset form the orbit. -/
def ClosedOrbit (p : rationalPoints G) : Prop :=
  ∃ Z : Set G.X.left, IsClosed Z ∧ ∀ y : rationalPoints G,
    y.left (IsLocalRing.closedPoint F) ∈ Z ↔ ∃ g, y = (rationalTwist α).conj g p

theorem orbit_of_vanish {p : rationalPoints G} (hp : ClosedOrbit α p)
    (x : rationalPoints G) (hx : ∀ z ∈ orbitIdeal j α p, evaluate j x z = 0) :
    ∃ g, x = (rationalTwist α).conj g p := by
  obtain ⟨Z, hZ, h⟩ := hp
  obtain ⟨S, hS⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus (R := B) _).mp
    (hZ.preimage j.hom.left.continuous)
  have key (y : rationalPoints G) : (∃ g, y = (rationalTwist α).conj g p) ↔
      ∀ z ∈ S, evaluate j y z = 0 := by
    rw [← h, point_eq j]
    change PrimeSpectrum.comap (evaluate j y).toRingHom (IsLocalRing.closedPoint F) ∈
      j.hom.left ⁻¹' Z ↔ _
    rw [hS]
    refine (PrimeSpectrum.mem_zeroLocus _ _).trans (forall₂_congr fun z _ => ?_)
    change evaluate j y z ∈ IsLocalRing.maximalIdeal F ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]
  exact (key x).mpr fun z hz => hx z ((mem_orbitIdeal j α).mpr fun g =>
    (key _).mp ⟨g, rfl⟩ z hz)

variable [IsAlgClosed F] [LocallyOfFiniteType G.X.hom]

theorem orbitIdeal_sup {p q : rationalPoints G} (hp : ClosedOrbit α p)
    (hq : ClosedOrbit α q) (hne : ¬ ∃ g, (rationalTwist α).conj g p = q) :
    orbitIdeal j α p ⊔ orbitIdeal j α q = ⊤ := by
  by_contra hn
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hn
  have : Algebra.FiniteType F B := finiteType j
  obtain ⟨f, hf⟩ := StabilizerImageDichotomy.exists_algHom_of_isMaximal (k := F) m
  obtain ⟨x, rfl⟩ := evaluate_surjective j f
  obtain ⟨g, hg⟩ := orbit_of_vanish j α hp x fun z hz =>
    (hf z).mpr (hle (Submodule.mem_sup_left hz))
  obtain ⟨k, hk⟩ := orbit_of_vanish j α hq x fun z hz =>
    (hf z).mpr (hle (Submodule.mem_sup_right hz))
  apply hne
  refine ⟨g * k⁻¹, ?_⟩
  rw [TwistedSpace.conj_mul, ← hg, hk, ← TwistedSpace.conj_mul, mul_inv_cancel,
    TwistedSpace.conj, inv_one, TwistedSpace.one_left, TwistedSpace.right_one]

theorem exists_separating_trace [CharZero F] [IsAffine G.X.left]
    (hG : IsConnectedReductive G) {p q : rationalPoints G} (hp : ClosedOrbit α p)
    (hq : ClosedOrbit α q) (hne : ¬ ∃ g, (rationalTwist α).conj g p = q) :
    ∃ T : TwistedTrace α, T.value p = 0 ∧ T.value q = 1 := by
  obtain ⟨⟨B⟩, ⟨j⟩⟩ := (essImage_algSpec (G := G.X)).mpr (by infer_instance)
  have h := orbitIdeal_sup j α hp hq hne
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp h)
  let x : Bool → rationalPoints G := fun i => if i then q else p
  let c : Bool → F := fun i => if i then 1 else 0
  have hz : ∀ i g, evaluate j ((rationalTwist α).conj g (x i)) a = c i := by
    intro i g
    cases i
    · exact (mem_orbitIdeal j α).mp ha g
    · have he := congrArg (evaluate j ((rationalTwist α).conj g q)) hab
      rw [map_add, (mem_orbitIdeal j α).mp hb g, add_zero, map_one] at he
      exact he
  obtain ⟨T, hT⟩ := exists_trace_of_regular j hG α x c a hz
  exact ⟨T, hT false, hT true⟩

end Langlands.Endoscopy.GeometricTransfer.TwistedTrace
