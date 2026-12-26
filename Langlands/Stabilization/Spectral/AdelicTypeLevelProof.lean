import Langlands.Stabilization.Spectral.AdelicTypeLevel
import Langlands.Stabilization.Spectral.AdelicUnitTestProof
import Langlands.Stabilization.Spectral.AdelicMultiplierSeparationProof

/-! # Detecting the pointwise stabilizer of a type space on finitely many tests -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global Global.AdelicGroupPoints TraceFormula TraceFormula.TwistedDiscrete

universe v

section Types

variable {C X : Type} [Group C] [TopologicalSpace C] [AddCommGroup X] [Module ℂ X]
  (T : CompactTypeData C) (ρ : Representation ℂ C X)

private theorem orbit_linear {x : X} (hx : x ∈ T.span ρ) :
    ∃ Φ : Module.End ℂ (Fin T.dimension → ℂ) →ₗ[ℂ] X,
      ∀ k, Φ (T.representation k) = ρ k x := by
  let U : Submodule ℂ X :=
    { carrier := {y | ∃ Φ : Module.End ℂ (Fin T.dimension → ℂ) →ₗ[ℂ] X,
                        ∀ k, Φ (T.representation k) = ρ k y}
      zero_mem' := ⟨0, fun k => by simp⟩
      add_mem' := by
        rintro y z ⟨Φ, hΦ⟩ ⟨Ψ, hΨ⟩
        exact ⟨Φ + Ψ, fun k => by rw [LinearMap.add_apply, hΦ, hΨ, map_add]⟩
      smul_mem' := by
        rintro a y ⟨Φ, hΦ⟩
        exact ⟨a • Φ, fun k => by rw [LinearMap.smul_apply, hΦ, map_smul]⟩ }
  have hs : T.span ρ ≤ U := by
    apply iSup_le
    rintro L _ ⟨y, rfl⟩
    exact ⟨L.toLinearMap.comp (LinearMap.applyₗ y),
      fun k => Representation.IntertwiningMap.isIntertwining _ _ L k y⟩
  exact hs hx

private theorem finite_stabilizer_witness {I : Type} (h : I → X)
    (hh : ∀ i, h i ∈ T.span ρ) :
    ∃ s : Finset I, ∀ k : C, (∀ i ∈ s, ρ k (h i) = h i) → ∀ i, ρ k (h i) = h i := by
  classical
  choose Φ hΦ using fun i => orbit_linear T ρ (hh i)
  let U (s : Finset I) := ⨅ i ∈ s, LinearMap.ker (Φ i)
  have hex : ∃ n : ℕ, ∃ s : Finset I, Module.finrank ℂ (U s) = n := ⟨_, ∅, rfl⟩
  obtain ⟨s, hs⟩ := Nat.find_spec hex
  have hle (i : I) : U s ≤ LinearMap.ker (Φ i) := by
    have hi : U (insert i s) ≤ U s := by
      exact le_iInf fun j => le_iInf fun hj =>
        iInf₂_le j (Finset.mem_insert_of_mem hj)
    have he : U (insert i s) = U s := Submodule.eq_of_le_of_finrank_le hi
      (hs.le.trans (Nat.find_min' hex ⟨insert i s, rfl⟩))
    rw [← he]
    exact iInf₂_le i (Finset.mem_insert_self _ _)
  refine ⟨s, fun k hk i => ?_⟩
  have he (j : I) : T.representation k - T.representation 1 ∈ LinearMap.ker (Φ j) ↔
      ρ k (h j) = h j := by
    rw [LinearMap.mem_ker, map_sub, hΦ, hΦ, map_one, sub_eq_zero]
    rfl
  refine (he i).mp (hle i ?_)
  exact (Submodule.mem_iInf _).mpr fun j =>
    (Submodule.mem_iInf _).mpr fun hj => (he j).mpr (hk j hj)

end Types

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {K : AdelicLevels F G}
  {V : Finset (FinitePlace F)}

local notation "A" => AdelicGroupPoints F G

omit [LocallyOfFiniteType G.X.hom] in
private theorem outside_isCompact (K : AdelicLevels F G) (V : Finset (FinitePlace F)) :
    IsCompact (CanonicalSelectedTrace.outside (G := G) K.L V : Set A) := by
  rw [← K.away_eq]
  exact (K.away V).isCompact.image continuous_subtype_val

private theorem outside_le_full (D : AdelicTwist F G) (K : AdelicLevels F G)
    (V : Finset (FinitePlace F)) :
    CanonicalSelectedTrace.outside (G := G) K.L V ≤ K.full D := by
  intro x hx
  refine ⟨?_, Subgroup.mem_iInf.mpr fun p => ?_⟩
  · change infinite F G x ∈ D.K
    rw [hx.1]
    exact D.K.one_mem
  · change atPlace F G (.inr p) x ∈ K.L p
    by_cases hp : p ∈ V
    · rw [hx.2.1 p hp]
      exact (K.L p).one_mem
    exact hx.2.2 p hp

private theorem unit_left_invariant {f : D.Test} (hf : IsUnitOff K.L V f.val)
    (x : A) (hx : x ∈ CanonicalSelectedTrace.outside (G := G) K.L V) (y : A) :
    f.val (x * y) = f.val y := by
  classical
  obtain ⟨g, he⟩ := hf
  have hm : (∀ p ∉ V, atPlace F G (.inr p) (x * y) ∈ K.L p) ↔
      (∀ p ∉ V, atPlace F G (.inr p) y ∈ K.L p) := by
    simp only [map_mul]
    exact forall_congr' fun p => forall_congr' fun hp => (K.L p).mul_mem_cancel_left (hx.2.2 p hp)
  have heq : (fun p : V => atPlace F G (.inr p.val) (x * y)) =
      (fun p : V => atPlace F G (.inr p.val) y) := by
    funext p
    rw [map_mul, hx.2.1 p.val p.property, one_mul]
  rw [he]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, hm, heq, map_mul (infinite F G), hx.1, one_mul]

private theorem unramified_of_left_invariant (π : AdelicOmegaRep.{0,v} D) {f : D.Test}
    (hf : ∀ x ∈ CanonicalSelectedTrace.outside (G := G) K.L V, ∀ y, f.val (x * y) = f.val y)
    (hc : π.character f ≠ 0) : π.UnramifiedOff K V := by
  have hn : π.integrated f ≠ 0 := by
    intro h
    have h0 : π.integrated f = (0 : ℂ) • π.integrated f := by rwa [zero_smul]
    exact hc ((π.character_of_integrated_smul h0).trans (zero_mul _))
  have hex : ∃ t : π.V, π.integrated f t ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨t, ht⟩ := hex
  refine ⟨π.integrated f t, ht, ?_⟩
  intro x hx
  apply (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr
  intro l
  change (l.comp (π.rho x)) (π.integrated f t) = l (π.integrated f t)
  rw [AdelicOmegaRep.integrated, (π.integrals f).choose_spec.2, (π.integrals f).choose_spec.2]
  refine Eq.trans ?_ (integral_mul_left_eq_self
    (fun y : A => f.val y * l (π.rho y t)) x)
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  exact congrArg₂ (· * ·) (hf x hx y).symm
    (congrArg (fun T : π.V →L[ℂ] π.V => l (T t)) (map_mul π.rho x y).symm)

/-- The same outside level works for all tests and all detected representations. -/
theorem adelicTypeLevel : AdelicTypeLevelStatement.{v} := by
  intro F _ _ G _ _ D K T
  let I := {f : D.Test // T.Contains (K.full D).subtype f.val}
  obtain ⟨s, hs⟩ := finite_stabilizer_witness T.left (TestTypes.leftAction (K.full D).subtype)
    (fun f : I => f.val.val) (fun f => f.property.1)
  have hu : ∀ᶠ V : Finset (FinitePlace F) in atTop, ∀ f ∈ s, IsUnitOff K.L V f.val.val :=
    (eventually_all_finset s).mpr fun f _ =>
      (adelicUnitTest F G D K.L K.compact K.eventual (outside_isCompact K ∅)).1 f.val
  filter_upwards [hu] with V hV
  have hfix (f : D.Test) (hf : T.Contains (K.full D).subtype f.val)
      (k : AdelicGroupPoints F G) (hk : k ∈ CanonicalSelectedTrace.outside (G := G) K.L V) (x : AdelicGroupPoints F G) :
      f.val (k * x) = f.val x := by
    let l : K.full D := ⟨k, outside_le_full D K V hk⟩
    have he (g : I) (y : AdelicGroupPoints F G) : TestTypes.leftAction (K.full D).subtype l⁻¹ g.val.val y =
        g.val.val (k * y) := by
      change g.val.val ((k⁻¹)⁻¹ * y) = _
      rw [inv_inv]
    have hall := hs l⁻¹ (fun g hg => funext fun y =>
      (he g y).trans (unit_left_invariant (f := g.val) (hV g hg) k hk y))
    exact (he ⟨f, hf⟩ x).symm.trans (congrFun (hall ⟨f, hf⟩) x)
  refine ⟨hfix, ?_⟩
  rintro π ⟨f, hf, hc⟩
  exact unramified_of_left_invariant π (hfix f hf) hc

end Langlands.Stabilization.Spectral
