import Langlands.Covering.KazhdanPatterson.KPInducingScalarRay
import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension

/-! # Contracting scalars of an inducing representation -/

noncomputable section

namespace Langlands.KazhdanPatterson.InducingScalar

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel (valuation)
open Filter MeasureTheory Jacquet ClosedSemidirect

attribute [local instance] trivialCoefficientAction

universe u v

/-- Evaluation at one, followed by a linear form, descends to ordinary coinvariants. -/
theorem functional_of_induction {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (T : Triple G)
    (π : SmoothRep.{0,u,v} ℂ G) (A : SmoothRep.{0,u,v} ℂ T.M)
    (j : π.representation.IntertwiningMap
      (((trivialRadicalCharacter T).normalizedInductionFunctor.obj A).representation))
    (hj : ∃ v, j v ≠ 0) (g : T.M) (α : ℂ) (hα : ∀ w, A.representation g w = α • w) :
    ∃ (f : Module.Dual ℂ (Coinvariants π.representation T.U)) (v : π),
      f (mk π.representation T.U v) ≠ 0 ∧
      ∀ y, f (action π.representation T.U T.M T.normalizes g y) =
        ((T.halfModulus g : ℂ) * α) * f y := by
  let θ := trivialRadicalCharacter T
  let E : π →ₗ[ℂ] A :=
    { toFun := fun x => θ.eval T.halfModulus A.representation (j x) 1
      map_add' := by intro x y; rw [map_add]; rfl
      map_smul' := by intro a x; rw [map_smul]; rfl }
  have he (x : π) (t : G) : E (π.representation t x) =
      θ.eval T.halfModulus A.representation (j x) t := by
    change θ.eval _ _ (j (π.representation t x)) _ = _
    rw [j.isIntertwining]
    exact (θ.normalizedInductionFunctor_obj_apply A t (j x) 1).trans
      (congrArg (θ.eval T.halfModulus A.representation (j x)) (one_mul t))
  obtain ⟨x, hx⟩ := hj
  have hE : ∃ v, E v ≠ 0 := by
    by_contra! h
    apply hx
    apply Subtype.ext
    apply Subtype.ext
    funext t
    exact (he x t).symm.trans (h _)
  obtain ⟨v, hv⟩ := hE
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℂ hv
  have hc (x : π) (u : T.U) (m : T.M) : E (π.representation (u.val * m.val) x) =
      (T.halfModulus m : ℂ) • A.representation m (E x) := by
    rw [he]
    simpa only [mul_one, show (θ.theta u : ℂ) = 1 from rfl, one_mul] using!
      θ.normalizedInductionFunctor_covariant A (j x) u m 1
  have hi (u : T.U) : (φ.comp E) ∘ₗ π.representation u = φ.comp E := by
    apply LinearMap.ext
    intro x
    have h : E (π.representation u x) = E x := by simpa using hc x u 1
    exact congrArg φ h
  refine ⟨lift π.representation T.U (φ.comp E) hi, v, hφ, ?_⟩
  intro y
  obtain ⟨w, rfl⟩ := mk_surjective π.representation T.U y
  have h := hc w 1 g
  rw [Subgroup.coe_one, one_mul, hα, smul_smul] at h
  rw [action_mk, lift_mk, lift_mk, LinearMap.comp_apply, h, map_smul, smul_eq_mul]
  rfl

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0) (B : BlockShape (m + 1))

set_option maxHeartbeats 800000 in
/-- The norm of the twisted inducing scalar must be strictly below one along
an ordered block scalar with one contracting coordinate and one fixed coordinate. -/
theorem strict_bound (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (π : KPGenuineSmoothRep.{v,u} σ D.topology ε)
    (A : KPGenuineLeviSmoothRep.{v,u} σ D.topology ε B)
    (g : Subgroup.center (leviPreimage B σ)) (a : Fin B.length → Fˣ)
    (hg : projection σ g.val.val = B.blockScalar F a)
    (ha : Monotone fun i => valuation F (a i : F))
    (b c : Fin B.length) (hb : valuation F (a b : F) < 1) (hc : a c = 1)
    (χ : σ.Extension →* ℂˣ) (α : ℂ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := σ.Extension ⧸ Subgroup.center σ.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (haar : Measure Q) [haar.IsHaarMeasure] (hχ : IsOpen (χ.ker : Set σ.Extension)),
      (π.obj.twist χ hχ).IsSquareIntegrableModuloCenter haar →
      ∀ j : π.obj.representation.IntertwiningMap
        (((kpNormalizedInduction σ D hn ε B).obj A).obj.representation),
      (∃ v, j v ≠ 0) → (∀ w, A.obj.representation g.val w = α • w) →
      ‖(χ g.val.val : ℂ) * α‖ < 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear (m + 1) F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let Q := σ.Extension ⧸ Subgroup.center σ.Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro _ haar _ hχ hsq j hj hα
  let T := kpParabolicTriple σ D hn B
  let O := kpOppositeParabolicTriple σ D hn B
  obtain ⟨f, v, hv, he⟩ := functional_of_induction T π.obj A.obj j hj g.val α hα
  obtain ⟨L, hL⟩ := π.obj.isSmooth v
  obtain ⟨K, hK, hsub, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn _
    (inter_mem (inter_mem L.mem_nhds_one (hχ.mem_nhds χ.ker.one_mem)) (diagonal_nhds σ D))
  have hfix : v ∈ fixedVectors π.obj.representation K.toSubgroup :=
    fixedVectors_antitone π.obj.representation (fun _ hx => (hsub hx).1.1) hL
  have hw := (hdata B).2.1 g a hg ha
  have hdisj := disjoint_powers σ B K (fun _ hx => (hsub hx).2) g.val.val a hg b c hb hc
  have hfact : ∀ k ∈ K, ∃ l ∈ K.toSubgroup ⊓ O.U, ∃ t ∈ K.toSubgroup ⊓ T.M,
      ∃ u ∈ K.toSubgroup ⊓ T.U, k = l * t * u := by
    intro k hk
    obtain ⟨⟨l, t, u⟩, h⟩ := (hdata B).1.2 ⟨k, hk⟩
    exact ⟨l.val, l.property, t.val, t.property, u.val, u.property, (congrArg Subtype.val h).symm⟩
  have h := strict_bound_of_coinvariant_functional haar π.obj χ hχ hsq K hK
    (fun _ hx => (hsub hx).1.2) T.U T.M O.U T.closed_U T.normalizes O.normalizes hfact
    (factor_unique σ D hn B) (center_le_leviPreimage B σ) g.val g.property hw hdisj
    f ((T.halfModulus g.val : ℂ) * α) he ⟨v, hfix⟩ hv
  have hnorm : ‖(T.inverseHalfModulus g.val : ℂ)‖ ^ 2 = (iwahoriIndex K T.U g.val.val : ℝ) :=
    norm_closedInverseHalfCharacter_sq hK T.closed_U T.M T.normalizes g.val hw.upper
  have hmul : (T.inverseHalfModulus g.val : ℂ) * (T.halfModulus g.val : ℂ) = 1 :=
    (T.halfModulus g.val).inv_val
  rw [← hnorm, ← mul_pow, ← norm_mul, show (T.inverseHalfModulus g.val : ℂ) *
      ((χ g.val.val : ℂ) * ((T.halfModulus g.val : ℂ) * α)) = (χ g.val.val : ℂ) * α by
    rw [mul_left_comm, ← mul_assoc (T.inverseHalfModulus g.val : ℂ), hmul, one_mul]] at h
  nlinarith only [h]

end Langlands.KazhdanPatterson.InducingScalar
