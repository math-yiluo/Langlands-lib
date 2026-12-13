import Langlands.BaseChange.Unitary.SimilitudeRationalClasses

/-! # Conjugacy invariance of adelic similitude fibres -/

noncomputable section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary

private theorem orderedNorm_mul_inv {X : Type} [Group X] (θ : X →* X)
    (l : ℕ) (u c : X) :
    similitudeOrderedNorm θ l (c⁻¹ * u * θ c) =
      c⁻¹ * similitudeOrderedNorm θ l u * (θ^[l]) c := by
  have hs (m : ℕ) (x : X) :
      similitudeOrderedNorm θ (m + 1) x = similitudeOrderedNorm θ m x * (θ^[m]) x := by
    rw [similitudeOrderedNorm, List.range_succ, List.map_append, List.prod_append]
    simp [similitudeOrderedNorm]
  induction l with
  | zero => simp [similitudeOrderedNorm]
  | succ l ih =>
    rw [hs, hs, ih, iterate_map_mul, iterate_map_mul, iterate_map_inv,
      ← Function.iterate_succ_apply]
    group

section Fields

variable {k F : Type} [Field k] [Field F] [Algebra k F]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

private theorem coefficientTwist_iterate (τ : Aut H) (A : CommAlgCat (CommRingCat.of k))
    (l : ℕ) (x : H.affinePoints A) :
    ((H.affinePointsTarget τ.asIso.hom A)^[l]) x =
      H.affinePointsTarget (τ ^ l).asIso.hom A x := by
  induction l with
  | zero =>
    change x = x ≫ 𝟙 H.X
    exact (Category.comp_id _).symm
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Aut.mul_asIso]
    simp only [affinePointsTarget_apply, Iso.trans_hom, Grp.comp_hom_hom, Category.assoc]

private theorem stableConjugate_of_conjugate {x y : G.affinePoints (CommAlgCat.of k F)}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id _) x y) :
    SimilitudeStablyConjugate x y := by
  obtain ⟨c, _, hc⟩ := h
  refine ⟨geometricPointMap G c, Subgroup.mem_top _, ?_⟩
  simpa only [_root_.map_mul, _root_.map_inv, MonoidHom.id_apply] using
    congrArg (geometricPointMap (F := F) G) hc

/-- Local stable norm matching is invariant under twisted conjugation when the
twisting automorphism has period dividing the length of the ordered norm. -/
theorem isSimilitudeStableNorm_of_twistedConjugate (j : G ⟶ H) (τ : Aut H) (l : ℕ)
    (hτ : τ ^ l = 1) (g : G.affinePoints (CommAlgCat.of k F))
    {y z : H.affinePoints (CommAlgCat.of k F)}
    (hy : IsSimilitudeStableNorm j τ l g y)
    (hyz : IsTwistedConjugate ⊤ (H.affinePointsTarget τ.asIso.hom (CommAlgCat.of k F)) y z) :
    IsSimilitudeStableNorm j τ l g z := by
  let A := CommAlgCat.of k F
  let θ := H.affinePointsTarget τ.asIso.hom A
  obtain ⟨c, _, hc⟩ := hyz
  change c⁻¹ * y * θ c = z at hc
  have hperiod : (θ^[l]) c = c := by
    rw [coefficientTwist_iterate, hτ]
    change c ≫ 𝟙 H.X = c
    exact Category.comp_id _
  have hN : IsTwistedConjugate ⊤ (MonoidHom.id _)
      (similitudeOrderedNorm θ l y) (similitudeOrderedNorm θ l z) := by
    refine ⟨c, Subgroup.mem_top _, ?_⟩
    rw [← hc, orderedNorm_mul_inv, hperiod, MonoidHom.id_apply]
  exact (stableConjugate_of_conjugate hN).symm.trans hy

end Fields

section Adeles

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}

set_option maxHeartbeats 800000 in
/-- Ordinary local stable matching is constant on an adelic conjugacy class. -/
theorem isSimilitudeAdelicStableClass_of_conjugate
    (g : RationalGroupPoints k G) {x y : normOneSubgroup k G}
    (hx : IsSimilitudeAdelicStableClass g x.val)
    (hxy : IsTwistedConjugate ⊤ (MonoidHom.id _) x y) :
    IsSimilitudeAdelicStableClass g y.val := by
  obtain ⟨c, _, hc⟩ := hxy
  have h (v : Place k) :
      IsTwistedConjugate ⊤ (MonoidHom.id (PlaceGroupPoints k G v))
        (atPlace k G v x.val) (atPlace k G v y.val) := by
    let f := (atPlace k G v).toMonoidHom.comp (normOneSubgroup k G).subtype
    refine ⟨f c, Subgroup.mem_top _, ?_⟩
    change (f c)⁻¹ * f x * f c = f y
    have hv := congrArg f hc
    simpa only [MonoidHom.id_apply, _root_.map_mul, _root_.map_inv] using hv
  exact ⟨fun v => (hx.1 v).trans (stableConjugate_of_conjugate (F := v.Completion) (h (.inl v))),
    fun v => (hx.2 v).trans (stableConjugate_of_conjugate
      (F := FiniteCompletion k v) (h (.inr v)))⟩

/-- Local stable norm matching is constant on a twisted adelic conjugacy class. -/
theorem isSimilitudeAdelicNormClass_of_twistedConjugate
    (j : G ⟶ H) (τ : Aut H) (l : ℕ) (hτ : τ ^ l = 1)
    (g : RationalGroupPoints k G) {y z : normOneSubgroup k H}
    (hy : IsSimilitudeAdelicNormClass j τ l g y.val)
    (hyz : IsTwistedConjugate ⊤ (normOneAut k τ).toMonoidHom y z) :
    IsSimilitudeAdelicNormClass j τ l g z.val := by
  obtain ⟨c, _, hc⟩ := hyz
  have h (v : Place k) : IsTwistedConjugate ⊤
      (H.affinePointsTarget τ.asIso.hom (placeCompletion k v))
      (atPlace k H v y.val) (atPlace k H v z.val) := by
    refine ⟨atPlace k H v c.val, Subgroup.mem_top _, ?_⟩
    have hv := congrArg (fun q : normOneSubgroup k H => atPlace k H v q.val) hc
    change atPlace k H v (c.val⁻¹ * y.val * map k H H τ.asIso.hom c.val) =
      atPlace k H v z.val at hv
    simpa only [_root_.map_mul, _root_.map_inv, atPlace_map] using hv
  exact ⟨fun v => isSimilitudeStableNorm_of_twistedConjugate j τ l hτ _ (hy.1 v) (h (.inl v)),
    fun v => isSimilitudeStableNorm_of_twistedConjugate j τ l hτ _ (hy.2 v) (h (.inr v))⟩

end Adeles

end Langlands.BaseChange.Unitary
