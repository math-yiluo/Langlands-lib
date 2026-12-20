import Langlands.Endoscopy.Weighted.DiagramFolding
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # Neutral roots and the first centralizer -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard DiagramCentersProof

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {K : Type} [Field K]

/-- The four cases of a root in the first centralizer, expressed by the
norm of an indivisible representative and the two evaluations. -/
def DiagramRootOrbit.First (o : DiagramRootOrbit C) (ε : D'.X →+ Additive Kˣ)
    (s : D.Y →+ Additive ℂˣ) (χ : D'.X) : Prop :=
  (((ε o.χ).toMul : K) = 1 ∧ χ = o.χ ∧
    ((¬o.Multipliable ∧ o.dualNorm s = 1) ∨ (o.Multipliable ∧ o.dualNorm s = -1))) ∨
  (o.Multipliable ∧ o.dualNorm s = 1 ∧ χ = 2 • o.χ ∧
    (((ε o.χ).toMul : K) = 1 ∨ ((ε o.χ).toMul : K) = -1))

def HasDiagramFirstRoots (C : DiagramAmbient P H G) (ε : D'.X →+ Additive Kˣ)
    (s : D.Y →+ Additive ℂˣ) : Prop :=
  Set.range D'.datum.root = {χ | ∃ o : DiagramRootOrbit C, o.First ε s χ}

namespace DiagramAmbient
variable (C : DiagramAmbient P H G)

def OnRay (χ : D'.X) (j : G.I) : Prop :=
  ∃ m : ℤ, 0 < m ∧ ∀ y, D'.datum.toLinearMap χ (T.π (C.g y)) = m * G.datum.root' j y

theorem first_onRay (i : A.I) : C.OnRay (D'.datum.root (C.firstIndex i)) (C.barredIndex i) := by
  refine ⟨P.multiplier i, by exact_mod_cast multiplier_pos P i, fun y => ?_⟩
  change D'.datum.root' (C.firstIndex i) _ = _
  rw [C.first, C.barred, DiagramRootTable.multiplier, diagramRootSum]
  simp only [twist_pow_fixed (g_fixed C y), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem ray_unique {χ : D'.X} {i j : G.I} (hi : C.OnRay χ i) (hj : C.OnRay χ j) : i = j := by
  obtain ⟨m, hm, hmi⟩ := hi
  obtain ⟨n, hn, hnj⟩ := hj
  have he : m • G.datum.root i = n • G.datum.root j := by
    apply (LinearMap.IsPerfPair.bijective_left G.datum.toLinearMap).injective
    ext y
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    exact (hmi y).symm.trans (hnj y)
  have hd : ¬ LinearIndependent ℤ ![G.datum.root i, G.datum.root j] := by
    intro hl
    exact hm.ne' ((LinearIndependent.pair_iff.mp hl m (-n) (by rw [neg_smul, he, add_neg_cancel])).1)
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := G.datum) i j hd with h | h
  · exact G.datum.root.injective h
  · have h' : G.datum.root' i (G.datum.coroot j) = -2 := by
      unfold RootPairing.root'
      rw [h, map_neg, LinearMap.neg_apply]
      exact congrArg Neg.neg (G.datum.root_coroot_two j)
    have hy := (hmi (G.datum.coroot j)).symm.trans (hnj _)
    rw [h', RootPairing.root'_coroot_eq_pairing, RootPairing.pairing_same] at hy
    omega

end DiagramAmbient

namespace DiagramFolding
variable (h : DiagramFolding C) {ε : D'.X →+ Additive Kˣ} {s : D.Y →+ Additive ℂˣ}
  (hc : HasDiagramCentralizerRoots C ε)

include h in
private theorem single_iff (o : DiagramRootOrbit C) (j : G.I)
    (hj : ∀ y, G.datum.root' j y = diagramRestriction C o.α y) :
    (s (C.g (G.datum.coroot j))).toMul = 1 ↔
      o.dualNorm s = 1 ∨ (o.Multipliable ∧ o.dualNorm s = -1) := by
  classical
  have hs (x : ℂˣ) : x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
    simp only [← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg,
      sq_eq_one_iff]
  rw [h.single o j hj, map_nsmul, toMul_nsmul]
  change o.dualNorm s ^ _ = 1 ↔ _
  by_cases hm : o.Multipliable <;> simp [hm, hs]

include h hc in
private theorem single_ray (o : DiagramRootOrbit C) (hv : ((ε o.χ).toMul : K) = 1)
    (hs : o.dualNorm s = 1 ∨ (o.Multipliable ∧ o.dualNorm s = -1)) :
    ∃ j, (s (C.g (G.datum.coroot j))).toMul = 1 ∧ C.OnRay o.χ j ∧ C.OnRay (2 • o.χ) j := by
  have hr : diagramRestriction C o.α ∈ Set.range G.datum.root' := by
    rw [hc]
    exact ⟨o.α, ⟨o.χ, o.norm, by simp [diagramRootSign, o.indivisible, hv]⟩, rfl⟩
  obtain ⟨j, hj⟩ := hr
  have hn := (h.single_iff o j (fun y => by rw [hj]) (s := s)).mpr hs
  have hpos : (0 : ℤ) < o.length := by exact_mod_cast o.length_pos
  refine ⟨j, hn, ⟨o.length, hpos, fun y => ?_⟩, 2 * o.length, by omega, fun y => ?_⟩
  · rw [o.norm.on_fixed C, hj]; rfl
  · rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, o.norm.on_fixed C, hj, mul_assoc]
    rfl

include h hc in
theorem first_ray (hnorm : ∀ α, ∃ ψ, IsDiagramNorm T α ψ) {o : DiagramRootOrbit C} {χ : D'.X} (ho : o.First ε s χ) :
    ∃ j, (s (C.g (G.datum.coroot j))).toMul = 1 ∧ C.OnRay χ j := by
  rcases ho with ⟨hv, rfl, hs⟩ | ⟨hm, hs, rfl, hv | hv⟩
  · obtain ⟨j, hn, hr, _⟩ := h.single_ray hc o hv (hs.imp_left And.right)
    exact ⟨j, hn, hr⟩
  · obtain ⟨j, hn, _, hr⟩ := h.single_ray hc o hv (Or.inl hs)
    exact ⟨j, hn, hr⟩
  · obtain ⟨β, hb⟩ := hm
    have hh : DiagramHasHalfRoot C β := ⟨o.α, hb⟩
    have hr : diagramRestriction C β ∈ Set.range G.datum.root' := by
      rw [hc]
      obtain ⟨ψ, hψ⟩ := hnorm β
      exact ⟨β, ⟨ψ, hψ, by rw [← o.norm_double hb hψ]; simp [diagramRootSign, hh, hv]⟩, rfl⟩
    obtain ⟨j, hj⟩ := hr
    have hd (y) : G.datum.root' j y = 2 * diagramRestriction C o.α y := by rw [hj, hb]
    refine ⟨j, by rw [h.double o j hd]; exact hs, o.length, by exact_mod_cast o.length_pos, fun y => ?_⟩
    rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, o.norm.on_fixed C, hd]
    unfold DiagramRootOrbit.length
    ring

variable (hnorm : ∀ α, ∃ ψ, IsDiagramNorm T α ψ)
  (hper : ∀ α, ¬DiagramHasHalfRoot C α → ∀ β,
    (∀ y, diagramRestriction C β y = 2 * diagramRestriction C α y) →
    Function.minimalPeriod T.θ.indexEquiv α = 2 * Function.minimalPeriod T.θ.indexEquiv β)

include h hc hnorm hper in
theorem neutral_ray {j : G.I} (hn : (s (C.g (G.datum.coroot j))).toMul = 1) :
    ∃ o : DiagramRootOrbit C, ∃ χ, o.First ε s χ ∧ C.OnRay χ j := by
  have hj : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j, rfl⟩
  rw [hc] at hj
  obtain ⟨β, ⟨ψ, hψ, hv⟩, he⟩ := hj
  change diagramRestriction C β = G.datum.root' j at he
  by_cases hh : DiagramHasHalfRoot C β
  · rw [diagramRootSign, ite_eq_left hh] at hv
    obtain ⟨α, hα⟩ := hh
    have hd (y) : G.datum.root' j y = 2 * diagramRestriction C α y := by rw [← he]; exact hα y
    have hi := DiagramRootChart.half_indivisible j α hd
    obtain ⟨χ, hχ⟩ := hnorm α
    let o : DiagramRootOrbit C := ⟨α, hi, χ, hχ, hper _ hi⟩
    rw [h.double o j hd] at hn
    rw [← o.norm_double hα hψ] at hv
    refine ⟨o, 2 • o.χ, Or.inr ⟨⟨β, hα⟩, hn, rfl, Or.inr hv⟩, o.length,
      by exact_mod_cast o.length_pos, fun y => ?_⟩
    rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, o.norm.on_fixed C, hd]
    rw [mul_left_comm]
    rfl
  · rw [diagramRootSign, ite_eq_right hh] at hv
    let o : DiagramRootOrbit C := ⟨β, hh, ψ, hψ, hper _ hh⟩
    have hs := (h.single_iff o j (fun y => by rw [← he]) (s := s)).mp hn
    have hrj : C.OnRay o.χ j := by
      refine ⟨o.length, by exact_mod_cast o.length_pos, fun y => ?_⟩
      rw [← he, o.norm.on_fixed C]
      rfl
    have hr' : C.OnRay (2 • o.χ) j := by
      obtain ⟨m, hm, hmy⟩ := hrj
      refine ⟨2 * m, by omega, fun y => ?_⟩
      rw [map_nsmul, LinearMap.smul_apply, two_smul, ← two_mul, hmy, mul_assoc]
    rcases hs with hs | hs
    · by_cases hm : o.Multipliable
      · exact ⟨o, 2 • o.χ, Or.inr ⟨hm, hs, rfl, Or.inl hv⟩, hr'⟩
      · exact ⟨o, o.χ, Or.inl ⟨hv, rfl, Or.inl ⟨hm, hs⟩⟩, hrj⟩
    · exact ⟨o, o.χ, Or.inl ⟨hv, rfl, Or.inr hs⟩, hrj⟩

include h hc hnorm hper in
/-- The neutral roots are exactly the roots indexed by the first
centralizer through the diagram's barred root map. -/
theorem neutral_iff (hf : HasDiagramFirstRoots C ε s) (j : G.I) :
    (s (C.g (G.datum.coroot j))).toMul = 1 ↔ j ∈ Set.range C.barredIndex := by
  constructor
  · intro hn
    obtain ⟨o, χ, ho, hr⟩ := h.neutral_ray hc hnorm hper hn
    have hχ : χ ∈ Set.range D'.datum.root := by rw [hf]; exact ⟨o, ho⟩
    obtain ⟨k, rfl⟩ := hχ
    obtain ⟨i, rfl⟩ := C.firstIndex.surjective k
    exact ⟨i, C.ray_unique (C.first_onRay i) hr⟩
  · rintro ⟨i, rfl⟩
    have hi : D'.datum.root (C.firstIndex i) ∈ Set.range D'.datum.root := ⟨_, rfl⟩
    rw [hf] at hi
    obtain ⟨o, ho⟩ := hi
    obtain ⟨k, hn, hr⟩ := h.first_ray hc hnorm ho
    rw [C.ray_unique (C.first_onRay i) hr]
    exact hn

end DiagramFolding
end Langlands.Endoscopy.Weighted
