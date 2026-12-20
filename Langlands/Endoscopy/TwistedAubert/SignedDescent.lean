import Langlands.Endoscopy.TwistedAubert.TerminalSign
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.Representation.Smooth.Schur.Proof

/-! # The Euler sign on a terminal quotient and its detection by twisted traces -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.TraceDiagram
open BaseChange MeasureTheory HarmonicAnalysis
universe u v w a b

variable {G : Type u} [Group G] [TopologicalSpace G] {C : TraceDiagram.{u,v} G}
  {Y : Type w} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ G Y}
  {m : ℕ} {q : (C.ρ m).IntertwiningMap π} (h : C.Resolves m q)

/-- The action on the last quotient, including the Euler sign. The linear section of
`q` is auxiliary. The value on any lift is given by `signedOp_apply`. -/
def Resolves.signedOp (h : C.Resolves m q) : Module.End ℂ Y :=
  let s := (q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.2.2)).choose
  (-1 : ℂ) ^ m • (q.toLinearMap.comp ((C.op m).comp s))

theorem Resolves.signedOp_apply (h : C.Resolves m q) (v : C.V m) :
    h.signedOp (q v) = (-1 : ℂ) ^ m • q (C.op m v) := by
  unfold signedOp
  dsimp only [LinearMap.smul_apply, LinearMap.comp_apply]
  congr 1
  apply C.op_quotient m q h
  exact LinearMap.congr_fun (q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr h.2.2)).choose_spec (q v)

theorem Resolves.twists (h : C.Resolves m q) (θ : G → G)
    (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v)) (g : G) (y : Y) :
    h.signedOp (π g y) = π (θ g) (h.signedOp y) := by
  obtain ⟨v,rfl⟩ := h.2.2 y
  rw [← q.isIntertwining _ _ g, h.signedOp_apply, ht, h.signedOp_apply,
    q.isIntertwining _ _, map_smul]

/-- A commuting square at the last degree suffices for naturality of the signed action. -/
theorem Resolves.natural (h : C.Resolves m q) {D : TraceDiagram.{u,a} G}
    {Z : Type b} [AddCommGroup Z] [Module ℂ Z] {τ : Representation ℂ G Z}
    {p : (D.ρ m).IntertwiningMap τ} (hp : D.Resolves m p)
    (L : C.V m →ₗ[ℂ] D.V m) (f : π.IntertwiningMap τ)
    (lift : ∀ v, p (L v) = f (q v)) (comm : ∀ v, D.op m (L v) = L (C.op m v))
    (y : Y) : hp.signedOp (f y) = f (h.signedOp y) := by
  obtain ⟨v,rfl⟩ := h.2.2 y
  rw [← lift, hp.signedOp_apply, comm, lift, h.signedOp_apply, map_smul]

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

theorem Resolves.trace_signedOp (h : C.Resolves m q) (ha : IsAdmissible π)
    (f : SchwartzBruhat G) : C.alternating μ m f = twistedDistribution μ π ha h.signedOp f := by
  have hu (v : C.V m) : q (C.op m v) = ((-1 : ℂ)^m • h.signedOp) (q v) := by
    rw [LinearMap.smul_apply, h.signedOp_apply, smul_smul, ← mul_pow]
    simp
  rw [C.alternating_eq μ m ha q h _ hu, twistedDistribution_smul, LinearMap.smul_apply,
    smul_eq_mul, ← mul_assoc, ← mul_pow]
  simp

/-- For an irreducible admissible last quotient and a continuous involution, the
Euler trace identity determines the signed operator on every vector. -/
theorem Resolves.signedOp_eq_of_trace (h : C.Resolves m q) (ha : IsAdmissible π)
    (hi : π.IsIrreducible) (θ : G ≃* G) (hc : Continuous θ) (hθ : Function.Involutive θ)
    (ht : ∀ g v, C.op m (C.ρ m g v) = C.ρ m (θ g) (C.op m v))
    (A : Y ≃ₗ[ℂ] Y) (hA : ∀ g y, A (π g y) = π (θ g) (A y)) (β : ℂ)
    (euler : ∀ f, C.alternating μ m f = β * twistedDistribution μ π ha A.toLinearMap f) :
    h.signedOp = β • A.toLinearMap := by
  let F : π.IntertwiningMap π := ⟨A.symm.toLinearMap.comp h.signedOp, fun g => by
    apply LinearMap.ext
    intro y
    change A.symm (h.signedOp (π g y)) = π g (A.symm (h.signedOp y))
    apply A.injective
    rw [A.apply_symm_apply, h.twists θ ht, hA, A.apply_symm_apply]⟩
  obtain ⟨c,he,_⟩ := admissibleSchur_scalarEndomorphism π ha hi F
  have hscalar : h.signedOp = c • A.toLinearMap := by
    ext y
    have hy := congrArg (fun t : π.IntertwiningMap π => t y) he
    change A.symm (h.signedOp y) = c • y at hy
    rw [← A.apply_symm_apply (h.signedOp y), hy, map_smul]
    rfl
  obtain ⟨f,hf⟩ := exists_twistedDistribution_test_values μ θ
    (exists_compact_openSubgroup_symm_mem θ hc 2 (by decide) (fun g => hθ g))
    (V := fun _ : Unit => Y) (fun _ => π) (fun _ => ha) (fun _ => hi)
    (fun _ _ hne => (hne (Subsingleton.elim _ _)).elim) (fun _ => A.toLinearMap)
    (fun _ g => LinearMap.ext (hA g)) (fun _ => A.injective) (fun _ => 1)
  have hf' : twistedDistribution μ π ha A.toLinearMap f = 1 := hf ()
  have e := euler f
  rw [h.trace_signedOp μ ha, hscalar, twistedDistribution_smul, LinearMap.smul_apply,
    smul_eq_mul, hf', mul_one, mul_one] at e
  exact e ▸ hscalar

end Langlands.Endoscopy.TwistedAubert.TraceDiagram
