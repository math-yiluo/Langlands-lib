import Langlands.Endoscopy.Weighted.RealLeviCuts
import Langlands.Endoscopy.Weighted.PairedInvariantFrameProof

/-! # Invariant cuts in an induced root datum on the common torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.InducedDatum
open Nonstandard CentralProjection

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} {R : Node S} (F : InducedDatum ρ R)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The roots of the induced subsystem lying in an ambient subset. -/
def pullRoots (U : Set D.I) : Set F.H.I := {j | (F.index j).val ∈ U}

/-- View roots of the induced system as ambient roots. -/
def pushRoots (U : Set F.H.I) : Set D.I := (fun i => (F.index i).val) '' U

theorem push_pull (U : Set D.I) : F.pushRoots (F.pullRoots U) = R.val ∩ U := by
  ext i
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨(F.index j).property, hj⟩
  · rintro ⟨hi, hu⟩
    obtain ⟨j, hj⟩ := F.index.surjective ⟨i, hi⟩
    exact ⟨j, show (F.index j).val ∈ U by rwa [hj], congrArg Subtype.val hj⟩

theorem push_base : F.pushRoots F.T = S := by
  have ht : F.T = F.pullRoots S := Set.ext F.roots
  rw [ht, F.push_pull, Set.inter_eq_self_of_subset_right R.property]

theorem pull_cut {U : Set D.I} (hu : InvariantCut ρ U) : InvariantCut F.η (F.pullRoots U) := by
  obtain ⟨z, hz, h⟩ := hu
  refine ⟨z.comp F.restrict.e.toLinearMap, fun g x => ?_, fun i => ?_⟩
  · change z (F.restrict.e ((F.η g).weightEquiv x)) = z (F.restrict.e x)
    rw [F.action, hz]
  · change (F.index i).val ∈ U ↔ z (F.restrict.e (F.H.datum.root i)) = 0
    rw [F.root, h]

/-- The chamber and base cut restrict even to an induced system in a proper Levi. -/
theorem directions {E : RootInduction ρ σ S M} (h : InvariantCut σ M) (hc : E.HasChamber)
    (hr : R.val ∩ M = S) : LeviDirections F.η F.T := by
  obtain ⟨z, hz, hm⟩ := h
  obtain ⟨y, hy, hs⟩ := hc
  refine ⟨?_, (D.datum.flip.toLinearMap y).comp F.restrict.e.toLinearMap, ?_, ?_⟩
  · have ht : F.T = F.pullRoots M := by
      ext j
      exact (F.roots j).trans ((Set.ext_iff.mp hr _).symm.trans
        (and_iff_right (F.index j).property))
    rw [ht]
    exact F.pull_cut ⟨z, E.fixed_cut z hz hm, hm⟩
  · intro g x
    change D.datum.toLinearMap (F.restrict.e ((F.η g).weightEquiv x)) y =
      D.datum.toLinearMap (F.restrict.e x) y
    rw [F.action, RootPairing.Equiv.toLinearMap_weightEquiv, hy]
  · intro j hj
    change D.datum.toLinearMap (F.restrict.e (F.H.datum.root j)) y ≠ 0
    rw [F.root]
    exact hs _ ((F.roots j).mp hj)

private theorem intertwine {a : D.X ≃ₗ[ℤ] D.X} {b : F.H.X ≃ₗ[ℤ] F.H.X}
    (h : ∀ x, a (F.restrict.e x) = F.restrict.e (b x)) (x : F.H.XQ) :
    a.baseChange ℤ ℚ _ _ (F.restrict.e.baseChange ℤ ℚ _ _ x) =
      F.restrict.e.baseChange ℤ ℚ _ _ (b.baseChange ℤ ℚ _ _ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul r x =>
    change TensorProduct.tmul ℤ r (a (F.restrict.e x)) = TensorProduct.tmul ℤ r (F.restrict.e (b x))
    rw [h]
  | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable (e : V ≃ₗ[ℝ] RealCocharacters D)

theorem frame_root (v : V) (i : F.H.I) :
    F.frame e v (ratMap F.H.X (F.H.datum.root i)) =
      e v (ratMap D.X (D.datum.root (F.index i))) := by
  change e v (ratMap D.X (F.restrict.e (F.H.datum.root i))) = _
  rw [F.root]

/-- With the frame pulled back on characters, the fixed flat only depends on
which ambient roots are imposed. -/
theorem flat_push (U : Set F.H.I) :
    fixedFlat (F.frame e) F.η U = fixedFlat e ρ (F.pushRoots U) := by
  let f := F.restrict.e.baseChange ℤ ℚ _ _
  have h (g : Γ) := F.intertwine (a := (ρ g).weightEquiv) (b := (F.η g).weightEquiv)
    (fun x => (F.action g x).symm)
  ext v
  constructor
  · intro hv
    constructor
    · rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact (F.frame_root e v j).symm.trans (hv.1 _ ⟨j, hj, rfl⟩)
    · intro g x
      obtain ⟨y, rfl⟩ := f.surjective x
      unfold f
      rw [h]
      exact hv.2 g y
  · intro hv
    constructor
    · rintro _ ⟨j, hj, rfl⟩
      exact (F.frame_root e v j).trans (hv.1 _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩)
    · intro g x
      change e v (f ((F.η g).weightEquiv.baseChange ℤ ℚ _ _ x)) = e v (f x)
      unfold f
      rw [← h, hv.2]

theorem flat_pull (U : Set D.I) :
    fixedFlat (F.frame e) F.η (F.pullRoots U) = fixedFlat e ρ (R.val ∩ U) := by
  rw [F.flat_push, F.push_pull]

variable {e}

/-- The common metric is invariant for any subsystem with the induced coordinates. -/
theorem invariant (he : InvariantFrame ρ e) : InvariantFrame F.η (F.frame e) := by
  let f := F.restrict.e
  have transport (a : D.X ≃ₗ[ℤ] D.X) (b : F.H.X ≃ₗ[ℤ] F.H.X)
      (hab : ∀ x, a (f x) = f (b x)) (v : V) :
      e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) =
      (F.frame e).symm (LinearEquiv.congrLeft ℝ ℝ (b.baseChange ℤ ℚ _ _) (F.frame e v)) := by
    let p := f.baseChange ℤ ℚ _ _
    dsimp only [frame, LinearEquiv.symm_trans_apply]
    apply congrArg e.symm
    apply (LinearEquiv.congrLeft ℝ ℝ p.symm).injective
    rw [LinearEquiv.apply_symm_apply]
    apply LinearMap.ext
    intro x
    change e v ((a.baseChange ℤ ℚ _ _).symm (p x)) =
      e v (p ((b.baseChange ℤ ℚ _ _).symm x))
    apply congrArg (e v)
    unfold p f
    rw [LinearEquiv.symm_apply_eq, F.intertwine hab, LinearEquiv.apply_symm_apply]
  have partner (b : F.H.X ≃ₗ[ℤ] F.H.X) (hb : b ∈ leviWeyl F.H Set.univ) :
      ∃ a ∈ leviWeyl D Set.univ, ∀ x, a (f x) = f (b x) := by
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨j, _, rfl⟩ := hb
      refine ⟨D.datum.reflection (F.index j),
        Subgroup.subset_closure ⟨_, Set.mem_univ _, rfl⟩, fun x => ?_⟩
      rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul]
      unfold f
      rw [F.root]
      exact congrArg (fun n : ℤ => F.restrict.e x - n • D.datum.root (F.index j))
        (F.pairing j x).symm
    | one => exact ⟨1, one_mem _, fun _ => rfl⟩
    | mul b c _ _ hb hc =>
      obtain ⟨a, ha, ab⟩ := hb
      obtain ⟨d, hd, dc⟩ := hc
      exact ⟨a * d, mul_mem ha hd, fun x => by
        rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, dc, ab]⟩
    | inv b _ hb =>
      obtain ⟨a, ha, ab⟩ := hb
      refine ⟨a⁻¹, inv_mem ha, fun x => ?_⟩
      rw [LinearEquiv.coe_inv, LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq,
        ab, LinearEquiv.apply_symm_apply]
  constructor
  · intro b hb v
    obtain ⟨a, ha, hab⟩ := partner b hb
    rw [← transport a b hab, he.weyl a ha]
  · intro g v
    rw [← transport (ρ g).weightEquiv _ (fun x => (F.action g x).symm), he.galois]

end Langlands.Endoscopy.Weighted.InducedDatum
