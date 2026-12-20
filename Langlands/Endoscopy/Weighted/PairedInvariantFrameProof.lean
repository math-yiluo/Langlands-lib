import Langlands.Endoscopy.Weighted.PairedInvariantFrame
import Langlands.Endoscopy.Weighted.RegularParameterProof
import Langlands.Endoscopy.Weighted.ToralCentralizersProof

/-! # Construction and transport of invariant Euclidean frames -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- In a finite family of coordinates indexed by character automorphisms,
left translations that preserve the family act isometrically. -/
private theorem frame_of_finite_set (e : V ≃ₗ[ℝ] RealCocharacters D)
    (S : Set (D.X ≃ₗ[ℤ] D.X)) (hS : S.Finite) (h1 : 1 ∈ S) :
    ∃ d : V ≃ₗ[ℝ] RealCocharacters D, ∀ a : D.X ≃ₗ[ℤ] D.X,
      (∀ s ∈ S, a⁻¹ * s ∈ S) → ∀ v : V,
      ‖d.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (d v))‖ = ‖v‖ := by
  classical
  let := hS.fintype
  let L : RealCocharacters D →ₗ[ℝ] PiLp 2 (fun _ : S => V) :=
    (WithLp.linearEquiv 2 ℝ (S → V)).symm.toLinearMap.comp (LinearMap.pi fun s : S =>
      ((LinearEquiv.congrLeft ℝ ℝ (s.val.baseChange ℤ ℚ _ _).symm).trans e.symm).toLinearMap)
  have hL : Function.Injective L := by
    intro x y h
    have hh := congrArg (fun z : PiLp 2 (fun _ : S => V) => z.ofLp ⟨1, h1⟩) h
    exact (LinearEquiv.congrLeft ℝ ℝ ((1 : D.X ≃ₗ[ℤ] D.X).baseChange ℤ ℚ _ _).symm).injective
      (e.symm.injective hh)
  let t := LinearEquiv.ofInjective L hL
  let b := (stdOrthonormalBasis ℝ L.range).reindex (finCongr (e.trans t).finrank_eq.symm)
  let j := (stdOrthonormalBasis ℝ V).repr.trans b.repr.symm
  let d := j.toLinearEquiv.trans t.symm
  have hn (x : RealCocharacters D) : ‖d.symm x‖ = ‖L x‖ := by
    change ‖j.symm (t x)‖ = _
    rw [j.symm.norm_map]
    rfl
  refine ⟨d, fun a ha v => ?_⟩
  let f : S → S := fun s => ⟨a⁻¹ * s.val, ha s.val s.property⟩
  have hf : Function.Injective f := by
    intro s u h
    exact Subtype.ext (mul_left_cancel (congrArg Subtype.val h : a⁻¹ * s.val = a⁻¹ * u.val))
  rw [hn, ← show ‖L (d v)‖ = ‖v‖ by rw [← hn, d.symm_apply_apply]]
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply congrArg Real.sqrt
  apply Fintype.sum_equiv (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf))
  intro s
  have hcoord : (L (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (d v))).ofLp s =
      (L (d v)).ofLp (f s) := by
    change e.symm (LinearEquiv.congrLeft ℝ ℝ (s.val.baseChange ℤ ℚ _ _).symm
      (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (d v))) =
      e.symm (LinearEquiv.congrLeft ℝ ℝ ((f s).val.baseChange ℤ ℚ _ _).symm (d v))
    apply congrArg e.symm
    apply LinearMap.ext
    intro x
    change d v ((a.baseChange ℤ ℚ _ _).symm (s.val.baseChange ℤ ℚ _ _ x)) =
      d v ((a⁻¹ * s.val).baseChange ℤ ℚ _ _ x)
    rw [LinearEquiv.baseChange_mul, LinearEquiv.baseChange_inv, LinearEquiv.mul_apply]
    rfl
  exact congrArg (fun z : V => ‖z‖ ^ 2) hcoord

/-- A frame for the given dimension can be replaced by one invariant under
both the full Weyl group and the finite splitting action. -/
theorem exists_invariantFrame (σ : Γ →* D.datum.Aut) (e : V ≃ₗ[ℝ] RealCocharacters D) :
    ∃ d : V ≃ₗ[ℝ] RealCocharacters D, InvariantFrame σ d := by
  let r := (RootPairing.Equiv.weightHom D.datum).comp σ
  let W := leviWeyl D Set.univ
  let p : W × Γ → (D.X ≃ₗ[ℤ] D.X) := fun z => z.1.val * r z.2
  have h1 : 1 ∈ Set.range p := ⟨(1, 1), by simp [p]⟩
  obtain ⟨d, hd⟩ := frame_of_finite_set e (Set.range p) (Set.finite_range p) h1
  refine ⟨d, ⟨fun w hw => hd w ?_, fun g => hd (r g) ?_⟩⟩
  · rintro _ ⟨⟨u, g⟩, rfl⟩
    exact ⟨(⟨w⁻¹ * u.val, W.mul_mem (W.inv_mem hw) u.property⟩, g), mul_assoc _ _ _⟩
  · rintro _ ⟨⟨u, k⟩, rfl⟩
    have h : r g⁻¹ * u.val * (r g⁻¹)⁻¹ ∈ W :=
      conj_mem_leviWeyl (σ g⁻¹) (Set.image_univ_of_surjective (σ g⁻¹).indexEquiv.surjective)
        u.property
    refine ⟨(⟨_, h⟩, g⁻¹ * k), ?_⟩
    change r g⁻¹ * u.val * (r g⁻¹)⁻¹ * r (g⁻¹ * k) = (r g)⁻¹ * (u.val * r k)
    rw [map_mul, mul_assoc _ (r g⁻¹)⁻¹, inv_mul_cancel_left, map_inv, mul_assoc]

variable {A B : BasedDatum} {ψ : Isogeny A B}

omit [FiniteDimensional ℝ V] in
private theorem frame_conjugate (e : V ≃ₗ[ℝ] RealCocharacters A) (p : B.XQ ≃ₗ[ℚ] A.XQ)
    {a : A.X ≃ₗ[ℤ] A.X} {b : B.X ≃ₗ[ℤ] B.X}
    (h : ∀ x, a.baseChange ℤ ℚ _ _ (p x) = p (b.baseChange ℤ ℚ _ _ x))
    (v : V) :
    let d := e.trans (LinearEquiv.congrLeft ℝ ℝ p.symm)
    e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) =
      d.symm (LinearEquiv.congrLeft ℝ ℝ (b.baseChange ℤ ℚ _ _) (d v)) := by
  dsimp only [LinearEquiv.symm_trans_apply]
  apply congrArg e.symm
  apply (LinearEquiv.congrLeft ℝ ℝ p.symm).injective
  rw [LinearEquiv.apply_symm_apply]
  apply LinearMap.ext
  intro x
  change e v ((a.baseChange ℤ ℚ _ _).symm (p x)) =
    e v (p ((b.baseChange ℤ ℚ _ _).symm x))
  apply congrArg (e v)
  rw [LinearEquiv.symm_apply_eq, h, LinearEquiv.apply_symm_apply]

omit [Finite Γ] in
private theorem univ_levi (σ : Γ →* D.datum.Aut) : IsLevi D σ Set.univ :=
  ⟨⟨0, by ext; simp⟩, fun g => Set.image_univ_of_surjective (σ g).indexEquiv.surjective⟩

omit [FiniteDimensional ℝ V] in
/-- The same frame invariant on the first side is invariant after transport,
and conversely. Both implications use the full Weyl groups. -/
theorem invariantFrame_realPush_iff (ρ : CommonAction ψ Γ)
    (e : V ≃ₗ[ℝ] RealCocharacters A) :
    InvariantFrame ρ.first e ↔ InvariantFrame ρ.second (e.trans (realPush ψ)) := by
  let M : LeviPair ρ := ⟨Set.univ, Set.univ, univ_levi ρ.first, univ_levi ρ.second,
    ψ.roots, ψ.coroots⟩
  constructor
  · intro he
    constructor
    · intro b hb v
      obtain ⟨a, ha, hab⟩ := leviPartnerLeft M b hb
      exact (congrArg norm (frame_conjugate e ψ.pull hab v)).symm.trans (he.weyl a ha v)
    · intro g v
      exact (congrArg norm (frame_conjugate e ψ.pull (ρ.compat g).2.2.1 v)).symm.trans
        (he.galois g v)
  · intro hd
    constructor
    · intro a ha v
      obtain ⟨b, hb, hab⟩ := leviPartnerRight M a ha
      exact (congrArg norm (frame_conjugate e ψ.pull hab v)).trans (hd.weyl b hb v)
    · intro g v
      exact (congrArg norm (frame_conjugate e ψ.pull (ρ.compat g).2.2.1 v)).trans
        (hd.galois g v)

theorem pairedInvariantFrame.{v} {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) :
    PairedInvariantFrameStatement.{v} ρ := by
  obtain ⟨e, he⟩ := exists_invariantFrame ρ.first (realFrame A)
  exact ⟨⟨e, he, (invariantFrame_realPush_iff ρ e).mp he⟩,
    fun {_} _ _ _ d => invariantFrame_realPush_iff ρ d⟩

section Induction

omit [FiniteDimensional ℝ V] [Finite Γ]
variable {ρ σ : Γ →* D.datum.Aut} {S M : Set D.I} {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- The Levi Weyl twist defining the common torus action of an endoscopic
induction preserves the same norm. -/
theorem InvariantFrame.twist (he : InvariantFrame σ e) (E : RootInduction ρ σ S M) :
    InvariantFrame ρ e := by
  refine ⟨he.weyl, fun g v => ?_⟩
  let a := (ρ g).weightEquiv
  let b := (σ g).weightEquiv
  let w := a * b⁻¹
  let T (u : D.X ≃ₗ[ℤ] D.X) := LinearEquiv.congrLeft ℝ ℝ (u.baseChange ℤ ℚ _ _)
  have hc : T a (e v) = T w (T b (e v)) := by
    have hm : T (w * b) (e v) = T w (T b (e v)) := by
      unfold T
      rw [LinearEquiv.baseChange_mul]
      rfl
    rwa [show w * b = a from inv_mul_cancel_right a b] at hm
  have h := he.weyl w (leviWeyl_le M (E.weight_twist g)) (e.symm (T b (e v)))
  rw [e.apply_symm_apply] at h
  change ‖e.symm (T a (e v))‖ = _
  rw [hc]
  exact h.trans (he.galois g v)

/-- If a frame is invariant for the original action, the frame of each row
of an induced diagram, transported along the character isomorphism of the
row, is invariant for the Weyl group and the finite action of the row. -/
theorem InvariantFrame.induced (he : InvariantFrame σ e) (E : RootInduction ρ σ S M)
    (C : InducedDiagram E) (i : E.Row) : InvariantFrame (C i).η ((C i).frame e) := by
  let H := C i
  let f := H.restrict.e
  have h (a : D.X ≃ₗ[ℤ] D.X) (b : H.H.X ≃ₗ[ℤ] H.H.X)
      (hab : ∀ x, a (f x) = f (b x)) (v : V) :
      e.symm (LinearEquiv.congrLeft ℝ ℝ (a.baseChange ℤ ℚ _ _) (e v)) =
      (H.frame e).symm (LinearEquiv.congrLeft ℝ ℝ (b.baseChange ℤ ℚ _ _) (H.frame e v)) := by
    refine frame_conjugate (B := H.H) e (f.baseChange ℤ ℚ _ _) ?_ v
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul r x =>
      change TensorProduct.tmul ℤ r (a (f x)) = TensorProduct.tmul ℤ r (f (b x))
      rw [hab]
    | add _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  have partner (b : H.H.X ≃ₗ[ℤ] H.H.X) (hb : b ∈ leviWeyl H.H Set.univ) :
      ∃ a ∈ leviWeyl D Set.univ, ∀ x, a (f x) = f (b x) := by
    induction hb using Subgroup.closure_induction with
    | mem b hb =>
      obtain ⟨j, _, rfl⟩ := hb
      refine ⟨D.datum.reflection (H.index j),
        Subgroup.subset_closure ⟨_, Set.mem_univ _, rfl⟩, fun x => ?_⟩
      rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul]
      unfold f
      rw [H.root]
      exact congrArg (fun n : ℤ => H.restrict.e x - n • D.datum.root (H.index j))
        (H.pairing j x).symm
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
    exact (congrArg norm (h a b hab v)).symm.trans (he.weyl a ha v)
  · intro g v
    exact (congrArg norm (h _ _ (fun x => (H.action g x).symm) v)).symm.trans
      ((he.twist E).galois g v)

end Induction

end Langlands.Endoscopy.Weighted
