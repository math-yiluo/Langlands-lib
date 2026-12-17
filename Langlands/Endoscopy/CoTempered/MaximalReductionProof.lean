import Langlands.Endoscopy.CoTempered.MaximalReduction

/-! # Reduction of the scalar intertwining relation by successive cuts -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet
open scoped TensorProduct

universe u v w i g r o k n a

variable {B : Blocks.{u,v,w}} {S M T : Level.{u,v,w,i,g,r,o,a} B} {t : ℕ}

namespace Presentation
variable {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t} {j : D.data.Occ}

theorem acts_one (D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T t) (j : D.data.Occ) :
    D.Acts j 1 := by
  intro v
  rw [map_one, Module.End.one_apply, D.s_one, AddChar.map_zero_eq_one, one_smul]

theorem Acts.mul {x y : D.N} (hx : D.Acts j x) (hy : D.Acts j y) : D.Acts j (x * y) := by
  intro v
  rw [map_mul, Module.End.mul_apply, hy v, map_smul, hx v, smul_smul, D.s_mul,
    AddChar.map_add_eq_mul, mul_comm]

theorem Acts.inv {x : D.N} (hx : D.Acts j x) : D.Acts j x⁻¹ := by
  intro v
  have h : D.character j (D.s x⁻¹) • D.op (D.source j) x (D.embed j v) = D.embed j v := by
    rw [hx v, smul_smul, ← AddChar.map_add_eq_mul, ← D.s_mul, inv_mul_cancel, D.s_one,
      AddChar.map_zero_eq_one, one_smul]
  have h' := congrArg (D.op (D.source j) x⁻¹) h
  rw [map_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] at h'
  exact h'.symm

set_option maxHeartbeats 900000 in
/-- The residual extension cancels the inverse action even on the outer coset. -/
theorem Residual.acts (A : D.Residual) (rest : D.Restriction) (j : D.data.Occ)
    (b : S.param.family.Full) : D.Acts j (D.res b) := by
  intro v
  rw [D.s_res, rest j b]
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change (D.op (S.packet.label j.1) (D.res b) (D.embed j v)).1.1 g =
    S.packet.pairing j.1 b • (D.embed j v).1.1 g
  rw [D.apply_op, A.standard j.1, A.extend j.1, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply]

set_option maxHeartbeats 900000 in
/-- A permutation acts trivially after descent to the merged general linear group. -/
theorem Permutations.acts (P : D.Permutations) (h : P.Normalized) (j : D.data.Occ)
    (σ : {σ : Equiv.Perm (Fin t) // ∀ i, D.block (σ i) = D.block i}) :
    D.Acts j (D.perm σ) := by
  intro v
  rw [D.s_perm, AddChar.map_zero_eq_one, one_smul]
  apply P.faithful j.1
  funext g
  rw [P.descend, h σ, TensorProduct.map_id, LinearMap.id_apply]

/-- Pass from the three kinds of generators to arbitrary normalizer components. -/
theorem of_generators (gen : D.Generated) (res : D.Residual) (rest : D.Restriction)
    (perm : ∀ j σ, D.Acts j (D.perm σ)) (refl : ∀ j i, D.Acts j (D.refl i)) :
    D.ScalarLIR := by
  intro j x
  have hx : x ∈ Subgroup.closure (Set.range D.res ∪ Set.range D.perm ∪ Set.range D.refl) := by
    rw [gen]
    exact Subgroup.mem_top x
  induction hx using Subgroup.closure_induction with
  | mem x h =>
    rcases h with ((⟨b,rfl⟩ | ⟨σ,rfl⟩) | ⟨i,rfl⟩)
    · exact res.acts rest j b
    · exact perm j σ
    · exact refl j i
  | one => exact D.acts_one j
  | mul _ _ _ _ h h' => exact h.mul h'
  | inv _ _ h => exact h.inv

end Presentation

namespace Stages
variable {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T (t+1)}
  {I : Presentation.{u,v,w,i,g,r,o,k,n,a} S M t}
  {O : Presentation.{u,v,w,i,g,r,o,k,n,a} M T 1} (A : Stages D I O)

include A

/-- A retained block contributes its old component included into the new one. -/
theorem inner_component (i : Fin t) :
    D.s (D.refl i.castSucc) = O.inc.inclusion (I.s (I.refl i)) := by
  by_cases h : B.C.goodType M.param.group (I.block i)
  · have h' := (O.parity _).mp h
    rw [A.keep i] at h'
    obtain ⟨b, hb, hs⟩ := I.s_good i h
    obtain ⟨c, hc, ht⟩ := D.s_good i.castSucc h'
    rw [hs, ht, O.inc.inclusion_gen]
    apply T.param.family.gen_eq
    change T.param.block c = T.param.block (O.retain b)
    rw [O.retains, hb, hc, A.keep]
  · have h' := mt (O.parity _).mpr h
    rw [A.keep i] at h'
    rw [I.s_bad i h, D.s_bad _ h', map_zero]

/-- The new block gives the same component as for its one-block presentation. -/
theorem last_component : D.s (D.refl (Fin.last t)) = O.s (O.refl 0) := by
  by_cases h : B.C.goodType T.param.group (O.block 0)
  · obtain ⟨b, hb, hs⟩ := O.s_good 0 h
    rw [A.last] at h
    obtain ⟨c, hc, ht⟩ := D.s_good (Fin.last t) h
    rw [hs, ht]
    apply T.param.family.gen_eq
    change T.param.block c = T.param.block b
    rw [hb, hc, A.last]
  · rw [O.s_bad 0 h, D.s_bad _ (by rwa [← A.last])]

/-- Restricting at the intermediate occurrence computes the desired scalar. -/
theorem inner_pairing {j : D.data.Occ} (p : Path D I O j) (i : Fin t) :
    D.character j (D.s (D.refl i.castSucc)) = I.character p.first (I.s (I.refl i)) := by
  rw [A.inner_component]
  unfold Presentation.character
  rw [← p.endpoint]
  exact A.restrict p.second _

omit A in
/-- Tensoring preserves a scalar equation on the image of an inclusion. -/
private theorem tensor_scalar {U V X : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (R : Module.End ℂ X) (e : V →ₗ[ℂ] X) (c : ℂ) (h : ∀ v, R (e v) = c • e v)
    (w : U ⊗[ℂ] V) : TensorProduct.map LinearMap.id R (TensorProduct.map LinearMap.id e w) =
      c • TensorProduct.map LinearMap.id e w := by
  have he : R.comp e = c • e := LinearMap.ext h
  rw [TensorProduct.map_map, LinearMap.id_comp, he, TensorProduct.map_smul_right,
    LinearMap.smul_apply]

omit A in
/-- Detect a scalar through a faithful model by checking the tensor equation at
each argument of the function. -/
private theorem scalar_of_view {G U V X Y : Type*} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (view : Y →ₗ[ℂ] (G → U ⊗[ℂ] X))
    (hv : Function.Injective view) (R : Module.End ℂ X) (e : V →ₗ[ℂ] X)
    {x y : Y} {c d : ℂ} (hc : c = d) (h : ∀ v, R (e v) = d • e v)
    (desc : ∀ g, view y g = TensorProduct.map LinearMap.id R (view x g))
    (f : G → U ⊗[ℂ] V) (val : ∀ g, view x g = TensorProduct.map LinearMap.id e (f g)) :
    y = c • x := by
  apply hv
  rw [map_smul, hc]
  funext g
  rw [Pi.smul_apply, desc, val]
  exact tensor_scalar R e d h _

set_option maxHeartbeats 3500000 in
/-- For a retained reflection the scalar extends to the entire outer induction
of the selected intermediate summand. -/
theorem inner_on_induction (ih : I.ScalarLIR) (j : D.data.Occ) (i : Fin t)
    (f : (O.ind (O.source (A.through j).path.second)).Sec) :
    D.op (D.source j) (D.refl i.castSucc) ((A.through j).incl f) =
      D.character j (D.s (D.refl i.castSucc)) • (A.through j).incl f := by
  exact scalar_of_view (A.view j.1) (A.faithful j.1)
    (I.op (D.source j) (I.refl i)) (I.embed (A.through j).path.first).toLinearMap
    (A.inner_pairing (A.through j).path i) (ih (A.through j).path.first (I.refl i))
    (A.descend j.1 i ((A.through j).incl f)) (fun g => (A.through j).value (f.1.1 g))
    ((A.through j).values f)

set_option maxHeartbeats 900000 in
/-- Restrict the preceding identity to the given final summand. -/
theorem acts_inner (ih : I.ScalarLIR) (j : D.data.Occ) (i : Fin t) :
    D.Acts j (D.refl i.castSucc) := by
  intro v
  obtain ⟨w, hw⟩ := (A.through j).factors v
  rw [hw]
  exact A.inner_on_induction ih j i _

set_option maxHeartbeats 3500000 in
/-- For the last reflection descend first, then use the maximal equation
on the final summand inside that outer induction. -/
theorem acts_last (maximal : O.ScalarLIR) (j : D.data.Occ) :
    D.Acts j (D.refl (Fin.last t)) := by
  intro v
  obtain ⟨w, hw⟩ := (A.through j).factors v
  rw [hw, (A.through j).last, maximal (A.through j).path.second (O.refl 0) w,
    map_smul, A.last_component]
  unfold Presentation.character
  rw [← (A.through j).path.endpoint]

/-- Separate the last index from all previous ones. -/
theorem acts_reflection (ih : I.ScalarLIR) (maximal : O.ScalarLIR) (j : D.data.Occ)
    (i : Fin (t+1)) : D.Acts j (D.refl i) := by
  exact Fin.lastCases (A.acts_last maximal j) (A.acts_inner ih j) i

end Stages

/-- The end occurrence specifies the intermediate path uniquely. -/
theorem Path.unique {D : Presentation.{u,v,w,i,g,r,o,k,n,a} S T (t+1)}
    {I : Presentation.{u,v,w,i,g,r,o,k,n,a} S M t}
    {O : Presentation.{u,v,w,i,g,r,o,k,n,a} M T 1} {j : D.data.Occ}
    (p q : Path D I O j) : p = q := by
  rcases p with ⟨i, l, h⟩
  rcases q with ⟨i', l', h'⟩
  obtain ⟨hm, hl⟩ := Sigma.mk.inj (O.data.matchOcc.injective (h.trans h'.symm))
  have hi := eq_of_heq (Sigma.mk.inj (I.data.matchOcc.injective hm)).2
  subst i'
  cases eq_of_heq hl
  rfl

/-- Induction on the number of GL blocks, removing the outermost one at each cut. -/
theorem maximalReduction : MaximalReductionStatement.{u,v,w,i,g,r,o,k,n,a} := by
  intro B S T t D A
  induction A with
  | empty D gen res rest trivial =>
    intro _ _
    refine Presentation.of_generators gen res rest ?_ (fun _ i => Fin.elim0 i)
    intro j σ
    rw [trivial σ]
    exact D.acts_one j
  | single D =>
    intro _ maximal
    exact maximal
  | more D I O gen res rest perms stages inner ih =>
    intro gl maximal
    change perms.Normalized ∧ inner.GLNormalization at gl
    change O.ScalarLIR ∧ inner.MaximalLIR at maximal
    exact Presentation.of_generators gen res rest (perms.acts gl.1)
      (stages.acts_reflection (ih gl.2 maximal.2) maximal.1)

end Langlands.Endoscopy.CoTempered
