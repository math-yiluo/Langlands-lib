import Langlands.Representation.CuspidalInduction.Naturality

/-! The single-point case. No roots or adjacent chambers are needed. -/
noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
universe u v w
variable {G : Type u} [Group G] {X : Type v} [MulAction G X]
  {V : Type w} [AddCommGroup V] [Module κ V] {π : Representation κ G V}

theorem irreducible_nontrivial (hi : π.IsIrreducible) : Nontrivial V := by
  by_contra! h
  let _ : π.IsIrreducible := hi
  have ne : (⊤ : Subrepresentation π) ≠ ⊥ := top_ne_bot
  apply ne
  apply Subrepresentation.ext
  change (⊤ : Submodule κ V) = ⊥
  exact (Submodule.eq_bot_iff _).mpr fun v _ => Subsingleton.elim _ _

theorem fixed_all_of_normal (hi : π.IsIrreducible)
    {H : Subgroup G} (h : ∀ g : G, H.map (MulAut.conj g).toMonoidHom = H)
    (hv : Occurs π H) : fixedVectors π H = ⊤ := by
  let S : Subrepresentation π :=
    { toSubmodule := fixedVectors π H
      apply_mem_toSubmodule := by
        intro g v hfix k
        have hk : g⁻¹ * k.val * g ∈ H := by
          have he : MulAut.conj g⁻¹ k.val ∈ H.map (MulAut.conj g⁻¹).toMonoidHom :=
            ⟨k.val,k.property,rfl⟩
          rw [h] at he
          simpa only [MulAut.conj_apply,inv_inv] using he
        have he : π (g⁻¹ * k.val * g) v = v := hfix ⟨_,hk⟩
        change π k.val (π g v) = π g v
        have hh := congrArg (π g) he
        rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, mul_inv_cancel_left,
          map_mul, Module.End.mul_apply] at hh
        exact hh }
  let _ : π.IsIrreducible := hi
  rcases eq_bot_or_eq_top S with h0 | h1
  · obtain ⟨v,hn,hv⟩ := hv
    change v ∈ S.toSubmodule at hv
    rw [h0] at hv
    exact (hn ((Submodule.mem_bot κ).mp hv)).elim
  · exact congrArg Subrepresentation.toSubmodule h1

/-- A right plateau of the weak family controls the strict family locally. -/
theorem strict_nearby {J L : ℝ≥0 → Subgroup G}
    (mem : ∀ (r : ℝ≥0) g, g ∈ L r ↔ ∃ s > r, g ∈ J s)
    (plateau : ∀ r, ∃ t > r, ∀ s, r < s → s ≤ t → J s = L r)
    (r : ℝ≥0) : ∀ᶠ s in 𝓝 r, L r ≤ L s := by
  obtain ⟨t,ht,h⟩ := plateau r
  filter_upwards [gt_mem_nhds ht] with s hs
  intro g hg
  exact (mem s g).mpr ⟨t,hs,by rwa [h t ht le_rfl]⟩

variable [TopologicalSpace G] [IsTopologicalGroup G] [Subsingleton X]

theorem single_point_choice (x : X)
    {K : X → ℝ≥0 → Subgroup G}
    (equiv : ∀ (g : G) (y : X) (s : ℝ≥0),
      K (g • y) s = (K y s).map (MulAut.conj g).toMonoidHom)
    (basis : (𝓝 (1 : G)).HasBasis (fun _ : ℝ≥0 => True) (fun s => (K x s : Set G)))
    (near : ∀ r, ∀ᶠ s in 𝓝 r, K x r ≤ K x s)
    (C : SmoothRep.{uk,u,w} κ G → Prop)
    (hi : ∀ A, C A → A.IsIrreducible)
    (adm : ∀ A, C A → ∀ y s, FiniteDimensional κ (fixedVectors A.representation (K y s))) :
    NaturalChoice K C := by
  have minimum (A : SmoothRep.{uk,u,w} κ G) (h : C A) :
      IsLeast (depths A.representation K) (depth A.representation K) := by
    let _ : Nontrivial A := irreducible_nontrivial (hi A h)
    refine depth_attained (fun _ : Unit => x)
      (fun y => ⟨1,(),Subsingleton.elim _ _⟩) equiv ?_
      (nonempty_depths A.isSmooth x basis)
    exact fun p => (continuous_snd.tendsto p).eventually (near p.2)
  refine naturalChoice_of_projectors C (fun A _ _ => LinearMap.id) hi ?_ minimum ?_ ?_ ?_
    (fun A h y => adm A h y _) (fun _ _ _ _ _ _ _ => rfl)
  · exact fun A h => ⟨fun _ _ _ => rfl,fun _ _ => rfl,
      fun y z h => (h (Subsingleton.elim y z)).elim⟩
  · intro A h
    let _ : Nontrivial A := irreducible_nontrivial (hi A h)
    obtain ⟨v,hv⟩ := exists_ne (0 : A)
    exact ⟨x,fun e => hv (congrArg (fun f : Module.End κ A => f v) e)⟩
  · intro y
    have e : MulAction.stabilizer G y = ⊤ :=
      (Subgroup.eq_top_iff' _).mpr fun g => MulAction.mem_stabilizer_iff.mpr (Subsingleton.elim _ _)
    rw [e]
    exact isOpen_univ
  · intro A h y
    obtain ⟨z,hz⟩ := (minimum A h).1
    have e : z = y := Subsingleton.elim _ _
    subst z
    rw [fixed_all_of_normal (hi A h) (fun g => by
      rw [← equiv,show g • y = y from Subsingleton.elim _ _]) hz]
    exact le_top

end CuspidalInduction
