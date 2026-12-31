import Langlands.Endoscopy.TwistedTransferFactor.ZPairGlobalSplitting
import Langlands.Endoscopy.TwistedTransferFactor.ZPairMatrixProof
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # The subgroup with prescribed conjugation and the descended centre action -/

noncomputable section
open Topology CategoryTheory AlgebraicGeometry

namespace Langlands.Endoscopy.TwistedTransferFactor.ZPair

open Parameter Generic Data Langlands.GroupScheme CentreLattice TransferFactor

set_option autoImplicit false
attribute [local instance] pointsTopology

variable {W : Type} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : EndoscopicDatum L a}
  {J : MatrixLGroup W} {F E : Type} [Field F] [Field E] [Algebra F E]
  {H : GroupScheme (Spec (CommRingCat.of F))} {z : ZExtension H} (d : DualRealization D E z J)
  {Γ : Type} [Group Γ] {σ : W →* Γ}

private theorem conjugateExists (x : D.group) (h : (source D).ker) :
    ∃ k : (source D).ker, x * h.val = k.val * x := by
  have hh : source D h.val = 1 := h.property
  refine ⟨⟨x * h.val * x⁻¹, ?_⟩, ?_⟩
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hh, mul_one, mul_inv_cancel]
  · change x * h.val = x * h.val * x⁻¹ * x
    rw [mul_assoc, inv_mul_cancel, mul_one]

/-- All lifts inducing the action prescribed by the target section. -/
def pinningSubgroup : Subgroup D.group where
  carrier := {x | ∀ h k : (source D).ker, x * h.val = k.val * x →
    d.s (source D x) * d.i h = d.i k * d.s (source D x)}
  one_mem' := by
    intro h k e
    rw [one_mul, mul_one] at e
    have eh : h = k := Subtype.ext e
    rw [map_one, map_one, one_mul, mul_one, eh]
  mul_mem' := by
    intro x y hx hy h k e
    obtain ⟨t, ht⟩ := conjugateExists y h
    have e' : x * t.val = k.val * x := by
      apply mul_right_cancel (b := y)
      rw [mul_assoc, ← ht, ← mul_assoc, e, mul_assoc]
    rw [map_mul, map_mul, mul_assoc, hy h t ht, ← mul_assoc, hx t k e', mul_assoc]
  inv_mem' := by
    intro x hx h k e
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq] at e
    rw [map_inv, map_inv, inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
    exact (hx k h e.symm).symm

theorem pinningSubgroup_preserves : PreservesPinning d (pinningSubgroup d) := fun x => x.property

omit [TopologicalSpace W] in
/-- A lift with identity matrix commutes with the dual kernel. -/
private theorem identityMatrixCommutes {G : Type} [Group G] {B : Subgroup (G × W)}
    (u v : B) (hu : u.val.1 = 1) (hv : v.val.2 = 1) :
    u * v = v * u := by
  apply Subtype.ext
  apply Prod.ext
  · change u.val.1 * v.val.1 = v.val.1 * u.val.1
    rw [hu, one_mul, mul_one]
  · change u.val.2 * v.val.2 = v.val.2 * u.val.2
    rw [hv, mul_one, one_mul]

/-- Over a point where the target section has identity matrix, every pinning
lift centralizes the old dual group in matrix coordinates. -/
theorem pinningCommutes (x : pinningSubgroup d) (hx : (d.s (source D x)).val.1 = 1)
    {g : ComplexGL L.n} (hg : g ∈ D.dual) : matrix D x * g = g * matrix D x := by
  let h : (source D).ker := ⟨⟨(g, 1), hg⟩, rfl⟩
  obtain ⟨k, hk⟩ := conjugateExists x.val h
  have he := pinningSubgroup_preserves d x h k hk
  rw [identityMatrixCommutes (d.s (source D x)) (d.i h) hx (d.i_over h)] at he
  have hhk : h = k := d.i_closed.injective (mul_right_cancel he)
  rw [← hhk] at hk
  have em := congrArg (matrix D) hk
  rw [map_mul, map_mul] at em
  exact em

private theorem identityMatrixLift
    {N : Type} [AddCommGroup N] (T : SplittingTorus d (pinningSubgroup d) σ N)
    (hle : T.torus.range ≤ D.dual)
    (hs : ∀ w, σ w = 1 → (d.s w).val.1 = 1)
    (hp : Function.Surjective (fun x : pinningSubgroup d => source D x))
    (w : σ.ker) : ∃ u : pinningSubgroup d, u.val.val = (1, w.val) := by
  obtain ⟨x, hx⟩ := hp w.val
  change source D x.val = w.val at hx
  have he : σ (source D x.val) = 1 := by
    rw [hx]
    exact w.property
  have hm : (matrix D x, (1 : W)) ∈ D.group := hle (T.matrix_mem ⟨x, he⟩)
  have hu : ((1 : ComplexGL L.n), w.val) ∈ D.group := by
    have h := D.group.mul_mem (D.group.inv_mem hm) x.val.property
    change ((matrix D x)⁻¹ * matrix D x, (1 : W)⁻¹ * source D x) ∈ D.group at h
    rwa [inv_mul_cancel, inv_one, one_mul, hx] at h
  let u : D.group := ⟨(1, w.val), hu⟩
  refine ⟨⟨u, ?_⟩, rfl⟩
  intro h k e
  have ec := identityMatrixCommutes u h.val rfl h.property
  have hhk : h = k := Subtype.ext (mul_right_cancel (ec.symm.trans e))
  rw [hhk]
  exact identityMatrixCommutes (d.s w.val) (d.i k) (hs w.val w.property) (d.i_over k)

/-- Over the open splitting kernel there is a continuous local section with
identity matrix, so the surjective projection is open. -/
theorem pinningQuotient [IsTopologicalGroup W] [TopologicalSpace Γ] [DiscreteTopology Γ]
    {N : Type} [AddCommGroup N] (T : SplittingTorus d (pinningSubgroup d) σ N)
    (hle : T.torus.range ≤ D.dual) (hc : Continuous σ)
    (hs : ∀ w, σ w = 1 → (d.s w).val.1 = 1)
    (hp : Function.Surjective (fun x : pinningSubgroup d => source D x)) :
    IsQuotientMap (fun x : pinningSubgroup d => source D x) := by
  let p := (source D).comp (pinningSubgroup d).subtype
  choose f hf using identityMatrixLift d T hle hs hp
  have hf' : Continuous f := by
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    change Continuous (fun w => (f w).val.val)
    simp only [hf]
    exact continuous_const.prodMk continuous_subtype_val
  have hf1 : f 1 = 1 := Subtype.ext (Subtype.ext (hf 1))
  have hpf : p ∘ f = (Subtype.val : σ.ker → W) := funext fun w => congrArg Prod.snd (hf w)
  have ho : IsOpen (σ.ker : Set W) := (isOpen_discrete ({1} : Set Γ)).preimage hc
  have hop : IsOpenMap p := by
    apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
    have h : Filter.map f (𝓝 1) ≤ 𝓝 1 := hf1 ▸ hf'.tendsto 1
    have he := Filter.map_mono (m := p) h
    rw [Filter.map_map, hpf] at he
    exact (ho.isOpenEmbedding_subtypeVal.map_nhds_eq (1 : σ.ker)).ge.trans he
  have hpc : Continuous p :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact hop.isQuotientMap hpc hp

/-- Descend the contragredient Galois action along a quotient killing the
matrix of the target section. -/
theorem centreAction [TopologicalSpace Γ] [DiscreteTopology Γ]
    (q : W →* (E ≃ₐ[F] E)) (hd : RespectsGalois d q)
    (hσ : Function.Surjective σ) (hs : ∀ w, σ w = 1 → (d.s w).val.1 = 1) :
    ∃ act : MulDistribMulAction Γ (Points (New E z)),
      letI := act
      ContinuousSMul Γ (Points (New E z)) ∧
      (∀ w x, d.s w * d.new x = d.new (σ w • x) * d.s w) ∧
      ∀ γ : Γ, ∃ e : New E z ≃+ New E z,
        ∀ x : Points (New E z), γ • x = x.comp e.toAddMonoidHom.toMultiplicative := by
  let ρ := newAction E z
  let a := dualAct q ρ
  have hmul (w v : W) (x : Points (New E z)) : a (w * v) x = a w (a v x) := by
    ext y
    simp only [a, dualAct, map_mul, mul_inv_rev]
    rfl
  have hone (x : Points (New E z)) : a 1 x = x := by
    ext y
    simp [a, dualAct]
  have hker (w : W) (hw : σ w = 1) (x : Points (New E z)) : a w x = x := by
    apply d.new_closed.injective
    apply mul_right_cancel (b := d.s w)
    exact (hd w x).symm.trans
      (identityMatrixCommutes (d.s w) (d.new x) (hs w hw) (new_central d x).1)
  have hcongr (w v : W) (h : σ w = σ v) (x : Points (New E z)) : a w x = a v x := by
    have hk : σ (w * v⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    have he := hker _ hk (a v x)
    rwa [← hmul, inv_mul_cancel_right] at he
  obtain ⟨r, hr⟩ := hσ.hasRightInverse
  let act : MulDistribMulAction Γ (Points (New E z)) := {
    smul := fun γ x => a (r γ) x
    one_smul := fun x => (hcongr _ 1 ((hr 1).trans (map_one σ).symm) x).trans (hone x)
    mul_smul := fun γ δ x => (hcongr (r (γ * δ)) (r γ * r δ)
      (by rw [hr (γ * δ), map_mul, hr γ, hr δ]) x).trans (hmul _ _ _)
    smul_one := fun _ => rfl
    smul_mul := fun _ _ _ => rfl }
  refine ⟨act, ⟨continuous_prod_of_discrete_left.mpr fun γ => ?_⟩, ?_, ?_⟩
  · exact continuous_pull (ρ (q (r γ))⁻¹)
  · intro w x
    have he : σ w • x = a w x := hcongr (r (σ w)) w (hr _) x
    rw [he]
    exact hd w x
  · intro γ
    let e := LinearMap.GeneralLinearGroup.toLinearEquiv (Representation.asGroupHom ρ (q (r γ))⁻¹)
    refine ⟨e.toAddEquiv, fun x => ?_⟩
    rfl

end Langlands.Endoscopy.TwistedTransferFactor.ZPair
