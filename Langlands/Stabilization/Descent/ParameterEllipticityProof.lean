import Langlands.Stabilization.Descent.ParameterEllipticity

/-! # The two fixed centres and endoscopic change of parameters -/

noncomputable section

namespace Langlands.Stabilization.Descent.StableParameters

open Field

namespace Cocharacters

variable {k : Type} [Field k] {C B : Coordinates k} (L : Cocharacters C)

private lemma act_mul (w a : C.W) (z : L.Y) :
    L.weyl (w * a) z = L.weyl w (L.weyl a z) := by
  rw [map_mul]
  rfl

private lemma act_inv (w : C.W) (z : L.Y) :
    L.weyl w⁻¹ (L.weyl w z) = z := by
  rw [← L.act_mul, inv_mul_cancel, map_one]
  rfl

private lemma roots (S : Set C.Root) (z : L.Y) :
    (∀ w ∈ Subgroup.closure (C.reflection '' S), L.weyl w z = z) ↔
    ∀ α ∈ S, L.root α z = 0 := by
  refine ⟨fun h α hα => (L.reflection α z).mp
    (h _ (Subgroup.subset_closure ⟨α, hα, rfl⟩)), ?_⟩
  intro h w hw
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨α, hα, rfl⟩ := hw
    exact (L.reflection α z).mpr (h α hα)
  | one => rw [map_one]; rfl
  | mul w a _ _ hw ha => rw [L.act_mul, ha, hw]
  | inv w _ hw => exact (congrArg (L.weyl w⁻¹) hw.symm).trans (L.act_inv w z)

theorem ambient_iff (z : L.Y) :
    z ∈ L.ambient ↔ (∀ α, L.root α z = 0) ∧ ∀ σ, L.gal σ z = z := by
  have h := L.roots Set.univ z
  simp only [Set.image_univ, L.generated, Subgroup.mem_top, Set.mem_univ, forall_true_left] at h
  exact and_congr_left' h

theorem fixedCentre_iff (p : Pair C) (t : C.T) (e : C.E) (h : C.present t e = p.mu)
    (z : L.Y) : z ∈ L.fixedCentre p ↔
      (∀ α, ((¬ C.typeThree α ∧ C.norm α t = 1) ∨ (C.typeThree α ∧ C.norm α t = -1)) →
        L.root α z = 0) ∧ ∀ σ, L.weyl (p.omega σ) (L.gal σ z) = z := by
  unfold fixedCentre
  rw [Set.mem_ofPred_eq, ← h, C.generated]
  exact and_congr_left' (L.roots _ z)

theorem ambient_subset (p : Pair C) : L.ambient ⊆ L.fixedCentre p := by
  intro z hz
  exact ⟨fun w _ => hz.1 w, fun σ => by rw [hz.2 σ, hz.1]⟩

private lemma transport (p q : Pair C) (w : C.W) (hw : C.act w p.mu = q.mu)
    (h : ∀ σ, ∃ a ∈ C.central q.mu,
      q.omega σ = a * (w * p.omega σ * C.gal σ w⁻¹)) (z : L.Y) :
    z ∈ L.fixedCentre p ↔ L.weyl w z ∈ L.fixedCentre q := by
  have hc : (∀ a ∈ C.central p.mu, L.weyl a z = z) ↔
      ∀ b ∈ C.central q.mu, L.weyl b (L.weyl w z) = L.weyl w z := by
    constructor
    · intro hp b hb
      have hb' := C.conjugate _ w⁻¹ b hb
      rw [← hw, ← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one,
        Equiv.Perm.one_apply, inv_inv] at hb'
      have he := hp _ hb'
      rw [L.act_mul, L.act_mul] at he
      exact (L.weyl w⁻¹).injective (he.trans (L.act_inv w z).symm)
    · intro hq a ha
      have ha' := C.conjugate _ w a ha
      rw [hw] at ha'
      have he := hq _ ha'
      rw [L.act_mul, L.act_inv, L.act_mul] at he
      exact (L.weyl w).injective he
  have hg (hq : ∀ b ∈ C.central q.mu, L.weyl b (L.weyl w z) = L.weyl w z)
      (σ : absoluteGaloisGroup k) :
      L.weyl (p.omega σ) (L.gal σ z) = z ↔
      L.weyl (q.omega σ) (L.gal σ (L.weyl w z)) = L.weyl w z := by
    obtain ⟨a, ha, he⟩ := h σ
    rw [he, L.act_mul, L.act_mul, ← L.compatible, L.act_inv, L.act_mul]
    exact ⟨fun hp => by rw [hp, hq a ha],
      fun ht => (L.weyl w).injective ((L.weyl a).injective (ht.trans (hq a ha).symm))⟩
  exact ⟨fun hp => ⟨hc.mp hp.1, fun σ => (hg (hc.mp hp.1) σ).mp (hp.2 σ)⟩,
    fun hq => ⟨hc.mpr hq.1, fun σ => (hg hq.1 σ).mpr (hq.2 σ)⟩⟩

private lemma invariant (p q : Pair C) (h : Related p q) :
    L.fixedCentre p = L.ambient ↔ L.fixedCentre q = L.ambient := by
  obtain ⟨w, hw, h⟩ := h
  constructor
  · intro hp
    refine Set.Subset.antisymm ?_ (L.ambient_subset q)
    intro y hy
    obtain ⟨z, rfl⟩ := (L.weyl w).surjective y
    have hz := (L.transport p q w hw h z).mpr hy
    rw [hp] at hz
    rwa [hz.1 w]
  · intro hq
    refine Set.Subset.antisymm ?_ (L.ambient_subset p)
    intro z hz
    have hy := (L.transport p q w hw h z).mp hz
    rw [hq] at hy
    rwa [← L.act_inv w z, hy.1 w⁻¹]

theorem elliptic_iff (p : Pair C) : L.Elliptic p.classOf ↔ L.fixedCentre p = L.ambient := by
  refine ⟨fun h => h p rfl, ?_⟩
  intro hp q e
  let T : Stab C → Prop := Quot.lift (fun r => L.fixedCentre r = L.ambient)
    (fun a b h => propext (L.invariant a b h))
  have he : T q.classOf = T p.classOf := congrArg T e
  exact Eq.mpr he hp

theorem elliptic_onStab (M : Cocharacters B) (f : Change C B) (hf : f.IsEndoscopic)
    (d : L.Comparison M f) (x : Stab C) (hx : L.Elliptic x) : M.Elliptic (f.onStab x) := by
  induction x using Quot.inductionOn with
  | _ p =>
    apply (M.elliptic_iff (f.onPair p)).mpr
    refine Set.Subset.antisymm ?_ (M.ambient_subset _)
    intro z hz
    have hy : d.project z ∈ L.fixedCentre p := by
      constructor
      · intro a ha
        rw [← d.weyl, hz.1 _ (f.central _ a ha)]
      · intro σ
        have he := hz.2 σ
        change M.weyl (f.weyl (p.omega (f.restrict σ)) * f.shift σ) (M.gal σ z) = z at he
        rw [hf.1, MonoidHom.id_apply, M.act_mul] at he
        rw [← d.galois, ← d.weyl, he]
    rw [hx p rfl, ← d.elliptic] at hy
    obtain ⟨y, hy, he⟩ := hy
    exact d.project.injective he ▸ hy

end Cocharacters

theorem parameterEllipticity : ParameterEllipticityStatement := by
  intro k _ C L
  exact ⟨L.ambient_iff, L.fixedCentre_iff, L.elliptic_iff, fun _ => L.elliptic_onStab⟩

end Langlands.Stabilization.Descent.StableParameters
