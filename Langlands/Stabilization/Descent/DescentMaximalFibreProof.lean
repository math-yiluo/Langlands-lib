import Langlands.Stabilization.Descent.DescentMaximalFibre

/-! # Counting the distinguished triple in MW VII.9.7 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global StableParameters DescentMarking DescentRefinement

universe u v w r

namespace DescentMaximalFibre

/-- A kernel of full order fills the stabilizer and the ambient group. -/
private theorem fullKernel {G T B : Type} [Group G] [Finite G] [MulAction G T] [Group B]
    (t : T) (f : MulAction.stabilizer G t →* B) (hsurj : Function.Surjective f)
    (hcard : Nat.card f.ker = Nat.card G) :
    MulAction.orbit G t = {t} ∧ Subsingleton B := by
  have hs : Nat.card (MulAction.stabilizer G t) = Nat.card G :=
    le_antisymm (Subgroup.card_le_card_group _) (hcard.ge.trans f.ker.card_le_card_group)
  have hstab := Subgroup.eq_top_of_card_eq _ hs
  have hker := Subgroup.eq_top_of_card_eq _ (hcard.trans hs.symm)
  constructor
  · ext s
    rw [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact MulAction.mem_stabilizer_iff.mp (show g ∈ MulAction.stabilizer G t by
        rw [hstab]; exact Subgroup.mem_top _)
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  · have trivialImage (b : B) : b = 1 := by
      obtain ⟨g, rfl⟩ := hsurj b
      exact MonoidHom.mem_ker.mp (show g ∈ f.ker by rw [hker]; exact Subgroup.mem_top _)
    exact ⟨fun a b => (trivialImage a).trans (trivialImage b).symm⟩

/-- At a full centralizer every pointwise correction is allowed. -/
private theorem centralPair (params : ChamberParametersStatement)
    {k : Type} [Field k] {C : Coordinates k} (H : Chambers C) (q : Pair C)
    (hq : H.Normalized q) (hc : C.central q.mu = ⊤) :
    (∀ x : Pair C, H.Normalized x → x.mu = q.mu → x = q) ∧ ∀ σ, q.omega σ = 1 := by
  obtain ⟨-, norm, -, fibre⟩ := params k C H
  have allMem (a : C.W) : a ∈ C.central q.mu := by rw [hc]; exact Subgroup.mem_top _
  constructor
  · intro x hx hmu
    exact (norm q).unique ⟨hx, hmu, fun _ => allMem _⟩ ⟨hq, rfl, fun _ => allMem _⟩
  · obtain ⟨x, hx, -, hω⟩ := fibre q (fun w => H.fixed _ w (allMem w)) hc
    have hmem : q ∈ H.fibre q.classOf := ⟨hq, rfl⟩
    rw [hx, Set.mem_singleton_iff] at hmem
    exact hmem.symm ▸ hω

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C} {D₀ : (E.S.input E.i).X.Datum}
  {z : K.Triple p}

private theorem uniqueTriple (hz : Over K p D₀ z)
    (ht : {t | K.q t = K.q z.1} = {z.1}) (hl : K.admissible p z.1 = {z.2.val}) :
    ∀ y : K.Triple p, Over K p D₀ y ↔ y = z := by
  rintro ⟨t, x⟩
  refine ⟨?_, fun he => he.symm ▸ hz⟩
  obtain ⟨j, hj, _, hjD⟩ := hz
  rintro ⟨i, hi, _, hiD⟩
  have hij := E.family.distinct i j ⟨_, hiD.trans hjD.symm⟩
  have hmem : t ∈ {s | K.q s = K.q z.1} :=
    hi.trans ((congrArg Sum.inl hij).trans hj.symm)
  rw [ht, Set.mem_singleton_iff] at hmem
  subst t
  have he : x = z.2 := Subtype.ext (Set.mem_singleton_iff.mp (hl.le x.property))
  rw [he]

private theorem projected (hu : ∀ y : K.Triple p, Over K p D₀ y ↔ y = z)
    (C : DescentComparison.Data.{u,v,w,r} K p) : Projected K p D₀ z C := by
  constructor
  · intro h y hy
    exact y.property.symm.trans (congrArg C.π ((hu _).mp hy))
  · intro h hπ x i
    rw [hu, ← Equiv.symm_apply_eq, Subtype.ext_iff]

end DescentMaximalFibre

open DescentMaximalFibre

/-- Multiplicities of a given maximal lift and its image in every local profile. -/
theorem descentMaximalFibre : DescentMaximalFibreStatement.{u,v,w,r} := by
  intro params fibres F _ _ V E K p D₀ z hz hc he hmu
  let _ := K.act
  have hw := Nat.card_congr he.some
  have hk := (Nat.card_congr (K.kernel z.1).some).trans hw
  obtain ⟨ht, ho⟩ := fullKernel z.1 (K.toOuter z.1) (K.surj z.1) hk
  rw [K.orbit] at ht
  have hq := z.2.property.1.1
  obtain ⟨hunique, hω⟩ := centralPair params _ _ hq hc
  have hl : K.admissible p z.1 = {z.2.val} := by
    ext x
    rw [Set.mem_singleton_iff]
    refine ⟨?_, fun heq => heq.symm ▸ z.2.property⟩
    rintro ⟨⟨hx, -, hraw, -⟩, -⟩
    exact hunique x hx (hmu x hraw.symm)
  have hf := (fibres F _ _ _ hq).2.1 hc
  have hweyl : Nat.card ((E.B (K.q z.1)).central z.2.val.mu) = Nat.card E.C.W := by
    rw [hc, Subgroup.card_top, hw]
  have hu := uniqueTriple hz ht hl
  refine ⟨⟨ht, ho, hl, hω, hf, hweyl, ?_, hu⟩, projected hu⟩
  simp only [weight, hweyl, hf, Nat.card_unique, Nat.cast_one, mul_one]

end Langlands.Stabilization.Descent
