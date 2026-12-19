import Langlands.Endoscopy.Weighted.CorootImages

/-! # Kernels and projected images of the paired center relations -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Submodule Nonstandard
open scoped Classical

section Permutation

variable {ι Ω Γ Y : Type*} [Fintype ι] [Fintype Ω] [DecidableEq Ω] [AddCommGroup Y]

/-- The sums on distinct nonempty fibres are independent over the integers. -/
private theorem independent_sums {v : ι → Y} (hv : LinearIndependent ℤ v)
    {p : ι → Ω} (hp : Function.Surjective p) :
    LinearIndependent ℤ (fun u : Ω => ∑ i with p i = u, v i) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h u
  obtain ⟨i, rfl⟩ := hp u
  apply Fintype.linearIndependent_iff.mp hv (c ∘ p) _ i
  rw [← Finset.sum_fiberwise Finset.univ p]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [Function.comp_apply, (Finset.mem_filter.mp hi).2]

/-- In a permutation lattice, fixed elements supported on a union of orbits
are generated integrally by the corresponding orbit sums. -/
private theorem fixed_span {v : ι → Y} (hv : LinearIndependent ℤ v)
    {p : ι → Ω} (hp : Function.Surjective p) (L : Set Ω)
    (σ : Γ → Equiv.Perm ι) (f : Γ → Y ≃ₗ[ℤ] Y)
    (horb : ∀ i j, p i = p j ↔ ∃ γ, σ γ i = j)
    (hact : ∀ γ i, f γ (v i) = v (σ γ i)) :
    span ℤ (v '' (p ⁻¹' L)) ⊓ (⨅ γ, (f γ).toLinearMap.eqLocus LinearMap.id) =
      span ℤ (Set.range fun u : L => ∑ i with p i = u.val, v i) := by
  apply le_antisymm
  · rintro x ⟨hx, hfix⟩
    obtain ⟨c, hc, hcx⟩ := (Finsupp.mem_span_image_iff_linearCombination ℤ).mp hx
    rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype c (fun i a => a • v i)
        (fun _ => zero_smul _ _)] at hcx
    have constant (i j : ι) (h : p i = p j) : c i = c j := by
      obtain ⟨γ, rfl⟩ := (horb i j).mp h
      have hγ : f γ x = x := LinearMap.mem_eqLocus.mp ((mem_iInf _).mp hfix γ)
      have eq : ∑ k, c ((σ γ).symm k) • v k = ∑ k, c k • v k := by
        rw [← Equiv.sum_comp (σ γ) (fun k => c ((σ γ).symm k) • v k), hcx, ← hγ]
        conv_rhs => rw [← hcx, map_sum]
        simp only [Equiv.symm_apply_apply, map_smul, hact]
      simpa only [Equiv.symm_apply_apply] using
        Fintype.linearIndependent_iffₛ.mp hv (fun k => c ((σ γ).symm k)) c eq (σ γ i)
    rw [← hcx, ← Finset.sum_fiberwise Finset.univ p]
    apply sum_mem
    intro u _
    obtain ⟨j, rfl⟩ := hp u
    have eq : ∑ i with p i = p j, c i • v i = c j • ∑ i with p i = p j, v i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [constant i j (Finset.mem_filter.mp hi).2]
    rw [eq]
    by_cases hj : p j ∈ L
    · exact smul_mem _ _ (subset_span ⟨⟨p j, hj⟩, rfl⟩)
    · rw [(Finsupp.mem_supported' ℤ _).mp hc j hj, zero_smul]
      exact zero_mem _
  · apply span_le.mpr
    rintro _ ⟨u, rfl⟩
    constructor
    · refine sum_mem fun i hi => subset_span ⟨i, ?_, rfl⟩
      change p i ∈ L
      exact (Finset.mem_filter.mp hi).2.symm ▸ u.property
    · refine (mem_iInf _).mpr fun γ => LinearMap.mem_eqLocus.mpr ?_
      change f γ (∑ i with p i = u.val, v i) = ∑ i with p i = u.val, v i
      rw [map_sum, Finset.sum_filter, Finset.sum_filter]
      have keep (i : ι) : p (σ γ i) = p i := ((horb _ _).mpr ⟨γ, rfl⟩).symm
      simpa only [keep, hact] using Equiv.sum_comp (σ γ) (fun i => if p i = u.val then v i else 0)

end Permutation

section Orbits

variable {Γ J : Type*} [Group Γ] (σ : Γ →* Equiv.Perm J)

/-- Two indices are related when the action carries the first to the second. -/
private def orbitSetoid : Setoid J where
  r i j := ∃ g, σ g i = j
  iseqv := by
    refine ⟨fun i => ⟨1, by simp⟩, ?_, ?_⟩
    · rintro i j ⟨g, rfl⟩
      exact ⟨g⁻¹, by rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩
    · rintro i j k ⟨g, rfl⟩ ⟨h, rfl⟩
      exact ⟨h * g, by rw [map_mul, Equiv.Perm.mul_apply]⟩

/-- The orbit of an index. -/
private def orbit (j : J) : Quotient (orbitSetoid σ) := Quotient.mk _ j

private theorem orbit_eq (i j : J) : orbit σ i = orbit σ j ↔ ∃ g, σ g i = j :=
  Quotient.eq

private theorem orbit_out (u : Quotient (orbitSetoid σ)) : orbit σ u.out = u :=
  Quotient.out_eq u

private theorem orbit_surjective : Function.Surjective (orbit σ) :=
  fun u => ⟨u.out, orbit_out σ u⟩

private theorem orbit_act (g : Γ) (j : J) : orbit σ (σ g j) = orbit σ j :=
  (orbit_eq σ _ _).mpr ⟨g⁻¹, by rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_apply]⟩

/-- The chosen representative of the orbit of `j` lies in that orbit. -/
private theorem exists_out (j : J) : ∃ g, σ g j = (orbit σ j).out :=
  (orbit_eq σ _ _).mp (orbit_out σ (orbit σ j)).symm

private theorem invariant_out {X : Type*} (f : J → X) (hf : ∀ g j, f (σ g j) = f j) (j : J) :
    f (orbit σ j).out = f j := by
  obtain ⟨g, hg⟩ := exists_out σ j
  rw [← hg, hf]

private theorem out_mem {U : Set J} (hU : ∀ g, σ g '' U = U) (j : J) :
    (orbit σ j).out ∈ U ↔ j ∈ U := by
  have h (g : Γ) (i : J) : (σ g i ∈ U) = (i ∈ U) := by
    apply propext
    conv_lhs => rw [← hU g]
    exact (σ g).injective.mem_set_image
  exact (invariant_out σ (· ∈ U) h j).to_iff

end Orbits

section Adapted

variable {D : BasedDatum} {Γ : Type*} [Group Γ] {τ : Γ →* D.datum.Aut} {M H : Set D.I}
  {J : Type} [Fintype J] {σ : Γ →* Equiv.Perm J} {U : Set J}

/-- The integral action differences in the cocharacter lattice. -/
private abbrev differences (D : BasedDatum) (τ : Γ →* D.datum.Aut) : Submodule ℤ D.Y :=
  span ℤ {z | ∃ (g : Γ) (y : D.Y), z = y - (τ g).coweightEquiv.symm y}

/-- Let `q` kill the action differences and send each basis vector to a nonzero multiple
`s j • w j`, with `s` constant along orbits and `w` zero on `U`. When every
orbit-invariant assignment of values vanishing on `U` is realized by a functional on the
`w j`, the kernel of `q` on the relations for `H` is the relation lattice for `M`. -/
private theorem kernel_eq (hU : ∀ g, σ g '' U = U) (c : AdaptedCoroots D τ M H σ U)
    {W : Type*} [AddCommGroup W] [Module ℚ W] (q : D.Y →+ W) (w : J → W) (s : J → ℚ)
    (hs : ∀ j, s j ≠ 0) (hsσ : ∀ g j, s (σ g j) = s j)
    (hdiff : ∀ g y, q (y - (τ g).coweightEquiv.symm y) = 0)
    (hvec : ∀ j, q (c.vec j) = s j • w j) (hzero : ∀ j ∈ U, w j = 0)
    (hF : ∀ a : J → ℚ, (∀ g j, a (σ g j) = a j) → (∀ j ∈ U, a j = 0) →
      ∃ F : W →ₗ[ℚ] ℚ, ∀ j, F (w j) = a j) :
    q.ker ⊓ centerRelations D τ H = centerRelations D τ M := by
  have hker : differences D τ ≤ LinearMap.ker q.toIntLinearMap := by
    apply span_le.mpr
    rintro _ ⟨g, y, rfl⟩
    exact hdiff g y
  have hq0 (y : D.Y) (hy : y ∈ differences D τ) : q y = 0 := LinearMap.mem_ker.mp (hker hy)
  have hbase : span ℤ (D.datum.coroot '' M) ≤ LinearMap.ker q.toIntLinearMap := by
    rw [← c.base]
    apply span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change q (c.vec j) = 0
    rw [hvec, hzero j hj, smul_zero]
  apply le_antisymm
  · rintro x ⟨hxq, hx⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    rw [← c.full] at hz
    obtain ⟨n, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
    have hq : q (∑ j, n j • c.vec j) = 0 := by
      have hxq' : q (y + ∑ j, n j • c.vec j) = 0 := hxq
      rwa [map_add, hq0 y hy, zero_add] at hxq'
    refine add_mem (mem_sup_left hy) ?_
    have hsplit : ∑ j, n j • c.vec j = ∑ j, n j • (c.vec j - c.vec (orbit σ j).out) +
        ∑ u, (∑ j with orbit σ j = u, n j) • c.vec u.out := by
      have h2 : ∑ j, n j • c.vec (orbit σ j).out =
          ∑ u, (∑ j with orbit σ j = u, n j) • c.vec u.out := by
        rw [← Finset.sum_fiberwise Finset.univ (orbit σ)]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [← h2, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [smul_sub, sub_add_cancel]
    rw [hsplit]
    refine add_mem (mem_sup_left (sum_mem fun j _ => smul_mem _ _ ?_)) (sum_mem fun u _ => ?_)
    · obtain ⟨g, hg⟩ := exists_out σ j
      exact subset_span ⟨g, c.vec j, by rw [c.equivariant, hg]⟩
    · by_cases hu : u.out ∈ U
      · apply mem_sup_right
        rw [← c.base]
        exact smul_mem _ _ (subset_span ⟨u.out, hu, rfl⟩)
      · have hsum : ∑ j with orbit σ j = u, n j = 0 := by
          obtain ⟨F, hFw⟩ := hF (fun j => if orbit σ j = u then 1 else 0)
            (fun g j => by simp only [orbit_act])
            (by
              intro j hj
              apply ite_eq_right
              rintro rfl
              exact hu ((out_mem σ hU j).mpr hj))
          have key : F (q (∑ j, n j • c.vec j)) =
              (∑ j with orbit σ j = u, (n j : ℚ)) * s u.out := by
            rw [map_sum, map_sum, Finset.sum_filter, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_zsmul, hvec, map_zsmul, map_smul, hFw, smul_eq_mul, zsmul_eq_mul]
            by_cases hj : orbit σ j = u
            · rw [ite_eq_left hj, ite_eq_left hj, mul_one, ← hj, invariant_out σ s hsσ]
            · rw [ite_eq_right hj, ite_eq_right hj, mul_zero, mul_zero, zero_mul]
          rw [hq, map_zero] at key
          have h := (mul_eq_zero.mp key.symm).resolve_right (hs _)
          exact_mod_cast h
        rw [hsum, zero_smul]
        exact zero_mem _
  · intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    have hzH : z ∈ span ℤ (D.datum.coroot '' H) := by
      rw [← c.full]
      rw [← c.base] at hz
      exact span_mono (Set.image_subset_range _ _) hz
    refine ⟨?_, add_mem (mem_sup_left hy) (mem_sup_right hzH)⟩
    change q (y + z) = 0
    rw [map_add, hq0 y hy, zero_add]
    exact LinearMap.mem_ker.mp (hbase hz)

/-- The projected relations are generated by one vector for each orbit outside `U`. -/
private theorem image_eq (hU : ∀ g, σ g '' U = U) (c : AdaptedCoroots D τ M H σ U)
    {W : Type*} [AddCommGroup W] [Module ℚ W] (q : D.Y →+ W) (w : J → W) (s : J → ℚ)
    (hsσ : ∀ g j, s (σ g j) = s j) (hwσ : ∀ g j, w (σ g j) = w j)
    (hdiff : ∀ g y, q (y - (τ g).coweightEquiv.symm y) = 0)
    (hvec : ∀ j, q (c.vec j) = s j • w j) (hzero : ∀ j ∈ U, w j = 0) :
    (centerRelations D τ H).map q =
      (span ℤ (Set.range fun u : {u : Quotient (orbitSetoid σ) // u.out ∉ U} =>
        s u.val.out • w u.val.out)).toAddSubgroup := by
  have hker : differences D τ ≤ LinearMap.ker q.toIntLinearMap := by
    apply span_le.mpr
    rintro _ ⟨g, y, rfl⟩
    exact hdiff g y
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_sup.mp hx
    have hy0 : q y = 0 := LinearMap.mem_ker.mp (hker hy)
    rw [map_add, hy0, zero_add]
    rw [← c.full] at hz
    obtain ⟨n, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).mp hz
    rw [map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_zsmul, hvec]
    refine zsmul_mem ?_ _
    by_cases hj : j ∈ U
    · rw [hzero j hj, smul_zero]
      exact zero_mem _
    · have hu : (orbit σ j).out ∉ U := fun h => hj ((out_mem σ hU j).mp h)
      rw [← invariant_out σ s hsσ j, ← invariant_out σ w hwσ j]
      exact subset_span ⟨⟨orbit σ j, hu⟩, rfl⟩
  · rw [span_int_eq_addSubgroupClosure, AddSubgroup.closure_le]
    rintro _ ⟨u, rfl⟩
    refine ⟨c.vec u.val.out, mem_sup_right ?_, hvec _⟩
    rw [← c.full]
    exact subset_span ⟨_, rfl⟩

/-- Functionals with prescribed orbit values make the orbit representatives
outside `U` independent. -/
private theorem independent_reps (hU : ∀ g, σ g '' U = U)
    {W : Type*} [AddCommGroup W] [Module ℚ W] (w : J → W)
    (hF : ∀ a : J → ℚ, (∀ g j, a (σ g j) = a j) → (∀ j ∈ U, a j = 0) →
      ∃ F : W →ₗ[ℚ] ℚ, ∀ j, F (w j) = a j) :
    LinearIndependent ℚ
      (fun u : {u : Quotient (orbitSetoid σ) // u.out ∉ U} => w u.val.out) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc u
  obtain ⟨F, hFw⟩ := hF (fun j => if orbit σ j = u.val then 1 else 0)
    (fun g j => by simp only [orbit_act])
    (by
      intro j hj
      apply ite_eq_right
      intro h
      apply u.property
      rw [← h]
      exact (out_mem σ hU j).mpr hj)
  have h (t : {u : Quotient (orbitSetoid σ) // u.out ∉ U}) :
      F (w t.val.out) = if t = u then 1 else 0 := by
    rw [hFw, orbit_out]
    simp only [Subtype.val_inj]
  have he := congrArg F hc
  simp only [map_sum, map_smul, h, map_zero, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  exact he

/-- The fixed part of the span of the basis vectors over a union of orbits. -/
private theorem invariant_eq (c : AdaptedCoroots D τ M H σ U)
    (L : Set (Quotient (orbitSetoid σ))) {T : Set D.I}
    (hT : span ℤ (c.vec '' (orbit σ ⁻¹' L)) = span ℤ (D.datum.coroot '' T)) :
    invariantCoroots D τ T = (span ℤ (Set.range fun u : L =>
      ratMap D.Y (∑ j with orbit σ j = u.val, c.vec j))).toAddSubgroup := by
  unfold invariantCoroots
  dsimp only
  rw [← hT, fixed_span c.independent (orbit_surjective σ) L (fun g => σ g)
    (fun g => (τ g).coweightEquiv.symm) (orbit_eq σ) c.equivariant, map_span,
    ← Set.range_comp]
  rfl

end Adapted

section Paired

variable {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
  {ρ : CommonAction ψ Γ}

/-- Values prescribed on a linearly independent family extend to a linear form. -/
private theorem extendValues {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {v : ι → V} (hv : LinearIndependent ℚ v) (a : ι → ℚ) :
    ∃ f : V →ₗ[ℚ] ℚ, ∀ i, f (v i) = a i := by
  obtain ⟨f, hf⟩ := ((Module.Basis.span hv).constr ℚ a).exists_extend
  refine ⟨f, fun i => ?_⟩
  have hi := DFunLike.congr_fun hf ((Module.Basis.span hv) i)
  rw [Module.Basis.constr_basis, Module.Basis.span_apply] at hi
  exact hi

/-- Averaging over the finite group gives an invariant linear form, with the same values
on a family where every translate already takes the prescribed values. -/
private theorem averageValues {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    (σ : Γ → V ≃ₗ[ℚ] V) (hm : ∀ g h x, σ (g * h) x = σ g (σ h x)) (v : ι → V) (a : ι → ℚ)
    (f : V →ₗ[ℚ] ℚ) (hf : ∀ g i, f (σ g (v i)) = a i) :
    ∃ F : V →ₗ[ℚ] ℚ, (∀ g x, F (σ g x) = F x) ∧ ∀ i, F (v i) = a i := by
  let := Fintype.ofFinite Γ
  let F := ∑ g, f.comp (σ g).toLinearMap
  have hF (x : V) : F x = ∑ g, f (σ g x) := by simp [F, LinearMap.sum_apply]
  refine ⟨(Fintype.card Γ : ℚ)⁻¹ • F, ?_, ?_⟩
  · intro g x
    simp only [LinearMap.smul_apply, hF, ← hm]
    exact congrArg ((Fintype.card Γ : ℚ)⁻¹ • ·)
      (Equiv.sum_comp (Equiv.mulRight g) fun h => f (σ h x))
  · intro i
    have hn : (Fintype.card Γ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [LinearMap.smul_apply, hF, hf, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hn, one_smul]

/-- The action on the second rational cocharacter space. -/
private def act (ρ : CommonAction ψ Γ) (g : Γ) : B.YQ ≃ₗ[ℚ] B.YQ :=
  (ρ.second g).coweightEquiv.symm.baseChange ℤ ℚ _ _

private theorem act_mul (ρ : CommonAction ψ Γ) (g h : Γ) (x : B.YQ) :
    act ρ (g * h) x = act ρ g (act ρ h x) := by
  unfold act
  rw [map_mul, RootPairing.Equiv.mul_eq_comp, RootPairing.Equiv.coweightEquiv_comp_toLin,
    LinearEquiv.trans_symm, LinearEquiv.baseChange_trans]
  rfl

variable {M H : LeviPair ρ}

/-- Invariant values vanishing on the distinguished subfamily are values of a functional
on the second-side basis vectors in the rational quotient. -/
private theorem functional (P : PairedCoroots M H) (a : P.J → ℚ)
    (ha : ∀ g j, a (P.σ g j) = a j) (h0 : ∀ j ∈ P.U, a j = 0) :
    ∃ F : (B.YQ ⧸ M.relations) →ₗ[ℚ] ℚ,
      ∀ j, F (M.relations.mkQ (ratMap B.Y (P.second.vec j))) = a j := by
  let v (j : P.J) : B.YQ := ratMap B.Y (P.second.vec j)
  have hv : LinearIndependent ℚ v :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ) P.second.independent
  have hact (g : Γ) (j : P.J) : act ρ g (v j) = v (P.σ g j) :=
    congrArg (ratMap B.Y) (P.second.equivariant g j)
  obtain ⟨f, hf⟩ := extendValues hv a
  obtain ⟨F, hfix, hF⟩ := averageValues (act ρ) (act_mul ρ) v a f
    (fun g j => by rw [hact, hf, ha])
  have hker : M.relations ≤ LinearMap.ker F := by
    apply sup_le
    · apply span_le.mpr
      rintro _ ⟨g, y, rfl⟩
      change F (y - act ρ g y) = 0
      rw [map_sub, hfix, sub_self]
    · apply span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      let f' := (F.restrictScalars ℤ).comp (ratMap B.Y)
      have hle : span ℤ (B.datum.coroot '' M.second) ≤ LinearMap.ker f' := by
        rw [← P.second.base]
        apply span_le.mpr
        rintro _ ⟨j, hj, rfl⟩
        exact (hF j).trans (h0 j hj)
      exact hle (subset_span ⟨i, hi, rfl⟩)
  exact ⟨M.relations.liftQ F hker, fun j => hF j⟩

/-- Basis vectors of the initial Levi project to zero. -/
private theorem second_zero (P : PairedCoroots M H) (j : P.J) (hj : j ∈ P.U) :
    M.relations.mkQ (ratMap B.Y (P.second.vec j)) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero M.relations).mpr
  apply mem_sup_right
  have hle : span ℤ (B.datum.coroot '' M.second) ≤
      ((span ℚ (B.coroots M.second)).restrictScalars ℤ).comap (ratMap B.Y) := by
    apply span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact subset_span ⟨i, hi, rfl⟩
  rw [← P.second.base] at hle
  exact hle (subset_span ⟨j, hj, rfl⟩)

/-- The projected second basis vectors are constant along orbits. -/
private theorem second_act (P : PairedCoroots M H) (g : Γ) (j : P.J) :
    M.relations.mkQ (ratMap B.Y (P.second.vec (P.σ g j))) =
      M.relations.mkQ (ratMap B.Y (P.second.vec j)) := by
  rw [← P.second.equivariant]
  apply ((Submodule.Quotient.eq M.relations).mpr _).symm
  exact mem_sup_left (subset_span ⟨g, ratMap B.Y (P.second.vec j), rfl⟩)

/-- Compatibility of `ψ.push` with the two actions: the first projection kills the
integral action differences. -/
private theorem first_diff (M : LeviPair ρ) (g : Γ) (y : A.Y) :
    firstProjection M (y - (ρ.first g).coweightEquiv.symm y) = 0 := by
  have hc := (ρ.compat g).2.2.2 (ratMap A.Y y)
  change M.relations.mkQ (ψ.push (ratMap A.Y (y - (ρ.first g).coweightEquiv.symm y))) = 0
  rw [map_sub, map_sub]
  apply (Submodule.Quotient.mk_eq_zero M.relations).mpr
  apply mem_sup_left
  apply subset_span
  exact ⟨g, ψ.push (ratMap A.Y y), congrArg (ψ.push (ratMap A.Y y) - ·) hc.symm⟩

private theorem second_diff (M : LeviPair ρ) (g : Γ) (y : B.Y) :
    secondProjection M (y - (ρ.second g).coweightEquiv.symm y) = 0 := by
  change M.relations.mkQ (ratMap B.Y (y - (ρ.second g).coweightEquiv.symm y)) = 0
  rw [map_sub]
  apply (Submodule.Quotient.mk_eq_zero M.relations).mpr
  exact mem_sup_left (subset_span ⟨g, ratMap B.Y y, rfl⟩)

private theorem first_vec (P : PairedCoroots M H) (j : P.J) :
    firstProjection M (P.first.vec j) =
      P.scale j • M.relations.mkQ (ratMap B.Y (P.second.vec j)) := by
  change M.relations.mkQ (ψ.push (ratMap A.Y (P.first.vec j))) = _
  rw [P.push, map_smul]

private theorem second_vec (P : PairedCoroots M H) (j : P.J) :
    secondProjection M (P.second.vec j) =
      (1 : ℚ) • M.relations.mkQ (ratMap B.Y (P.second.vec j)) :=
  (one_smul ℚ _).symm

/-- The fixed-lattice index over a union of orbits is the product of the orbit scales. -/
private theorem index_eq (P : PairedCoroots M H) (L : Set (Quotient (orbitSetoid P.σ)))
    [Fintype L] {S : Set A.I} {T : Set B.I}
    (hS : span ℤ (P.first.vec '' (orbit P.σ ⁻¹' L)) = span ℤ (A.datum.coroot '' S))
    (hT : span ℤ (P.second.vec '' (orbit P.σ ⁻¹' L)) = span ℤ (B.datum.coroot '' T)) :
    ρ.index S T = ∏ u : L, P.scale u.val.out := by
  let v (u : L) : B.YQ := ratMap B.Y (∑ j with orbit P.σ j = u.val, P.second.vec j)
  have hv : LinearIndependent ℚ v :=
    Module.Flat.linearIndependent_one_tmul (S := ℚ)
      ((independent_sums P.second.independent (orbit_surjective P.σ)).comp
        (fun u : L => u.val) Subtype.val_injective)
  have transport : ρ.transported S =
      (span ℤ (Set.range fun u : L => P.scale u.val.out • v u)).toAddSubgroup := by
    rw [CommonAction.transported, invariant_eq P.first L hS]
    let f := ψ.push.toLinearMap.restrictScalars ℤ
    erw [← map_toAddSubgroup f, map_span, ← Set.range_comp]
    congr 3
    funext u
    change ψ.push (ratMap A.Y (∑ j with orbit P.σ j = u.val, P.first.vec j)) =
      P.scale u.val.out • v u
    unfold v
    rw [map_sum, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [P.push, ← (Finset.mem_filter.mp hj).2, invariant_out P.σ P.scale P.invariant]
  rw [CommonAction.index, invariant_eq P.second L hT, transport]
  exact (diagonalIndex v hv (fun u => P.scale u.val.out) (fun u => P.positive _)).2

end Paired

/-- For a paired inclusion of Levis with matched adapted coroot bases, both projections
cut out exactly the initial relations, and the relative index of the projected images
is the ratio of the two fixed-lattice indices. -/
theorem corootImages {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    {ρ : CommonAction ψ Γ} (M H : LeviPair ρ) : CorootImagesStatement M H := by
  rintro ⟨P⟩
  dsimp only
  let w (j : P.J) : B.YQ ⧸ M.relations := M.relations.mkQ (ratMap B.Y (P.second.vec j))
  have hF := functional P
  have hzero : ∀ j ∈ P.U, w j = 0 := second_zero P
  have hwσ : ∀ g j, w (P.σ g j) = w j := second_act P
  have k₁ := kernel_eq P.stable P.first (firstProjection M) w P.scale
    (fun j => (P.positive j).ne') P.invariant (first_diff M) (first_vec P) hzero hF
  have k₂ := kernel_eq P.stable P.second (secondProjection M) w (fun _ => 1)
    (fun _ => one_ne_zero) (fun _ _ => rfl) (second_diff M) (second_vec P) hzero hF
  have i₁ := image_eq P.stable P.first (firstProjection M) w P.scale P.invariant hwσ
    (first_diff M) (first_vec P) hzero
  have i₂ := image_eq P.stable P.second (secondProjection M) w (fun _ => 1)
    (fun _ _ => rfl) hwσ (second_diff M) (second_vec P) hzero
  simp only [one_smul] at i₂
  have hind := independent_reps P.stable w hF
  obtain ⟨hc, hi⟩ := diagonalIndex _ hind (fun u => P.scale u.val.out) (fun u => P.positive _)
  refine ⟨k₁, k₂, ?_⟩
  rw [i₁, i₂]
  refine ⟨hc.symm, hi.trans ?_⟩
  have hpre : orbit P.σ ⁻¹' {u | u.out ∈ P.U} = P.U := Set.ext fun j => out_mem P.σ P.stable j
  have hH := index_eq P Set.univ (S := H.first) (T := H.second)
    (by rw [Set.preimage_univ, Set.image_univ]; exact P.first.full)
    (by rw [Set.preimage_univ, Set.image_univ]; exact P.second.full)
  have hM := index_eq P {u | u.out ∈ P.U} (S := M.first) (T := M.second)
    (by rw [hpre]; exact P.first.base) (by rw [hpre]; exact P.second.base)
  have huniv : ∏ u : (Set.univ : Set (Quotient (orbitSetoid P.σ))), P.scale u.val.out =
      ∏ u : Quotient (orbitSetoid P.σ), P.scale u.out :=
    Fintype.prod_equiv (Equiv.Set.univ _) _ _ (fun _ => rfl)
  have hne : ∏ u : ({u | u.out ∈ P.U} : Set (Quotient (orbitSetoid P.σ))),
      P.scale u.val.out ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun u _ => (P.positive _).ne'
  rw [pairedScalar, hH, hM, huniv, eq_div_iff hne, mul_comm]
  exact Fintype.prod_subtype_mul_prod_subtype (fun u : Quotient (orbitSetoid P.σ) => u.out ∈ P.U)
    (fun u => P.scale u.out)

end Langlands.Endoscopy.Weighted
