import Langlands.Endoscopy.GenericIntertwining.FlatInduction
import Langlands.Group.LeftQuotientInversion
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction
import Langlands.Representation.CuspidalSupport.GroupTransport

/-! # Construction of flat sections by an additive height -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] {D : Parabolic G} {K : Subgroup G}

private theorem exists_height (hP : IsClosed (D.P : Set G)) (hc : IsCompact (K : Set G))
    (hd : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (b : D.P → ℝ) (hb : Continuous b) (hm : ∀ p q, b (p * q) = b p + b q) :
    ∃ t : G → ℝ, ∀ (p : D.P) (k : K), t (p.val * k.val) = b p := by
  let L := K.comap D.P.subtype
  have hL : IsCompact (L : Set D.P) := hP.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  obtain ⟨m, hmem, hmax⟩ := hL.exists_isMaxOn ⟨1, L.one_mem⟩ hb.continuousOn
  have le (q : D.P) (hq : q ∈ L) : b q ≤ 0 := by
    have h : b (m * q) ≤ b m := hmax (L.mul_mem hmem hq)
    rw [hm] at h
    exact (add_le_iff_nonpos_right _).mp h
  have inv (q : D.P) : b q⁻¹ + b q = 0 := by
    have he := hm 1 1
    rw [one_mul] at he
    rw [← hm, inv_mul_cancel]
    linarith
  choose p k hpk using hd
  refine ⟨fun g => b (p g), ?_⟩
  intro q l
  let g := q.val * l.val
  have hq : q⁻¹ * p g ∈ L := by
    change q.val⁻¹ * (p g).val ∈ K
    have eq : q.val⁻¹ * (p g).val = l.val * (k g).val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc]
      exact (eq_mul_inv_iff_mul_eq.mpr (hpk g).symm)
    rw [eq]
    exact K.mul_mem l.property (K.inv_mem (k g).property)
  have hp := le _ hq
  have hn := le _ (L.inv_mem hq)
  have he := inv (q⁻¹ * p g)
  have hz : b (q⁻¹ * p g) = 0 := by linarith
  rw [hm] at hz
  exact add_left_cancel (hz.trans (inv q).symm)

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

theorem Parabolic.ind_admissible_of_compact_cover (D : Parabolic G)
    (hp : Continuous D.split.projection) (hc : IsCompact (K : Set G))
    (hd : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (σ : Representation ℂ D.M V) (ha : IsAdmissible σ) : IsAdmissible (D.ind σ) := by
  let _ : CompactSpace (Induction.LeftQuotient D.P) :=
    Induction.compactSpace_leftQuotient_of_compact_representatives D.P hc fun g => by
      obtain ⟨p, k, h⟩ := hd g
      exact ⟨p, p.property, k, k.property, h⟩
  exact Aubert.General.smoothInduced_inducingRepresentation_isAdmissible
    D.split D.closed hp (SmoothRep.of σ ha.1) ha

/-- Extend a section at any point of the line by keeping its restriction to `K` fixed. -/
theorem Parabolic.exists_flat_of_line (D : Parabolic G)
    (hP : IsClosed (D.P : Set G)) (hp : Continuous D.split.projection)
    (hc : IsCompact (K : Set G)) (ho : IsOpen (K : Set G))
    (hd : ∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val)
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ)
    (hπ : ∀ (s : ℂ) (m : D.M), π s m = Complex.exp (s * a m) • π 0 m)
    (ha : Continuous a) (hm : ∀ m m' : D.M, a (m * m') = a m + a m')
    (z : ℂ) (f : D.sections (π z)) : ∃ F, Flat D K π F ∧ F z = f := by
  let b : D.P → ℝ := fun p => a (D.split.projection p)
  have hb (p q : D.P) : b (p * q) = b p + b q := by
    simp only [b, map_mul, hm]
  obtain ⟨t, ht⟩ := exists_height hP hc hd b (ha.comp hp) hb
  have hleft (p : D.P) (x : G) : t (p.val * x) = b p + t x := by
    obtain ⟨q, k, rfl⟩ := hd x
    rw [ht, ← mul_assoc, ← Subgroup.coe_mul, ht, hb]
  have hright (x : G) (k : K) : t (x * k.val) = t x := by
    obtain ⟨q, l, rfl⟩ := hd x
    rw [ht, mul_assoc, ← Subgroup.coe_mul, ht]
  have hzero (k : K) : t k = 0 := by
    have h := ht 1 k
    have h1 := hb 1 1
    rw [one_mul] at h1
    have hb1 : b 1 = 0 := by linarith
    simpa only [Subgroup.coe_one, one_mul, hb1] using h
  let φ (s : ℂ) (x : G) : V := Complex.exp ((s - z) * t x) • D.eval (π z) f x
  let ρ (s : ℂ) := twist D.half.toMonoidHom ((π s).comp D.split.projection)
  have cov (s : ℂ) (p : D.P) (x : G) : φ s (p.val * x) = ρ s p (φ s x) := by
    have hf : D.eval (π z) f (p.val * x) = ρ z p (D.eval (π z) f x) := f.1.2 p x
    dsimp only [φ]
    rw [hleft, hf, map_smul]
    change _ • ((D.half.toMonoidHom p : ℂ) • π z (D.split.projection p) _) =
      _ • ((D.half.toMonoidHom p : ℂ) • π s (D.split.projection p) _)
    rw [hπ z, hπ s, LinearMap.smul_apply, LinearMap.smul_apply]
    simp only [b, smul_smul, Complex.ofReal_add]
    congr 1
    rw [mul_left_comm, ← Complex.exp_add, mul_left_comm (Complex.exp _), ← Complex.exp_add]
    congr 2
    ring
  obtain ⟨H, hH⟩ := f.property
  let J : OpenSubgroup G := H ⊓ ⟨K, ho⟩
  have fix (s : ℂ) (j : J) (x : G) : φ s (x * j.val) = φ s x := by
    obtain ⟨hj, hk⟩ := OpenSubgroup.mem_inf.mp j.property
    have hf : D.eval (π z) f (x * j.val) = D.eval (π z) f x :=
      congrArg (fun F => F.1 x) (hH ⟨j, hj⟩)
    dsimp only [φ]
    rw [hright x ⟨j, hk⟩, hf]
  refine ⟨fun s => Induction.smoothFunctionOf D.P (ρ s) (φ s) (cov s) J (fix s), ?_, ?_⟩
  · intro s k hk
    change φ s k = φ 0 k
    simp [φ, hzero ⟨k, hk⟩]
  · apply Subtype.ext
    apply Subtype.ext
    funext x
    change φ z x = D.eval (π z) f x
    simp [φ]

theorem flatInduction : FlatInductionStatement.{u,v} := by
  intro G _ _ _ _ V _ _ D K w π a hP hp hc ho hd hπ ha hm hadm
  refine ⟨D.ind_admissible_of_compact_cover hp hc hd _ hadm,
    D.ind_admissible_of_compact_cover hp hc hd _
      (isAdmissible_comp_continuousMulEquiv _ w.levi.symm hadm),
    D.exists_flat_of_line hP hp hc ho hd π a hπ ha hm, ?_⟩
  apply D.exists_flat_of_line hP hp hc ho hd _ (fun m => a (w.levi.symm m))
  · exact fun s m => hπ s (w.levi.symm m)
  · exact ha.comp w.levi.symm.continuous
  · intro m m'
    rw [map_mul, hm]

end Langlands.Endoscopy.GenericIntertwining
