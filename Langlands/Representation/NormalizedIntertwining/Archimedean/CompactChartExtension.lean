import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartDerivative

/-! # Extending finite compact charts by Iwasawa decomposition -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean LeviTensor
  Langlands.Global.ArchimedeanCompactBlocks

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  {π π' : Blocks F B} {s t : Fin B.length → ℂ}

private theorem inducingCharacter_compactLevi (s : Fin B.length → ℂ)
    (q : ∀ i, unitaryCompact F (B.size i)) :
    inducingCharacter B s (fun i => (q i).val) = 1 :=
  inducingCharacter_eq_one s (by
    rw [leviCompact, Subgroup.mem_pi]
    exact fun i _ => (q i).2)

/-- In the compact picture, left translation by a compact Levi element becomes right
  translation of the Levi slice. -/
theorem compactRestriction_compactLevi_mul (f : inducedKFinite π s)
    (q : ∀ i, unitaryCompact F (B.size i)) (k : unitaryCompact F N) (m : B.Levi F) :
    compactRestriction f (compactLeviEmbedding F B q * k) m =
      compactRestriction f k (m * fun i => (q i).val) := by
  change (inducingCharacter B s m)⁻¹ *
      f.val (B.leviEmbedding F m * (B.leviEmbedding F (fun i => (q i).val) * k.val)) =
    (inducingCharacter B s (m * fun i => (q i).val))⁻¹ *
      f.val (B.leviEmbedding F (m * fun i => (q i).val) * k.val)
  rw [inducingCharacter_mul, inducingCharacter_compactLevi, mul_one, map_mul, mul_assoc]

/-- A compact Levi covariant chart given by finitely many left evaluations of a
  smooth compact-finite function and fixed Levi product functions extends to an induced
  vector. -/
theorem exists_inducedKFinite_of_finite_chart (κ : CompactFactor F N)
    {f : Langlands.GeneralLinear N F → ℂ}
    (hf : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ f)
    (hK : f ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N))
    {ι : Type} [Fintype ι] (x : ι → Langlands.GeneralLinear N F) (e : ι → B.Levi F → ℂ)
    (he : ∀ i, e i ∈ leviProduct π')
    (φ : unitaryCompact F N → B.Levi F → ℂ)
    (hφ : ∀ k, φ k = ∑ i, f (x i * k) • e i)
    (hcov : ∀ (q : ∀ i, unitaryCompact F (B.size i)) k m,
      φ (compactLeviEmbedding F B q * k) m = φ k (m * fun i => (q i).val)) :
    ∃ g : inducedKFinite π' t, ∀ k, compactRestriction g k = φ k := by
  let kPart (g : Langlands.GeneralLinear N F) : unitaryCompact F N :=
    ⟨κ.part g, κ.part_mem g⟩
  let E (g : Langlands.GeneralLinear N F) : ℂ :=
    inducingCharacter B t (κ.leviPart B g) * φ (kPart g) (κ.leviPart B g)
  have hPar (p : B.parabolic F) (k : unitaryCompact F N) :
      E ((p : Langlands.GeneralLinear N F) * k) =
        inducingCharacter B t (B.leviProjection F p) * φ k (B.leviProjection F p) := by
    let g : Langlands.GeneralLinear N F := p.val * k.val
    obtain ⟨q, hq, hk, hm⟩ := κ.exists_leviCompact_of_eq_mul B p k.2 (x := g) rfl
    let u (i : Fin B.length) : unitaryCompact F (B.size i) :=
      ⟨q i, mem_unitaryCompact_of_mem_leviCompact hq i⟩
    have hk' : kPart g = compactLeviEmbedding F B u * k := Subtype.ext hk
    change inducingCharacter B t (κ.leviPart B g) * φ (kPart g) (κ.leviPart B g) = _
    rw [hk', hm, hcov, inducingCharacter_mul, inducingCharacter_eq_one t (inv_mem hq),
      mul_one]
    change inducingCharacter B t (B.leviProjection F p) *
      φ k (B.leviProjection F p * q⁻¹ * q) = _
    rw [inv_mul_cancel_right]
  have hSlices (k : unitaryCompact F N) : slice B t E k = φ k := by
    funext m
    change (inducingCharacter B t m)⁻¹ * E ((B.leviInParabolic F m).val * k.val) = _
    rw [hPar, BlockShape.leviProjection_section, ← mul_assoc,
      inv_mul_cancel₀ (inducingCharacter_ne_zero t m), one_mul]
  have hI (u : Langlands.GeneralLinear N F) (hu : u ∈ B.unipotentSubgroup F)
      (g : Langlands.GeneralLinear N F) : E (u * g) = E g := by
    obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hu
    have hproj : B.leviProjection F p = 1 := MonoidHom.mem_ker.mp hp
    have hval : (B.parabolic F).subtype p * g =
        ((p * κ.parabolicPart B g : B.parabolic F) : Langlands.GeneralLinear N F) * kPart g := by
      rw [Subgroup.coe_mul, mul_assoc]
      exact congrArg (p.val * ·) (κ.parabolicPart_mul_part B g).symm
    rw [hval, hPar, map_mul, hproj, one_mul]
    rfl
  have hχ : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞
      (fun g => inducingCharacter B t (κ.leviPart B g)) := by
    let d (i : Fin B.length) := detCharacter F (B.size i) (t i + (blockHalfExponent B.size i : ℂ))
    refine κ.contMDiff_comp_leviPart_of_mem B
      (U := fun i => Submodule.span ℂ {d i}) (fun i v hv => ?_) ?_
    · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      exact contMDiff_const_mul_fun (contMDiff_detCharacter _ _) c
    · rw [inducingCharacter_eq_prodFun]
      exact prodFun_mem_leviSpan fun i => Submodule.mem_span_singleton_self (d i)
  have hE : ContMDiff (matrixModel F N) 𝓘(ℝ, ℂ) ∞ E := by
    have hform : E = fun g => inducingCharacter B t (κ.leviPart B g) *
        ∑ i, f (x i * κ.part g) * e i (κ.leviPart B g) := by
      funext g
      simp only [E, hφ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, kPart]
    rw [hform]
    exact contMDiff_mul_fun hχ (contMDiff_finsetSum fun i _ =>
      contMDiff_mul_fun (κ.contMDiff_comp_mul_part hf (x i))
        (κ.contMDiff_comp_leviPart_of_mem B (fun j => (π' j).smooth) (he i)))
  let T : (Langlands.GeneralLinear N F → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear N F → ℂ) :=
    { toFun := fun v g => inducingCharacter B t (κ.leviPart B g) *
        ∑ i, v (x i * κ.part g) * e i (κ.leviPart B g)
      map_add' := by
        intro v w
        funext g
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := by
        intro c v
        funext g
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        exact mul_left_comm _ _ _ }
  have hTK (k : unitaryCompact F N) :
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k.val E =
        T (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k.val f) := by
    funext g
    change E (g * k.val) = _
    have hg : g * k.val =
        (κ.parabolicPart B g : Langlands.GeneralLinear N F) * (kPart g * k).val := by
      rw [Subgroup.coe_mul, ← mul_assoc, κ.parabolicPart_mul_part]
    rw [hg, hPar, hφ]
    change inducingCharacter B t (κ.leviPart B g) *
        (∑ i, f (x i * (kPart g * k).val) • e i) (κ.leviPart B g) =
      inducingCharacter B t (κ.leviPart B g) *
        ∑ i, f (x i * κ.part g * k.val) * e i (κ.leviPart B g)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Subgroup.coe_mul, kPart, mul_assoc]
  have hEK : E ∈ kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F))
      (unitaryCompact F N) := by
    let W := Submodule.span ℂ (Set.range fun k : unitaryCompact F N =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear N F) k.val f)
    have : FiniteDimensional ℂ W := (mem_kFiniteVectors_iff _ _ _).mp hK
    rw [mem_kFiniteVectors_iff]
    refine Submodule.finiteDimensional_of_le (S₂ := W.map T) (Submodule.span_le.mpr ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨k, rfl⟩, (hTK k).symm⟩
  have hES (k : unitaryCompact F N) : slice B t E k ∈ leviProduct π' := by
    rw [hSlices, hφ]
    exact Submodule.sum_mem _ fun i _ => (leviProduct π').smul_mem _ (he i)
  exact ⟨⟨E, mem_inducedKFinite_of_compact_slices κ hE hEK hI hES⟩, hSlices⟩

end Langlands.NormalizedIntertwining.Archimedean
