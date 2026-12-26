import Langlands.Stabilization.Local.CompactExtension
import Langlands.HarmonicAnalysis.CompactQuotientCharacters
import Langlands.Representation.Archimedean.CompactRepresentativeDensity
import Langlands.Group.LieKolchin.CommonEigenvector
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Separation and extension of compact abelian characters -/

noncomputable section
namespace Langlands.Stabilization.Local.CompactExtension

open MeasureTheory CompactRepresentativeWeights FiniteVectors

universe u v

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G]

omit [IsTopologicalGroup G] [T2Space G] in
private theorem character_norm (f : G →* ℂ) (hf : Continuous f) (g : G) : ‖f g‖ = 1 := by
  obtain ⟨b, _, hb⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  have hpos : 0 < ‖f b‖ := lt_of_lt_of_le zero_lt_one (by
    simpa using (show ‖f 1‖ ≤ ‖f b‖ from hb (Set.mem_univ 1)))
  have bound (a : G) : ‖f a‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpos
    rw [one_mul, ← norm_mul, ← map_mul]
    exact hb (Set.mem_univ _)
  refine le_antisymm (bound g) ?_
  calc
    1 = ‖f g‖ * ‖f g⁻¹‖ := by rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]
    _ ≤ ‖f g‖ * 1 := mul_le_mul_of_nonneg_left (bound _) (norm_nonneg _)
    _ = _ := mul_one _

private def asCircle (f : G →* ℂ) (hf : Continuous f) : PontryaginDual G :=
  (show G →ₜ* Circle from {
    toFun := fun g => ⟨f g, mem_sphere_zero_iff_norm.mpr (character_norm f hf g)⟩
    map_one' := Circle.ext (map_one f)
    map_mul' := fun a b => Circle.ext (map_mul f a b)
    continuous_toFun := hf.subtype_mk _ })

omit [T2Space G] in
/-- A fixed vector in the image of a translation difference vanishes. -/
private theorem fixed_difference {g : G} {f v : C(G, ℂ)}
    (hd : leftRegular g f - f = v) (hv : leftRegular g v = v) : v = 0 := by
  have hp (n : ℕ) : leftRegular (g ^ n) f = n • v + f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_add, map_nsmul,
        hv, eq_add_of_sub_eq hd, succ_nsmul, add_assoc]
  by_contra hne
  have hvpos := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖f‖ + ‖f‖) / ‖v‖)
  have hbound : ‖leftRegular (g ^ n) f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    exact fun a => f.norm_coe_le_norm _
  apply (not_le.mpr ((div_lt_iff₀ hvpos).mp hn))
  have H : ‖n • v‖ = (n : ℝ) * ‖v‖ := by
    rw [← Nat.cast_smul_eq_nsmul ℂ, norm_smul, Complex.norm_natCast]
  rw [← H, eq_sub_of_add_eq (hp n).symm]
  exact (norm_sub_le _ _).trans (add_le_add_left hbound _)

private def difference (g : G) :
    (leftRegular (K := G)).IntertwiningMap leftRegular where
  toLinearMap := leftRegular g - LinearMap.id
  isIntertwining' a := by
    apply LinearMap.ext
    intro f
    change leftRegular g (leftRegular a f) - leftRegular a f =
      leftRegular a (leftRegular g f - f)
    rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      mul_comm g a]

private theorem separating_weight (g : G) (hg : g ≠ 1) :
    ∃ f : C(G, ℂ), IsFiniteVector leftRegular f ∧ difference g f ≠ 0 := by
  let _ : MeasurableSpace G := borel G
  let _ : BorelSpace G := ⟨rfl⟩
  have hd := Archimedean.dense_finiteWeights_of_haar (Measure.haar (G := G))
  have heval (x : G) : Continuous (fun f : C(G, ℂ) => f x) := by fun_prop
  have hopen : IsOpen {f : C(G, ℂ) | f 1 ≠ f g} :=
    (isClosed_eq (heval 1) (heval g)).isOpen_compl
  obtain ⟨r, hr, hr', _⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton (X := G) (x := 1)) (isClosed_singleton (x := g))
    (Set.disjoint_singleton.mpr hg.symm)
  have hne : ({f : C(G, ℂ) | f 1 ≠ f g} : Set C(G, ℂ)).Nonempty := by
    refine ⟨⟨fun x => r x, Complex.continuous_ofReal.comp r.continuous⟩, ?_⟩
    change (r 1 : ℂ) ≠ (r g : ℂ)
    rw [hr (Set.mem_singleton _), hr' (Set.mem_singleton _)]
    simp
  obtain ⟨f, hf, hdiff⟩ := hd.exists_mem_open hopen hne
  refine ⟨f, hf, fun he => hdiff ?_⟩
  change leftRegular g f - f = 0 at he
  simpa only [leftRegular_apply, inv_mul_cancel] using DFunLike.congr_fun (sub_eq_zero.mp he) g

private theorem separating_eigenfunction (g : G) (hg : g ≠ 1) :
    ∃ v : C(G, ℂ), v ≠ 0 ∧ leftRegular g v ≠ v ∧
      ∀ a : G, ∃ c : ℂ, leftRegular a v = c • v := by
  obtain ⟨f, hf, hne⟩ := separating_weight g hg
  let W := orbitSubrepresentation leftRegular (difference g f)
  let _ : Module.Finite ℂ W.toSubmodule := hf.map (difference g)
  let _ : Nontrivial W.toSubmodule :=
    ⟨⟨⟨difference g f, self_mem_orbitSpan _ _⟩, 0, fun h => hne (congrArg Subtype.val h)⟩⟩
  obtain ⟨v, hv, he⟩ := LieKolchin.exists_common_eigenvector W.toRepresentation
    (fun a b => by rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm a b])
  have hv' : v.val ≠ 0 := fun h => hv (Subtype.ext h)
  refine ⟨v.val, hv', ?_, fun a => ?_⟩
  · have hm : v.val ∈ orbitSpan leftRegular (difference g f) := v.property
    rw [← map_orbitSpan] at hm
    obtain ⟨b, _, hb⟩ := hm
    exact fun heq => hv' (fixed_difference (f := b) hb heq)
  · obtain ⟨c, hc⟩ := he a
    exact ⟨c, congrArg Subtype.val hc⟩

/-- Continuous circle-valued characters distinguish every nonidentity element. -/
theorem separates (g : G) (hg : g ≠ 1) : ∃ χ : PontryaginDual G, χ g ≠ 1 := by
  obtain ⟨v, hv, hg', he⟩ := separating_eigenfunction g hg
  choose c hc using he
  let f : G →* ℂ := {
    toFun := c
    map_one' := smul_left_injective ℂ hv (by
      change c 1 • v = (1 : ℂ) • v
      rw [← hc, map_one, one_smul]
      rfl)
    map_mul' := fun a b => smul_left_injective ℂ hv (by
      change c (a * b) • v = (c a * c b) • v
      rw [← hc, map_mul, Module.End.mul_apply, hc b, map_smul, hc a, smul_smul, mul_comm]) }
  obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
    by_contra! hn
    exact hv (ContinuousMap.ext hn)
  have hf : Continuous f := by
    have eq : (⇑f) = fun a => v (a⁻¹ * t) / v t := by
      funext a
      apply (eq_div_iff ht).mpr
      exact (DFunLike.congr_fun (hc a) t).symm
    rw [eq]
    exact (v.continuous.comp (continuous_inv.mul continuous_const)).div_const _
  refine ⟨asCircle f hf, fun h => hg' ?_⟩
  have h1 : c g = 1 := congrArg (fun z : Circle => (z : ℂ)) h
  rw [hc, h1, one_smul]

private def complexCharacter (χ : PontryaginDual G) : G →ₜ* ℂˣ where
  toMonoidHom := (Circle.coeHom.comp (show G →ₜ* Circle from χ).toMonoidHom).toHomUnits
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_subtype_val.comp χ.continuous,
      (continuous_subtype_val.comp χ.continuous).comp continuous_inv⟩

theorem extend : Statement.{u,v} := by
  intro G _ _ _ _ _ H _ _ _ _ _ i χ
  constructor
  · rintro ⟨ψ, rfl⟩ h hh
    change ψ (i h) = 1
    rw [hh, map_one]
  intro hk
  let D := i.toMonoidHom.ker
  let _ : IsClosed (D : Set H) := isClosed_eq i.continuous (continuous_const (y := 1))
  let R := (PontryaginDual.map i).toMonoidHom.range
  let η := asCircle ((Units.coeHom ℂ).comp χ.toMonoidHom)
    (Units.continuous_val.comp χ.continuous)
  have hm : η ∈ R := by
    apply HarmonicAnalysis.CompactQuotientCharacters.mem_of_separates_quotient D R
    · rintro _ ⟨ψ, rfl⟩ a ha
      change ψ (i a) = 1
      rw [show i a = 1 from ha, map_one]
    · intro a ha
      obtain ⟨ψ, hψ⟩ := separates (i a) ha
      exact ⟨_, ⟨ψ, rfl⟩, hψ⟩
    · intro a ha
      apply Circle.ext
      change (χ a : ℂ) = 1
      rw [hk a ha]
      rfl
  obtain ⟨ψ, hψ⟩ := hm
  refine ⟨complexCharacter ψ, ContinuousMonoidHom.ext fun a => Units.ext ?_⟩
  exact congrArg (fun ξ : PontryaginDual H => (ξ a : ℂ)) hψ

end Langlands.Stabilization.Local.CompactExtension
