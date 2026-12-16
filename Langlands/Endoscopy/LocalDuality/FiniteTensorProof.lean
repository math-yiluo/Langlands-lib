import Langlands.Endoscopy.LocalDuality.FiniteTensor
import Langlands.Cohomology.Tate.Coinduced
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-! # A normalized description of tensor cohomology in degree one

The free tensor cup gives an upper bound on the size of the target. Evaluation
against dual cocycles separates the source elements in the cochain formula.
-/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open CategoryTheory Tate groupCohomology Representation
open scoped MonoidalCategory TensorProduct

universe u

namespace FiniteTensor

variable {G : Type u} [Group G] [Fintype G]
  (A D : Rep.{u} IntegralScalar.{u} G)

set_option backward.isDefEq.respectTransparency false

omit [Fintype G] in
private lemma finite_torsion [Module.Finite IntegralScalar.{u} D] :
    Finite (TorsionCoinvariants (integralAction D)) := by
  let : Module.Finite ℤ D := Module.Finite.trans IntegralScalar.{u} D
  exact Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion

private lemma norm_zero [Module.Free IntegralScalar.{u} D]
    (ξ : TorsionCoinvariants (integralAction D)) (x : D)
    (hx : Coinvariants.mk (integralAction D) x = ξ.val) :
    (∑ g : G, D.ρ g x) = 0 := by
  let : Module.Free ℤ D := Module.Free.trans (S := IntegralScalar.{u})
  let N := Coinvariants.lift (integralAction D) D.ρ.norm.toAddMonoidHom.toIntLinearMap
    (fun g => LinearMap.ext fun y => D.ρ.norm_self_apply g y)
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp ξ.property
  change (n.val : ℤ) • ξ.val = 0 at hn
  have h := congrArg N hn
  rw [map_zsmul, map_zero, ← hx] at h
  have hzero : D.ρ.norm x = 0 := (smul_eq_zero.mp h).resolve_left
    (nonZeroDivisors.ne_zero n.property)
  simpa only [Representation.norm, LinearMap.sum_apply] using hzero

private lemma torsion_of_norm_zero (x : D) (hx : D.ρ.norm x = 0) :
    Coinvariants.mk (integralAction D) x ∈ Submodule.torsion ℤ _ := by
  apply (Submodule.mem_torsion_iff _).mpr
  refine ⟨⟨(Fintype.card G : ℤ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
  change (Fintype.card G : ℤ) • Coinvariants.mk (integralAction D) x = 0
  have h := congrArg (Coinvariants.mk (integralAction D)) hx
  have he (g : G) : Coinvariants.mk (integralAction D) (D.ρ g x) =
      Coinvariants.mk (integralAction D) x := Coinvariants.mk_self_apply _ g x
  simpa only [Representation.norm, LinearMap.sum_apply, map_sum, he, Finset.sum_const,
    Finset.card_univ, map_zero, natCast_zsmul] using h

attribute [-instance] ULift.module in
/-- The coefficient description at the splice gives the required size bound.
One inclusion of the two augmentation submodules suffices. -/
private lemma cover_minus_one [Module.Free IntegralScalar.{u} D] :
    ∃ f : TorsionCoinvariants (integralAction D) → tateCohomology D (-1),
      Function.Surjective f := by
  let S := minusOneShortComplex D
  let e := (ShortComplex.homologyMapIso (minusOneShortComplexIso D) ≪≫
    S.moduleCatHomologyIso).toLinearEquiv
  choose r hr using fun ξ : TorsionCoinvariants (integralAction D) =>
    Coinvariants.mk_surjective (integralAction D) ξ.val
  let k : TorsionCoinvariants (integralAction D) → LinearMap.ker S.g.hom :=
    fun ξ => ⟨r ξ, show D.ρ.norm (r ξ) = 0 by
      simpa only [Representation.norm, LinearMap.sum_apply] using norm_zero D ξ (r ξ) (hr ξ)⟩
  let q := (LinearMap.range S.moduleCatToCycles).mkQ
  suffices h : Function.Surjective (q ∘ k) from
    ⟨e.symm ∘ (q ∘ k), e.symm.surjective.comp h⟩
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range S.moduleCatToCycles) y
  let ξ : TorsionCoinvariants (integralAction D) :=
    ⟨Coinvariants.mk (integralAction D) x.val, torsion_of_norm_zero D x.val x.property⟩
  refine ⟨ξ, (Submodule.Quotient.eq _).mpr ?_⟩
  have h : r ξ - x.val ∈ Coinvariants.ker (integralAction D) :=
    (Coinvariants.mk_eq_iff _).mp (hr ξ)
  have h' : r ξ - x.val ∈ Coinvariants.ker D.ρ :=
    Submodule.span_le_restrictScalars ℤ IntegralScalar.{u}
      (Set.range fun p : G × D => D.ρ p.1 p.2 - p.2) h
  rw [← groupHomology.range_d₁₀_eq_coinvariantsKer D] at h'
  obtain ⟨v, hv⟩ := h'
  exact ⟨v, Subtype.ext hv⟩

private lemma size_bound [Module.Free IntegralScalar.{u} D] [Module.Finite IntegralScalar.{u} D]
    (cup : FreeTensorCupStatement.{u}) (α : H2 A) (hα : IsTateClass A α) :
    Finite (H1 (A ⊗ D)) ∧
      Nat.card (H1 (A ⊗ D)) ≤ Nat.card (TorsionCoinvariants (integralAction D)) := by
  let : Finite (TorsionCoinvariants (integralAction D)) := finite_torsion D
  obtain ⟨f, hf⟩ := cover_minus_one D
  let e := ((TateCohomology.isoGroupCohomology 1).app (A ⊗ D)).toLinearEquiv
  have h := e.surjective.comp ((cup G A D α hα (-1)).2.comp hf)
  exact ⟨Finite.of_surjective _ h, Nat.card_le_card_of_surjective _ h⟩

section Evaluation

variable {R : Type u} [CommRing R] (B E : Rep.{u} R G)
  (b : G → E →ₗ[R] R) (hb : IsDualCocycle E b)

include hb
omit [Fintype G]

private lemma contract_mul (g h : G) (v : B ⊗[R] E) :
    contractRight B E (b (g * h)) ((B ⊗ E).ρ g v) =
      contractRight B E (b g) ((B ⊗ E).ρ g v) + B.ρ g (contractRight B E (b h) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul w x =>
    change b (g * h) (E.ρ g x) • B.ρ g w =
      b g (E.ρ g x) • B.ρ g w + B.ρ g (b h x • w)
    rw [hb, add_smul, map_smul]
    simp
  | add v w hv hw => simp only [map_add, hv, hw, add_add_add_comm]

/-- If two tensor cocycles differ by the coboundary of `v`, their evaluations
also differ by a coboundary. -/
private lemma evaluation_eq (z z' : cocycles₁ (B ⊗ E)) (hz : H1π _ z = H1π _ z')
    (c c' : cocycles₂ B) (hc : c.val = evaluationCup B E b z.val)
    (hc' : c'.val = evaluationCup B E b z'.val) : H2π B c = H2π B c' := by
  obtain ⟨v, hv⟩ := (H1π_eq_iff _ _).mp hz
  let k : G → B := fun g => -contractRight B E (b g) ((B ⊗ E).ρ g v)
  refine (H2π_eq_iff _ _).mpr ⟨k, ?_⟩
  funext ⟨g, h⟩
  change B.ρ g (k h) - k (g * h) + k g = c.val (g, h) - c'.val (g, h)
  have hd : (B ⊗ E).ρ h v - v = z.val h - z'.val h := congrFun hv h
  rw [hc, hc']
  dsimp only [evaluationCup]
  rw [← map_sub (contractRight B E (b g)), ← map_sub ((B ⊗ E).ρ g), ← hd]
  dsimp only [k]
  rw [map_mul, Module.End.mul_apply, contract_mul B E b hb, map_neg, map_sub, map_sub]
  abel

end Evaluation

private abbrev rat : IntegralScalar.{u} →+* ℚ :=
  (Int.castRingHom ℚ).comp integralScalarEquiv.toRingHom

private lemma rat_injective : Function.Injective rat.{u} := by
  intro m n h
  apply integralScalarEquiv.injective
  exact_mod_cast (show (integralScalarEquiv m : ℚ) = (integralScalarEquiv n : ℚ) from h)

omit [Fintype G] in
private lemma lift_character [Module.Free IntegralScalar.{u} D]
    (χ : CharacterModule (Coinvariants (integralAction D))) :
    ∃ L : D →ₗ[ℤ] ℚ, ∀ x, (L x : AddCircle (1 : ℚ)) = χ (Coinvariants.mk (integralAction D) x) := by
  let : Module.Free ℤ D := Module.Free.trans (S := IntegralScalar.{u})
  let π := (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ))).toIntLinearMap
  let f := (χ : Coinvariants (integralAction D) →+ AddCircle (1 : ℚ)).toIntLinearMap
  obtain ⟨L, hL⟩ := Module.projective_lifting_property π
    (f.comp (Coinvariants.mk (integralAction D))) (QuotientAddGroup.mk'_surjective _)
  exact ⟨L, LinearMap.congr_fun hL⟩

omit [Fintype G] in
private lemma dual_of_lift (χ : CharacterModule (Coinvariants (integralAction D)))
    (L : D →ₗ[ℤ] ℚ)
    (hL : ∀ x, (L x : AddCircle (1 : ℚ)) = χ (Coinvariants.mk (integralAction D) x)) :
    ∃ b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}, IsDualCocycle D b ∧
      ∀ g x, rat (b g x) = L (D.ρ g⁻¹ x) - L x := by
  have hi (g : G) (x : D) : ∃ n : IntegralScalar.{u}, rat n = L (D.ρ g⁻¹ x) - L x := by
    have he : ((L (D.ρ g⁻¹ x) - L x : ℚ) : AddCircle (1 : ℚ)) = 0 := by
      rw [AddCircle.coe_sub, hL, hL, sub_eq_zero]
      exact congrArg χ (Coinvariants.mk_self_apply (integralAction D) g⁻¹ x)
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp he
    rw [zsmul_one] at hn
    exact ⟨ULift.up n, hn⟩
  choose n hn using hi
  let f (g : G) : D →+ IntegralScalar.{u} :=
    { toFun := n g
      map_zero' := rat_injective (by simp [hn])
      map_add' := fun x y => rat_injective (by
        rw [map_add, hn, hn, hn, map_add, map_add, map_add]
        abel) }
  let b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u} := fun g =>
    { (f g) with
      map_smul' := fun r x =>
        map_intCast_smul (f g) IntegralScalar.{u} IntegralScalar.{u} r.down x }
  have hb (g : G) (x : D) : rat (b g x) = L (D.ρ g⁻¹ x) - L x := hn g x
  refine ⟨b, ?_, hb⟩
  intro g h x
  apply rat_injective
  rw [map_add, hb, hb, hb, mul_inv_rev, map_mul, Module.End.mul_apply]
  abel

private lemma rat_dualSum (L : D →ₗ[ℤ] ℚ)
    (b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u})
    (hb : ∀ g x, rat (b g x) = L (D.ρ g⁻¹ x) - L x)
    (x : D) (hx : (∑ g : G, D.ρ g x) = 0) :
    rat (dualSum D b x) = (Fintype.card G : ℚ) * L x := by
  have h : ∑ g : G, D.ρ g⁻¹ x = 0 :=
    (Equiv.sum_comp (Equiv.inv G) (fun g => D.ρ g x)).trans hx
  simp only [dualSum, map_neg, map_sum, hb, Finset.sum_sub_distrib, ← map_sum L, h, map_zero,
    Finset.sum_const, Finset.card_univ, map_nsmul, nsmul_eq_mul, zero_sub, neg_neg]

/-- Restricting to the full subgroup detects multiples of the group order. -/
private lemma annihilator (α : H2 A) (hα : IsTateClass A α)
    (r : IntegralScalar.{u}) (hr : r.down • α = 0) :
    ∃ n : ℤ, rat r = (Fintype.card G : ℚ) * n := by
  let S : Subgroup G := ⊤
  let res := (groupCohomology.map (A := A) S.subtype (𝟙 _) 2).hom
  have hd : (addOrderOf (res α) : ℤ) ∣ r.down := by
    rw [addOrderOf_dvd_iff_zsmul_eq_zero, ← map_zsmul, hr, map_zero]
  have he : addOrderOf (res α) = Fintype.card G :=
    (hα S).2.1.trans ((Nat.card_congr Subgroup.topEquiv.toEquiv).trans Nat.card_eq_fintype_card)
  rw [he] at hd
  obtain ⟨n, hn⟩ := hd
  refine ⟨n, ?_⟩
  change (r.down : ℚ) = _
  exact_mod_cast hn

private lemma separate [Module.Free IntegralScalar.{u} D]
    (α : H2 A) (hα : IsTateClass A α) (x y : D)
    (hx : (∑ g : G, D.ρ g x) = 0) (hy : (∑ g : G, D.ρ g y) = 0)
    (h : ∀ b : G → D →ₗ[IntegralScalar.{u}] IntegralScalar.{u}, IsDualCocycle D b →
      (dualSum D b x).down • α = (dualSum D b y).down • α) :
    Coinvariants.mk (integralAction D) x = Coinvariants.mk (integralAction D) y := by
  apply sub_eq_zero.mp
  apply CharacterModule.eq_zero_of_character_apply
  intro χ
  obtain ⟨L, hL⟩ := lift_character D χ
  obtain ⟨b, hb, hrat⟩ := dual_of_lift D χ L hL
  obtain ⟨n, hn⟩ := annihilator A α hα (dualSum D b x - dualSum D b y)
    ((sub_smul (dualSum D b x).down (dualSum D b y).down α).trans (sub_eq_zero.mpr (h b hb)))
  rw [map_sub, rat_dualSum D L b hrat x hx, rat_dualSum D L b hrat y hy, ← mul_sub] at hn
  have he := mul_left_cancel₀ (show (Fintype.card G : ℚ) ≠ 0 by positivity) hn
  rw [map_sub, ← hL, ← hL, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  exact ⟨n, (zsmul_one n).trans he.symm⟩

private def tensorCocycle (hz : NormZeroCocycleStatement.{u}) (a : cocycles₂ A) (x : D)
    (hx : (∑ g : G, D.ρ g x) = 0) : cocycles₁ (A ⊗ D) :=
  ⟨normZeroCochain A D a x, (hz A D a x hx).1⟩

/-- The evaluation formula detects the coinvariant even for different choices
of the two-cocycle representing the Tate class. -/
private lemma detect [Module.Free IntegralScalar.{u} D] (hz : NormZeroCocycleStatement.{u})
    (α : H2 A) (hα : IsTateClass A α) (a a' : cocycles₂ A)
    (ha : H2π _ a = α) (ha' : H2π _ a' = α) (x y : D)
    (hx : (∑ g : G, D.ρ g x) = 0) (hy : (∑ g : G, D.ρ g y) = 0)
    (he : H1π _ (tensorCocycle A D hz a x hx) = H1π _ (tensorCocycle A D hz a' y hy)) :
    Coinvariants.mk (integralAction D) x = Coinvariants.mk (integralAction D) y := by
  apply separate A D α hα x y hx hy
  intro b hb
  obtain ⟨c, hc, ec⟩ := (hz A D a x hx).2 b hb
  obtain ⟨c', hc', ec'⟩ := (hz A D a' y hy).2 b hb
  have eq := evaluation_eq A D b hb _ _ he c c' hc hc'
  rw [ec, ec', ha, ha'] at eq
  rw [← Int.cast_smul_eq_zsmul IntegralScalar.{u}, ← Int.cast_smul_eq_zsmul IntegralScalar.{u}]
  exact eq

private lemma tensorCocycle_add (hz : NormZeroCocycleStatement.{u}) (a : cocycles₂ A)
    (x y : D) (hx : (∑ g : G, D.ρ g x) = 0) (hy : (∑ g : G, D.ρ g y) = 0)
    (hxy : (∑ g : G, D.ρ g (x + y)) = 0) :
    tensorCocycle A D hz a (x + y) hxy =
      tensorCocycle A D hz a x hx + tensorCocycle A D hz a y hy := by
  apply Subtype.ext
  funext g
  change normZeroCochain A D a (x + y) g = normZeroCochain A D a x g + normZeroCochain A D a y g
  simp only [normZeroCochain, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]

end FiniteTensor

open FiniteTensor

/-- The two finite cup statements give the unique isomorphism normalized by
the tensor cochain formula on every representative. -/
theorem finiteTensor : FiniteTensorStatement.{u} := by
  intro cup hz G _ _ A D _ _ α hα
  obtain ⟨hfin, hcard⟩ := size_bound A D cup α hα
  refine ⟨hfin, ?_⟩
  obtain ⟨a, ha⟩ := (ModuleCat.epi_iff_surjective (H2π A)).mp inferInstance α
  choose r hr using fun ξ : TorsionCoinvariants (integralAction D) =>
    Coinvariants.mk_surjective (integralAction D) ξ.val
  have hn (ξ) := norm_zero D ξ (r ξ) (hr ξ)
  let F := fun ξ => H1π _ (tensorCocycle A D hz a (r ξ) (hn ξ))
  have hinj : Function.Injective F := by
    intro ξ η he
    apply Subtype.ext
    rw [← hr ξ, ← hr η]
    exact detect A D hz α hα a a ha ha _ _ (hn ξ) (hn η) he
  have hbij : Function.Bijective F := (Nat.bijective_iff_injective_and_card F).mpr
    ⟨hinj, le_antisymm (Nat.card_le_card_of_injective F hinj) hcard⟩
  -- Surjectivity lets us compare any other representative to a chosen one.
  have value (a' : cocycles₂ A) (ha' : H2π A a' = α)
      (ξ : TorsionCoinvariants (integralAction D)) (x : D)
      (hx : Coinvariants.mk (integralAction D) x = ξ.val) :
      H1π _ (tensorCocycle A D hz a' x (norm_zero D ξ x hx)) = F ξ := by
    obtain ⟨η, hη⟩ := hbij.2 (H1π _ (tensorCocycle A D hz a' x (norm_zero D ξ x hx)))
    have h := detect A D hz α hα a a' ha ha' (r η) x (hn η) (norm_zero D ξ x hx) hη
    rw [hr η, hx] at h
    exact hη.symm.trans (congrArg F (Subtype.ext h))
  have hadd : ∀ ξ η, F (ξ + η) = F ξ + F η := by
    intro ξ η
    have h : Coinvariants.mk (integralAction D) (r ξ + r η) = (ξ + η).val := by
      rw [map_add, hr, hr]
      rfl
    rw [← value a ha (ξ + η) _ h, tensorCocycle_add A D hz a _ _ (hn ξ) (hn η), map_add]
  let e := AddEquiv.mk (Equiv.ofBijective F hbij) hadd
  refine ⟨e, ?_, ?_⟩
  · intro a' ha' ξ x hx
    exact ⟨norm_zero D ξ x hx, tensorCocycle A D hz a' x (norm_zero D ξ x hx), rfl,
      value a' ha' ξ x hx⟩
  · intro e' he'
    apply AddEquiv.ext
    intro ξ
    obtain ⟨z, hz', he⟩ := (he' a ha ξ (r ξ) (hr ξ)).2
    have h : z = tensorCocycle A D hz a (r ξ) (hn ξ) := Subtype.ext hz'
    rw [← he, h]
    rfl

end Langlands.Endoscopy.LocalDuality
