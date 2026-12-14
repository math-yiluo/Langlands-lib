import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateImage
import Langlands.AbelianScheme.Tate.PrimeToPIntegralLatticeReflection
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.Absolute.FiniteIndexQuotientProperProof
import Langlands.GroupScheme.IntegralModel.SchematicClosureProof

/-! # An automorphism on the schematic image -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {k : Type} [Field k] {A B : AbelianScheme (Spec (.of k))}

private theorem restrict_integral (q : A ⟶ B) (j : B ⟶ A)
    (hq : Surjective (hom q)) (hj : IsClosedImmersion (hom j))
    (g : A ⟶ A) (h : (q ≫ j) ≫ g = g ≫ q ≫ j) :
    ∃ a : B ⟶ B, a ≫ j = j ≫ g := by
  have hr : Set.range (hom (j ≫ g)) ⊆ Set.range (hom j) := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (hom q).surjective y
    refine ⟨hom (g ≫ q) x, ?_⟩
    change (hom (g ≫ q) ≫ hom j) x = (hom q ≫ hom (j ≫ g)) x
    rw [← hom_comp, ← hom_comp, Category.assoc, ← h, Category.assoc]
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ B.X.hom
  obtain ⟨d, hd⟩ := GroupScheme.FiniteIndexTransfer.exists_lift_of_range_subset
    (hom j) (hom (j ≫ g)) hr
  let a : B.X ⟶ B.X := Over.homMk d (by
    rw [← Over.w (groupHom j).hom.hom, ← Category.assoc, hd, Over.w, Over.w])
  have ha : a ≫ (groupHom j).hom.hom = (groupHom (j ≫ g)).hom.hom :=
    Over.OverMorphism.ext hd
  have : Mono (groupHom j).hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (a ≫ (groupHom j).hom.hom) := by rw [ha]; infer_instance
  have : IsMonHom a := GroupScheme.IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono
    a (groupHom j).hom.hom
  exact ⟨Additive.ofMul (Grp.homMk a), congrArg Additive.ofMul (Grp.hom_ext _ _ ha)⟩

variable (p : ℕ) [Fact p.Prime]

private theorem cancel_inclusion (j : B ⟶ A) (hj : IsClosedImmersion (hom j))
    (x : HomP p B B) (hx : compP p B B A x (homToHomP p j) = 0) : x = 0 := by
  obtain ⟨n, hn, g, hg⟩ := Tate.exists_coprime_nsmul_eq p x
  have hg0 : g ≫ j = 0 := by
    apply Tate.homToHomP_injective p
    rw [← compP_homToHomP, ← hg, map_zero, map_nsmul, LinearMap.smul_apply, hx, smul_zero]
  have hg' : g = 0 := by
    apply Additive.toMul.injective
    apply Grp.hom_ext
    apply Over.OverMorphism.ext
    apply (cancel_mono (hom j)).mp
    change hom g ≫ hom j = hom (0 : B ⟶ B) ≫ hom j
    rw [← hom_comp, ← hom_comp, hg0, Limits.zero_comp]
  rw [hg', map_zero, ← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p)] at hg
  exact (PrimeLocalIntegers.isUnit_natCast p hn).smul_eq_zero.mp hg

private theorem restrict_local (q : A ⟶ B) (j : B ⟶ A) (hq : Surjective (hom q))
    (hj : IsClosedImmersion (hom j)) (v : EndP p A)
    (hv : Commute (endPToEnd0 p A v) (endToEnd0 A (CategoryTheory.End.of (q ≫ j)))) :
    ∃ w : EndP p B, compP p B B A w.asHom (homToHomP p j) =
      compP p B A A (homToHomP p j) v.asHom := by
  obtain ⟨n, hn, g, hg⟩ := Tate.exists_coprime_nsmul_eq p v.asHom
  have he : endToEnd0 A (CategoryTheory.End.of g) = n • endPToEnd0 p A v := by
    apply CategoryTheory.End.ext
    change homToHom0 g = n • homPToHom0 p A A v.asHom
    rw [← homPToHom0_homToHomP p, ← hg, map_nsmul]
  have h : (q ≫ j) ≫ g = g ≫ q ≫ j := by
    have H : Commute (endToEnd0 A (CategoryTheory.End.of g))
        (endToEnd0 A (CategoryTheory.End.of (q ≫ j))) := by
      rw [he]
      exact hv.smul_left n
    have h' : comp0 A A A (homToHom0 (q ≫ j)) (homToHom0 g) =
        comp0 A A A (homToHom0 g) (homToHom0 (q ≫ j)) := congrArg CategoryTheory.End.asHom H.eq
    rw [comp0_homToHom0, comp0_homToHom0] at h'
    exact Tate.ofHom_injective_of_multiplicationIsogeny h'
  obtain ⟨a, ha⟩ := restrict_integral q j hq hj g h
  obtain ⟨c, hc⟩ := PrimeLocalIntegers.isUnit_natCast p hn
  refine ⟨CategoryTheory.End.of ((↑c⁻¹ : PrimeLocalIntegers p) • homToHomP p a), ?_⟩
  change compP p B B A ((↑c⁻¹ : PrimeLocalIntegers p) • homToHomP p a) (homToHomP p j) = _
  rw [map_smul, LinearMap.smul_apply, compP_homToHomP, ha, ← compP_homToHomP, ← hg,
    ← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p), ← hc, map_smul, smul_smul, Units.inv_mul,
    one_smul]

private theorem restrict_product (j : B ⟶ A) (hj : IsClosedImmersion (hom j))
    (v v' : EndP p A) (w w' : EndP p B) (h : v * v' = 1)
    (hw : compP p B B A w.asHom (homToHomP p j) = compP p B A A (homToHomP p j) v.asHom)
    (hw' : compP p B B A w'.asHom (homToHomP p j) = compP p B A A (homToHomP p j) v'.asHom) :
    w * w' = 1 := by
  have hv : compP p A A A v'.asHom v.asHom = idP p A := congrArg CategoryTheory.End.asHom h
  apply CategoryTheory.End.ext
  change compP p B B B w'.asHom w.asHom = idP p B
  apply sub_eq_zero.mp
  apply cancel_inclusion p j hj
  rw [map_sub, LinearMap.sub_apply, compP_assoc, hw, ← compP_assoc, hw', compP_assoc, hv,
    compP_idP, idP_compP, sub_self]

theorem virtualStableImage (p : ℕ) [Fact p.Prime] {k : Type} [Field k]
    {A B : AbelianScheme (Spec (.of k))} (q : A ⟶ B) (j : B ⟶ A) (u : (EndP p A)ˣ) :
    VirtualStableImageStatement p q j u := by
  intro hq hj hu
  have hv : Commute (endPToEnd0 p A (↑u⁻¹)) (endToEnd0 A (CategoryTheory.End.of (q ≫ j))) := by
    change Commute ((↑((Units.map (endPToEnd0 p A).toMonoidHom u)⁻¹)) : End0 A) _
    exact Commute.units_inv_left hu
  obtain ⟨w, hw⟩ := restrict_local p q j hq hj u hu
  obtain ⟨w', hw'⟩ := restrict_local p q j hq hj (↑u⁻¹) hv
  refine ⟨⟨w, w', restrict_product p j hj _ _ _ _ u.val_inv hw hw',
    restrict_product p j hj _ _ _ _ u.inv_val hw' hw⟩, ?_⟩
  have he := congrArg (homPToHom0 p B A) hw
  rw [homPToHom0_compP, homPToHom0_compP, homPToHom0_homToHomP] at he
  exact he

end Langlands.Shimura.PEL.KottwitzPointCount
