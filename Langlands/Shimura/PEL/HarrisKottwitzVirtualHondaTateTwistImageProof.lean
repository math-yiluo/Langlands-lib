import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateTwistImage
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateImageProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.Degree

/-! # Restriction of arithmetic descent to a stable image -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry Langlands.AbelianScheme

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {k : Type} [Field k] {A B : AbelianScheme (Spec (.of k))}
  {C D : AbelianScheme (Spec (.of k))}

open private cancel_inclusion from Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateImageProof

private theorem restrict_map (q : A ⟶ B) (j : B ⟶ A) (q' : C ⟶ D) (j' : D ⟶ C)
    (hq : Surjective (hom q)) (hj' : IsClosedImmersion (hom j'))
    (g : A ⟶ C) (h : (q ≫ j) ≫ g = g ≫ q' ≫ j') :
    ∃ a : B ⟶ D, a ≫ j' = j ≫ g := by
  have hr : Set.range (hom (j ≫ g)) ⊆ Set.range (hom j') := by
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := (hom q).surjective y
    refine ⟨hom (g ≫ q') x, ?_⟩
    change (hom (g ≫ q') ≫ hom j') x = (hom q ≫ hom (j ≫ g)) x
    rw [← hom_comp, ← hom_comp, Category.assoc, ← h, Category.assoc]
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ B.X.hom
  obtain ⟨d, hd⟩ := GroupScheme.FiniteIndexTransfer.exists_lift_of_range_subset
    (hom j') (hom (j ≫ g)) hr
  let a : B.X ⟶ D.X := Over.homMk d (by
    rw [← Over.w (groupHom j').hom.hom, ← Category.assoc, hd, Over.w])
  have ha : a ≫ (groupHom j').hom.hom = (groupHom (j ≫ g)).hom.hom :=
    Over.OverMorphism.ext hd
  have : Mono (groupHom j').hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (a ≫ (groupHom j').hom.hom) := by rw [ha]; infer_instance
  have : IsMonHom a := GroupScheme.IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono
    a (groupHom j').hom.hom
  exact ⟨Additive.ofMul (Grp.homMk a), congrArg Additive.ofMul (Grp.hom_ext _ _ ha)⟩

variable (p : ℕ) [Fact p.Prime]

private theorem restrict_prime (q : A ⟶ B) (j : B ⟶ A) (q' : C ⟶ D) (j' : D ⟶ C)
    (hq : Surjective (hom q)) (hj' : IsClosedImmersion (hom j')) (v : HomP p A C)
    (hv : comp0 A A C (homToHom0 (q ≫ j)) (homPToHom0 p A C v) =
      comp0 A C C (homPToHom0 p A C v) (homToHom0 (q' ≫ j'))) :
    ∃ w : HomP p B D, compP p B D C w (homToHomP p j') =
      compP p B A C (homToHomP p j) v := by
  obtain ⟨n, hn, g, hg⟩ := Tate.exists_coprime_nsmul_eq p v
  have he : homToHom0 g = n • homPToHom0 p A C v := by
    rw [← homPToHom0_homToHomP p, ← hg, map_nsmul]
  have h : (q ≫ j) ≫ g = g ≫ q' ≫ j' := by
    apply Tate.ofHom_injective_of_multiplicationIsogeny
    change homToHom0 ((q ≫ j) ≫ g) = homToHom0 (g ≫ q' ≫ j')
    conv_lhs => rw [← comp0_homToHom0]
    conv_rhs => rw [← comp0_homToHom0]
    rw [he, map_nsmul, map_nsmul, LinearMap.smul_apply, hv]
  obtain ⟨a, ha⟩ := restrict_map q j q' j' hq hj' g h
  obtain ⟨c, hc⟩ := PrimeLocalIntegers.isUnit_natCast p hn
  refine ⟨(↑c⁻¹ : PrimeLocalIntegers p) • homToHomP p a, ?_⟩
  rw [map_smul, LinearMap.smul_apply, compP_homToHomP, ha, ← compP_homToHomP, ← hg,
    ← Nat.cast_smul_eq_nsmul (PrimeLocalIntegers p), ← hc, map_smul, smul_smul, Units.inv_mul,
    one_smul]

private theorem restricted_inverse (j : B ⟶ A) (j' : D ⟶ C) (hj : IsClosedImmersion (hom j))
    (v : HomP p A C) (v' : HomP p C A) (w : HomP p B D) (w' : HomP p D B)
    (h : compP p A C A v v' = idP p A)
    (hw : compP p B D C w (homToHomP p j') = compP p B A C (homToHomP p j) v)
    (hw' : compP p D B A w' (homToHomP p j) = compP p D C A (homToHomP p j') v') :
    compP p B D B w w' = idP p B := by
  apply sub_eq_zero.mp
  apply cancel_inclusion p j hj
  rw [map_sub, LinearMap.sub_apply, compP_assoc, hw', ← compP_assoc, hw, compP_assoc, h,
    compP_idP, idP_compP, sub_self]

local notation "loc" p:max a:max => CoefficientExtension.of (R := PrimeLocalIntegers p) a

theorem virtualTwistImage (p r : ℕ) [Fact p.Prime] {k : Type} [Field k]
    (φ : Spec (.of k) ⟶ Spec (.of k)) (hc : (p : Γ(Spec (.of k), ⊤)) = 0)
    (hφ : φ = (Spec (.of k)).iterateFrobenius Fact.out hc r)
    {A B : AbelianScheme (Spec (.of k))} (q : A ⟶ B) (j : B ⟶ A)
    (e : loc p ((baseChange φ).obj A) ≅ loc p A) : VirtualTwistImageStatement p r φ hc hφ q j e := by
  intro hq hj he
  let F := baseChange φ
  let G := Rationalization.inclusion (C := AbelianScheme (Spec (.of k)))
  let E : G.obj (F.obj A) ≅ G.obj A := (primeToPRationalization p _).mapIso e
  let f := relativeFrobenius Fact.out hc r hφ A
  let i := (isIsogeny_relativeFrobenius Fact.out r hφ A).rationalIso f
  have H : G.map (q ≫ j) ≫ i.hom ≫ E.hom = (i.hom ≫ E.hom) ≫ G.map (q ≫ j) := by
    have H' := congrArg End.asHom he.eq
    change comp0 A A A (homToHom0 (q ≫ j)) (homPToHom0 p A A
        (compP p A (F.obj A) A (homToHomP p f) e.hom)) =
      comp0 A A A (homPToHom0 p A A (compP p A (F.obj A) A (homToHomP p f) e.hom))
        (homToHom0 (q ≫ j)) at H'
    rw [homPToHom0_compP, homPToHom0_homToHomP] at H'
    exact H'
  have Hf : G.map (q ≫ j) ≫ i.hom = i.hom ≫ G.map (F.map (q ≫ j)) := by
    change G.map (q ≫ j) ≫ G.map f = G.map f ≫ G.map (F.map (q ≫ j))
    rw [← G.map_comp, ← G.map_comp, relativeFrobenius_naturality]
  have H₁ : G.map (F.map q ≫ F.map j) ≫ E.hom = E.hom ≫ G.map (q ≫ j) := by
    apply (cancel_epi i.hom).mp
    rw [← F.map_comp, ← Category.assoc, ← Hf, Category.assoc, H, Category.assoc]
  have H₂ : G.map (q ≫ j) ≫ E.inv = E.inv ≫ G.map (F.map q ≫ F.map j) := by
    apply (cancel_epi E.hom).mp
    rw [← Category.assoc, ← H₁, Category.assoc, E.hom_inv_id, Category.comp_id,
      E.hom_inv_id_assoc]
  have hq' : Surjective (hom (F.map q)) := MorphismProperty.of_isPullback (P := @Surjective)
    (PolarizedFiniteLevel.hom_baseChange_isPullback φ q) hq
  have hj' : IsClosedImmersion (hom (F.map j)) := MorphismProperty.of_isPullback
    (P := @IsClosedImmersion) (PolarizedFiniteLevel.hom_baseChange_isPullback φ j) hj
  obtain ⟨w, hw⟩ := restrict_prime p (F.map q) (F.map j) q j hq' hj e.hom H₁
  obtain ⟨w', hw'⟩ := restrict_prime p q j (F.map q) (F.map j) hq hj' e.inv H₂
  let W : loc p (F.obj B) ≅ loc p B := {
    hom := w
    inv := w'
    hom_inv_id := restricted_inverse p (F.map j) j hj' e.hom e.inv w w' e.hom_inv_id hw hw'
    inv_hom_id := restricted_inverse p j (F.map j) hj e.inv e.hom w' w e.inv_hom_id hw' hw }
  refine ⟨W, ?_⟩
  change compP p B B A (compP p B (F.obj B) B
    (homToHomP p (relativeFrobenius Fact.out hc r hφ B)) w) (homToHomP p j) =
      compP p B A A (homToHomP p j) (compP p A (F.obj A) A (homToHomP p f) e.hom)
  rw [compP_assoc, hw, ← compP_assoc, ← compP_assoc, compP_homToHomP, compP_homToHomP,
    relativeFrobenius_naturality]

end Langlands.Shimura.PEL.KottwitzPointCount
