import Langlands.GroupScheme.FiniteFieldTorsorPoint.CommutativeLang
import Langlands.AlgebraicGeometry.SquareZeroLiftingSmooth
import Langlands.GroupScheme.DominantHomFlat
import Langlands.GroupScheme.Dynamic.BaseConnectedProof
import Langlands.GroupScheme.SemidirectProduct
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import WeilConjectures.AlgebraicGeometry.SchemeFrobenius

/-! # Lang surjectivity by square-zero lifting -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.GaloisPoint

open Langlands.AlgebraicGeometry

namespace CommutativeLang

variable {k : Type u} [Field k] [Finite k]

/-- The cardinality-power Frobenius of a scheme over the finite field. -/
private def frob (X : Over (Spec (.of k))) : X ⟶ X :=
  Over.homMk (X.hom.absoluteFrobenius 1) (X.hom.absoluteFrobenius_comp 1)

private lemma frob_naturality {X Y : Over (Spec (.of k))} (f : X ⟶ Y) :
    frob X ≫ f = f ≫ frob Y := by
  apply Over.OverMorphism.ext
  change X.hom.absoluteFrobenius 1 ≫ f.left = f.left ≫ Y.hom.absoluteFrobenius 1
  simpa only [Over.w] using Scheme.Hom.absoluteFrobenius_naturality f.left Y.hom 1

private lemma frob_spec {C : CommRingCat.{u}} (s : Spec C ⟶ Spec (.of k)) :
    ∃ φ : C ⟶ C, s.absoluteFrobenius 1 = Spec.map φ ∧ ∀ a : C, φ.hom a = a ^ Nat.card k := by
  have hc : (ringChar k : C) = 0 := by
    rw [← map_natCast (Scheme.ΓSpecIso C).hom.hom, s.natCast_ringChar_eq_zero, map_zero]
  rw [Scheme.Hom.absoluteFrobenius, Scheme.iterateFrobenius_Spec _ C hc]
  refine ⟨_, rfl, fun a => ?_⟩
  rw [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply, mul_one,
    FiniteField.ringChar_pow_log_card]

/-- Frobenius factors through any square-zero quotient of the test ring. -/
private lemma frob_factor {C : CommRingCat.{u}} (s : Spec C ⟶ Spec (.of k))
    (I : Ideal C) (hI : I ^ 2 = ⊥) :
    ∃ r : Spec C ⟶ Spec (.of (C ⧸ I)),
      r ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = s.absoluteFrobenius 1 := by
  obtain ⟨φ, hφ, hpow⟩ := frob_spec s
  have hz : ∀ a ∈ I, φ.hom a = 0 := by
    intro a ha
    have ha2 : a ^ 2 = 0 := by
      have h := Ideal.mul_mem_mul ha ha
      rwa [← pow_two, hI, Ideal.mem_bot, ← pow_two] at h
    rw [hpow]
    exact pow_eq_zero_of_le (Finite.one_lt_card (α := k)) ha2
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift I φ.hom hz)), ?_⟩
  rw [← Spec.map_comp, hφ]
  rfl

variable (G : CommGroupScheme (Spec (.of k)))

/-- The arithmetic Lang morphism. -/
private def lang : G.X ⟶ G.X := frob G.X * (𝟙 G.X)⁻¹

private lemma comp_lang {T : Over (Spec (.of k))} (x : T ⟶ G.X) :
    x ≫ lang G = (frob T ≫ x) * x⁻¹ := by
  rw [lang, MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, frob_naturality]

private instance : IsMonHom (lang G) := by
  apply Semidirect.isMonHom_of_mul_comp
  intro T x y
  rw [comp_lang, comp_lang, comp_lang, MonObj.comp_mul, mul_inv_rev]
  ac_rfl

/-- Lift using the factor of Frobenius, without first lifting the source point. -/
private lemma lift_lang {T₀ T : Over (Spec (.of k))} (i : T₀ ⟶ T) (r : T ⟶ T₀)
    (hi : i ≫ r = frob T₀) (hr : r ≫ i = frob T)
    (x₀ : T₀ ⟶ G.X) (y : T ⟶ G.X) (h : x₀ ≫ lang G = i ≫ y) :
    ∃ x : T ⟶ G.X, x ≫ lang G = y ∧ i ≫ x = x₀ := by
  let x := y⁻¹ * (r ≫ x₀)
  have hx : i ≫ x = x₀ := by
    dsimp only [x]
    rw [MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, hi,
      ← h, comp_lang, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  refine ⟨x, ?_, hx⟩
  rw [comp_lang, ← hr, Category.assoc, hx]
  change (r ≫ x₀) * (y⁻¹ * (r ≫ x₀))⁻¹ = y
  rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]

private lemma lang_lifting : HasAffineSquareZeroLifting (lang G).left := by
  intro C I hI x₀ y h
  let j := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let s := y ≫ G.X.hom
  obtain ⟨r, hr⟩ := frob_factor s I hI
  let T := Over.mk s
  let T₀ := Over.mk (j ≫ s)
  let i : T₀ ⟶ T := Over.homMk j rfl
  let R : T ⟶ T₀ := Over.homMk r (by
    change r ≫ j ≫ s = s
    rw [← Category.assoc, show r ≫ j = _ from hr, Scheme.Hom.absoluteFrobenius_comp])
  have hR : R ≫ i = frob T := Over.OverMorphism.ext hr
  have hi : i ≫ R = frob T₀ := by
    have hm : Mono j := inferInstance
    have he : (i ≫ R) ≫ i = frob T₀ ≫ i := by rw [Category.assoc, hR, frob_naturality]
    apply Over.OverMorphism.ext
    apply (cancel_mono j).mp
    exact congrArg (fun f => f.left) he
  let x' : T₀ ⟶ G.X := Over.homMk x₀ (by
    change x₀ ≫ G.X.hom = j ≫ y ≫ G.X.hom
    rw [← Category.assoc, show j ≫ y = _ from h.symm, Category.assoc, Over.w])
  let y' : T ⟶ G.X := Over.homMk y rfl
  obtain ⟨x, hx, hx₀⟩ := lift_lang G i R hi hR x' y' (Over.OverMorphism.ext h)
  exact ⟨x.left, congrArg (fun f => f.left) hx, congrArg (fun f => f.left) hx₀⟩

private lemma lang_smooth [LocallyOfFiniteType G.X.hom] : Smooth (lang G).left := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : LocallyOfFiniteType ((lang G).left ≫ G.X.hom) := by
    rw [Over.w]
    infer_instance
  have : LocallyOfFinitePresentation (lang G).left :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr
      (locallyOfFiniteType_of_comp _ G.X.hom)
  exact (lang_lifting G).smooth

private lemma lang_surjective [LocallyOfFiniteType G.X.hom] [ConnectedSpace G.X.left] :
    Surjective (lang G).left := by
  let f : G.toGrp ⟶ G.toGrp := Grp.ofHom (lang G)
  have : Smooth (lang G).left := lang_smooth G
  have : Flat f.hom.hom.left := inferInstanceAs (Flat (lang G).left)
  have : IrreducibleSpace G.toGrp.X.left :=
    DynamicBaseConnected.irreducibleSpace_of_finiteType G.toGrp
  exact DominantHomFlat.surjective_of_flat f

/-- A geometric point lifts by taking a closed point in the fibre. -/
private lemma geometric_lift {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] [Surjective f] {K : Type u} [Field K] [IsAlgClosed K]
    (y : Spec (.of K) ⟶ Y) : ∃ x : Spec (.of K) ⟶ X, x ≫ f = y := by
  have : JacobsonSpace ↥(pullback f y) := LocallyOfFiniteType.jacobsonSpace (pullback.snd f y)
  obtain ⟨z, -⟩ := (pullback.snd f y).surjective (IsLocalRing.closedPoint K)
  have hne : (Set.univ : Set ↥(pullback f y)).Nonempty := ⟨z, trivial⟩
  obtain ⟨w, -, hw⟩ := nonempty_inter_closedPoints hne isOpen_univ.isLocallyClosed
  change IsClosed {w} at hw
  refine ⟨pointOfClosedPoint (pullback.snd f y) w hw ≫ pullback.fst f y, ?_⟩
  rw [Category.assoc, pullback.condition, pointOfClosedPoint_comp_assoc]

private abbrev test (k : Type u) [Field k] :=
  (algSpec (.of k)).obj (op (CommAlgCat.of k (AlgebraicClosure k)))

set_option backward.isDefEq.respectTransparency false in
private lemma geometric_after_frob (x : test k ⟶ G.X) :
    geometricFrobeniusOnPoints k G.toGrp (frob (test k) ≫ x) = x := by
  let σ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  let g : test k ⟶ test k :=
    (algSpec (.of k)).map (CommAlgCat.ofHom (R := CommRingCat.of k) σ.toAlgHom).op
  have hg : g ≫ frob (test k) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) ≫
      (test k).hom.absoluteFrobenius 1 = 𝟙 (Spec (.of (AlgebraicClosure k)))
    obtain ⟨φ, hφ, hpow⟩ := frob_spec (C := .of (AlgebraicClosure k)) (test k).hom
    rw [hφ, ← Spec.map_comp, ← Spec.map_id]
    apply congrArg Spec.map
    ext a
    change σ (φ.hom a) = a
    rw [hpow, map_pow]
    exact FiniteField.geometricFrobenius_pow_card k (AlgebraicClosure k) a
  change g ≫ frob (test k) ≫ x = x
  rw [← Category.assoc, hg, Category.id_comp]

end CommutativeLang

open CommutativeLang

set_option backward.isDefEq.respectTransparency false in
/-- Lang surjectivity for connected commutative group schemes of finite type,
with the geometric Frobenius convention. -/
theorem commutativeLang : CommutativeLangStatement.{u} := by
  intro k _ _ G _ _ _ a
  have : Smooth (lang G).left := lang_smooth G
  have : Surjective (lang G).left := lang_surjective G
  obtain ⟨x, hx⟩ := geometric_lift (lang G).left (K := AlgebraicClosure k) a.left
  let b : test k ⟶ G.X := Over.homMk x (by
    rw [← Over.w a, ← hx, Category.assoc, Over.w])
  have hb : b ≫ lang G = a := Over.OverMorphism.ext hx
  refine ⟨frob (test k) ≫ b, ?_⟩
  dsimp only
  rw [geometric_after_frob G b]
  exact (comp_lang G b).symm.trans hb

end Langlands.GroupScheme.GaloisPoint
