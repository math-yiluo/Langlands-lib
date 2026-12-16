import Langlands.AbelianScheme.IsogenyTorsionKernelOrderStatement
import Langlands.AbelianScheme.ConnectedIsogenyRationalIso
import Langlands.AbelianScheme.FieldMultiplicationFiniteEtale
import Langlands.AbelianScheme.IsogenyFinrankKernelCard
import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.AlgebraicGeometry.FiniteFlatConstantRankCompositionProof
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.RingTheory.Coprime.Lemmas

/-! # Computing the p-part of the degree by splitting the full kernel -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory
open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonObj (one_comp mul_comp)
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace TorsionKernel

open GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Split
variable {S : Scheme.{u}} {G H : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X]
  (f : G ⟶ H) (a : ℤ)

private abbrev level := kernel (torsionMap f a)

private def inc : (level f a).X ⟶ G.X :=
  (kernelι (torsionMap f a)).hom.hom ≫ (torsionι G a).hom.hom

private instance inc_mono : Mono (inc f a) := by unfold inc; infer_instance

private lemma kill {T : Over S} (z : T ⟶ (level f a).X) : (z ≫ inc f a) ^ a = 1 := by
  let w := z ≫ (kernelι (torsionMap f a)).hom.hom
  exact (mem_torsionPoints G a T _).mp (torsionPointsEquiv G a T w).property

private lemma zero {T : Over S} (z : T ⟶ (level f a).X) : (z ≫ inc f a) ≫ f.hom.hom = 1 := by
  have h : (torsionι G a).hom.hom ≫ f.hom.hom =
      (torsionMap f a).hom.hom ≫ (torsionι H a).hom.hom :=
    congrArg (fun k => k.hom.hom) (torsionMap_ι f a).symm
  have hz : (z ≫ (kernelι (torsionMap f a)).hom.hom) ≫ (torsionMap f a).hom.hom = 1 :=
    (kernelPointsEquiv (torsionMap f a) _ z).property
  rw [inc, ← Category.assoc, Category.assoc, h, ← Category.assoc, hz, one_comp]

private lemma lift_level {T : Over S} (z : T ⟶ G.X) (hz : z ≫ f.hom.hom = 1)
    (ha : z ^ a = 1) : ∃ w : T ⟶ (level f a).X, w ≫ inc f a = z := by
  let u := (kernel_isPullback (multiplication G a)).lift z (toUnit T)
    ((points_multiplication G a T z).trans ha)
  have hu : u ≫ (torsionι G a).hom.hom = z := (kernel_isPullback _).lift_fst _ _ _
  have hu' : u ≫ (torsionMap f a).hom.hom = 1 := by
    apply (cancel_mono (torsionι H a).hom.hom).mp
    have h : (torsionMap f a).hom.hom ≫ (torsionι H a).hom.hom =
        (torsionι G a).hom.hom ≫ f.hom.hom := congrArg (fun k => k.hom.hom) (torsionMap_ι f a)
    rw [Category.assoc, h, ← Category.assoc, hu, hz, one_comp]
  refine ⟨(kernel_isPullback (torsionMap f a)).lift u (toUnit T) hu', ?_⟩
  rw [inc, ← Category.assoc, IsPullback.lift_fst, hu]

private lemma proj (b : ℤ) (h : (kernelι f).hom.hom ^ (b * a) = 1) :
    ∃ t : (kernel f).X ⟶ (level f a).X, ∀ {T : Over S} (z : T ⟶ (kernel f).X),
      (z ≫ t) ≫ inc f a = (z ≫ (kernelι f).hom.hom) ^ b := by
  have hf : (kernelι f).hom.hom ≫ f.hom.hom = 1 := (kernel_isPullback f).w
  obtain ⟨t, ht⟩ := lift_level f a ((kernelι f).hom.hom ^ b)
    (by rw [GrpObj.zpow_comp, hf, one_zpow]) (by rw [← zpow_mul, h])
  exact ⟨t, fun z => by rw [Category.assoc, ht, GrpObj.comp_zpow]⟩

private lemma split (b : ℤ) (hab : IsCoprime a b) (h : (kernelι f).hom.hom ^ (a * b) = 1) :
    ∃ (r : (kernel f).X ⟶ (level f a).X) (s : (kernel f).X ⟶ (level f b).X),
      IsPullback r.left s.left (level f a).X.hom (level f b).X.hom := by
  obtain ⟨r, hr⟩ := proj f a b (by rw [mul_comm]; exact h)
  obtain ⟨s, hs⟩ := proj f b a h
  obtain ⟨u, v, huv⟩ := hab
  have hrec {T : Over S} (z : T ⟶ G.X) : (z ^ a) ^ u * (z ^ b) ^ v = z := by
    rw [← zpow_mul, ← zpow_mul, mul_comm a, mul_comm b, ← zpow_add, huv, zpow_one]
  suffices hp : IsPullback r s (toUnit _) (toUnit _) from ⟨r, s, hp.map (Over.forget S)⟩
  refine IsPullback.mk' (toUnit_unique _ _) ?_ ?_
  · intro T z w hr' hs'
    apply (cancel_mono (kernelι f).hom.hom).mp
    rw [← hrec (z ≫ _), ← hs z, ← hr z, hr', hs', hs, hr, hrec]
  · intro T y z _
    let x := (z ≫ inc f b) ^ u * (y ≫ inc f a) ^ v
    have hx : x ≫ f.hom.hom = 1 := by
      unfold x
      rw [mul_comp, GrpObj.zpow_comp, GrpObj.zpow_comp,
        zero, zero, one_zpow, one_zpow, mul_one]
    let w := (kernel_isPullback f).lift x (toUnit T) hx
    have hw : w ≫ (kernelι f).hom.hom = x := (kernel_isPullback f).lift_fst _ _ _
    refine ⟨w, (cancel_mono (inc f a)).mp ?_, (cancel_mono (inc f b)).mp ?_⟩
    · rw [hr, hw]
      unfold x
      rw [mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm u, mul_comm v, zpow_mul, kill, one_zpow, one_mul, zpow_mul]
      simpa only [kill, one_zpow, one_mul] using hrec (y ≫ inc f a)
    · rw [hs, hw]
      unfold x
      rw [mul_zpow, ← zpow_mul, ← zpow_mul,
        mul_comm u, mul_comm v, zpow_mul, zpow_mul, kill, one_zpow, mul_one]
      simpa only [kill, one_zpow, mul_one] using hrec (z ≫ inc f b)

end Split

section Rank

variable {k : Type u} [Field k] {A B : AbelianScheme (Spec (CommRingCat.of k))}
  (f : A ⟶ B) (x : Spec (CommRingCat.of k))

private lemma finite_level (a : ℤ) (ha : a ≠ 0) :
    IsFinite (level (groupHom f) a).X.hom := by
  have htor (C : AbelianScheme (Spec (CommRingCat.of k))) :
      IsFinite (torsion C.toGrp a).X.hom :=
    MorphismProperty.of_isPullback (torsion_isPullback_scheme C.toGrp a)
      (multiplicationIsogeny _ C.toGrp inferInstance inferInstance inferInstance a ha).1
  have hA := htor A
  have hB := htor B
  rw [← Over.w (kernelι (torsionMap (groupHom f) a)).hom.hom]
  infer_instance

private lemma rank_mul (hf : IsIsogeny f) (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : IsCoprime a b)
    (hd : ((kernel (groupHom f)).X.hom.finrank x : ℤ) ∣ a * b) :
    (kernel (groupHom f)).X.hom.finrank x =
      (level (groupHom f) a).X.hom.finrank x * (level (groupHom f) b).X.hom.finrank x := by
  let g := groupHom f
  let K := kernel g
  have : IsFinite K.X.hom := MorphismProperty.of_isPullback (kernel_isPullback_scheme g) hf.1
  have hk : (kernelι g).hom.hom ^ (a * b) = 1 := by
    have hx : (𝟙 K.X) ^ (K.X.hom.finrank x : ℤ) = 1 := by
      rw [← points_multiplication K, multiplication_finrank_eq_one K x, Category.id_comp]
      rfl
    obtain ⟨c, hc⟩ := hd
    rw [hc, zpow_mul, ← Category.id_comp (kernelι g).hom.hom, ← GrpObj.zpow_comp,
      hx, one_comp, one_zpow]
  obtain ⟨r, s, hp⟩ := split g a b hab hk
  have hA := finite_level f a ha
  have hB := finite_level f b hb
  have : IsFinite s.left := MorphismProperty.of_isPullback hp hA
  have : Flat s.left := MorphismProperty.of_isPullback hp (inferInstance : Flat (level g a).X.hom)
  have : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have h := Langlands.AlgebraicGeometry.finiteFlatConstantRankComposition _ _ _ s.left
    (level g b).X.hom ((level g a).X.hom.finrank x) ((level g b).X.hom.finrank x)
    (fun y => by rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hp, Subsingleton.elim
      ((level g b).X.hom y) x]) (fun z => by rw [Subsingleton.elim z x]) x
  rwa [Over.w] at h

private lemma prime_to_rank [IsAlgClosed k] (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hm : ¬p ∣ m) (hmk : (m : k) ≠ 0) (hpos : (level (groupHom f) m).X.hom.finrank x ≠ 0) :
    ¬p ∣ (level (groupHom f) m).X.hom.finrank x := by
  have hm' : (m : ℤ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by rintro rfl; exact hm (dvd_zero _))
  let L := level (groupHom f) m
  have hfin : IsFinite L.X.hom := finite_level f _ hm'
  have het : Etale L.X.hom := by
    have : Etale (torsion A.toGrp m).X.hom := multiplicationKernel_etale_of_ne_zero A m hmk
    have : IsFinite (torsion B.toGrp m).X.hom := multiplicationKernel_isFinite_of_ne_zero B m hmk
    refine Etale.iff_flat_and_formallyUnramified.mpr ⟨inferInstance, ?_, inferInstance⟩
    rw [← Over.w (kernelι (torsionMap (groupHom f) m)).hom.hom]
    exact MorphismProperty.comp_mem (@FormallyUnramified) _ _ inferInstance inferInstance
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have hcard : Nat.card (T ⟶ L.X) = L.X.hom.finrank x :=
    (Nat.card_congr (IsogenyKernelCard.overPointsEquiv L.X)).trans
      (Langlands.AlgebraicGeometry.FiniteEtale.natCard_sections_eq_homFinrank L.X.hom x)
  have : Finite (T ⟶ L.X) := Nat.finite_of_card_ne_zero (hcard.symm ▸ hpos)
  intro h
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := T ⟶ L.X) p (by rw [hcard]; exact h)
  apply hm
  rw [← hz]
  apply orderOf_dvd_of_pow_eq_one
  apply (cancel_mono (inc (groupHom f) m)).mp
  have hi : IsMonHom (inc (groupHom f) m) := by unfold inc; infer_instance
  rw [MonObj.pow_comp, one_comp, ← zpow_natCast]
  exact kill _ _ z

end Rank

end TorsionKernel

open TorsionKernel

/-- The complementary factor has order prime to p, so the full p-part
of the degree is already detected on the indicated finite level. -/
theorem isogenyTorsionKernelOrder : IsogenyTorsionKernelOrderStatement.{u} := by
  intro p hp k _ _ hk A B f hf x y n hn
  obtain ⟨hfin, hflat, hsurj⟩ := (isIsogeny_iff f).mp hf
  have := field_isIntegral B
  have := field_isNoetherian B
  let d := (hom f).finrank y
  have hd : d ≠ 0 := Nat.ne_of_gt ((Scheme.Hom.one_le_finrank_iff_surjective _).mpr hsurj y)
  have hker : (GroupScheme.kernel (groupHom f)).X.hom.finrank x = d := by
    have hpb := GroupScheme.kernel_isPullback_scheme (groupHom f)
    rw [Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb x]
    exact (hom f).isLocallyConstant_finrank.apply_eq_of_preconnectedSpace _ _
  obtain ⟨m, hm⟩ := (show p ^ padicValNat p d ∣ d from pow_padicValNat_dvd)
  have hpm : ¬ p ∣ m := by
    intro h
    apply pow_succ_padicValNat_not_dvd (p := p) hd
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ h) (dvd_of_eq hm.symm)
  have hm0 : m ≠ 0 := by rintro rfl; exact hpm (dvd_zero _)
  have hp0 := pow_ne_zero n hp.out.ne_zero
  have hc := Nat.isCoprime_iff_coprime.mpr ((hp.out.coprime_iff_not_dvd.mpr hpm).pow_left n)
  have hdiv : d ∣ p ^ n * m := by
    calc d = p ^ padicValNat p d * m := hm
         _ ∣ p ^ n * m := mul_dvd_mul_right (pow_dvd_pow p hn) m
  have e := rank_mul f x hf _ _ (by exact_mod_cast hp0) (by exact_mod_cast hm0) hc
    (by rw [hker]; exact_mod_cast hdiv)
  rw [hker] at e
  rw [e] at hd
  have hne := mul_ne_zero_iff.mp hd
  have hprime := prime_to_rank f x p m hpm (hk m hpm) hne.2
  change _ = padicValNat p d
  rw [e, padicValNat.mul hne.1 hne.2, padicValNat.eq_zero_of_not_dvd hprime, add_zero]

end Langlands.AbelianScheme
