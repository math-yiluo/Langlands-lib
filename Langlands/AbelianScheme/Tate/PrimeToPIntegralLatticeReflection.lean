import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.AbelianScheme.Tate.ConnectedTorsionDetection
import Langlands.AbelianScheme.Tate.IntegralReflectionAlgebra
import Langlands.AbelianScheme.Tate.PrimeAwaySplit
import Langlands.AbelianScheme.Tate.FieldPrimeRationalFaithfulnessProof
import Langlands.AbelianScheme.Tate.PrimeToCharacteristicTorsionDensity
import Langlands.AbelianScheme.PrimeToP

/-! # Integral homomorphisms from the away Tate lattice -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.AbelianScheme.Tate

open GroupScheme.Tate

variable {S : Scheme.{u}} (p : ℕ) [Fact p.Prime] {A B : AbelianScheme S}

/-- Every prime-local homomorphism has an actual representative after multiplication
by a positive integer coprime to `p`. -/
theorem exists_coprime_nsmul_eq (r : HomP p A B) :
    ∃ n : ℕ, n.Coprime p ∧ ∃ f : A ⟶ B, n • r = homToHomP p f := by
  induction r using TensorProduct.inductionOn with
  | tmul a f =>
    obtain ⟨⟨b, ⟨d, hd⟩⟩, h⟩ := IsLocalization.surj (Ideal.span {(p : ℤ)}).primeCompl a
    change a * algebraMap ℤ (PrimeLocalIntegers p) d = algebraMap ℤ (PrimeLocalIntegers p) b at h
    rw [eq_intCast (algebraMap ℤ (PrimeLocalIntegers p)) d,
      eq_intCast (algebraMap ℤ (PrimeLocalIntegers p)) b] at h
    let : Module ℤ (PrimeLocalIntegers p) := AddCommGroup.toIntModule _
    let : DistribMulAction ℤ (PrimeLocalIntegers p) := (AddCommGroup.toIntModule _).toDistribMulAction
    have hmul : d • (a ⊗ₜ[ℤ] f) = homToHomP p (b • f) := by
      rw [map_zsmul, homToHomP_apply, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_comm (d : PrimeLocalIntegers p) a, h]
    have hd' : d.natAbs.Coprime p := by
      rw [PrimeLocalIntegers.mem_primeCompl_iff, Int.natCast_dvd] at hd
      exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hd).symm
    refine ⟨d.natAbs, hd', ?_⟩
    rcases Int.natAbs_eq d with hp | hn
    · exact ⟨b • f, by rw [← natCast_zsmul, ← hp, hmul]⟩
    · have hdneg : -d = (d.natAbs : ℤ) := by
        simpa only [neg_neg] using congrArg Neg.neg hn
      exact ⟨-(b • f), by rw [map_neg, ← hmul, ← neg_smul, hdneg, natCast_zsmul]⟩
  | add r t hr ht =>
    obtain ⟨n, hn, f, hf⟩ := hr
    obtain ⟨m, hm, g, hg⟩ := ht
    refine ⟨n * m, hn.mul_left hm, m • f + n • g, ?_⟩
    rw [(homToHomP p).map_add (m • f) (n • g), map_nsmul, map_nsmul, ← hf, ← hg, smul_add]
    simp only [smul_smul, mul_comm m n]

private theorem away_toRational_injective (G : Grp (Over S)) [IsCommMonObj G.X]
    (T : Over S) : Function.Injective (toRational G T (fun n => n.Coprime p)) := by
  let e := PrimeComparison.integralPrimeAwayEquiv G T p
  intro x y hxy
  have h (z : GroupScheme.Tate.Away G T p) :
      PrimeComparison.rationalPrimeAwayEquiv G T p
          (toRational G T (fun _ => True) (e.symm (0, z))) =
        (0, toRational G T (fun n => n.Coprime p) z) := by
    rw [PrimeComparison.rationalPrimeAwayEquiv_toRational]
    change (GroupScheme.Tate.PrimeAdic.toRational G T p (e (e.symm (0, z))).1,
      toRational G T (fun n => n.Coprime p) (e (e.symm (0, z))).2) = _
    rw [e.apply_symm_apply, map_zero]
  have he : e.symm (0, x) = e.symm (0, y) := by
    apply full_toRational_injective G T
    apply (PrimeComparison.rationalPrimeAwayEquiv G T p).injective
    rw [h, h, hxy]
  exact congrArg Prod.snd (e.symm.injective he)

omit [Fact p.Prime] in
private theorem away_evaluation_surjective {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (.of Ω) ⟶ S) (n : Index (fun n => n.Coprime p)) :
    Function.Surjective
      (GroupScheme.Tate.evaluation A.toGrp (Over.mk s) (fun n => n.Coprime p) n) := by
  intro y
  obtain ⟨x, hx⟩ := full_evaluation_surjective_of_pow A.toGrp (Over.mk s) (by
    intro k hk z
    have hisog := GroupScheme.multiplicationIsogeny S A.toGrp A.smooth A.proper
      A.geometricallyConnected (k : ℤ) (Nat.cast_ne_zero.mpr hk.ne')
    obtain ⟨w, hw⟩ := hisog.pointsHom_surjective s z
    refine ⟨w, ?_⟩
    change w ≫ (GroupScheme.multiplication A.toGrp (k : ℤ)).hom.hom = z at hw
    simpa only [GroupScheme.points_multiplication, zpow_natCast] using hw)
    ⟨n.val, n.property.1, trivial⟩ y
  exact ⟨GroupScheme.Tate.restrictAway A.toGrp (Over.mk s) p x, hx⟩

/-- A prime-local homomorphism preserving the integral away Tate lattice at one
geometric point is induced by an actual homomorphism. -/
theorem exists_hom_eq_of_away_image
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hu : ∀ n : Index (fun n => n.Coprime p), IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (r : HomP p A B)
    (hr : ∀ x : GroupScheme.Tate.Away A.toGrp (Over.mk s) p,
      ∃ y : GroupScheme.Tate.Away B.toGrp (Over.mk s) p,
      rationalHomMap (Over.mk s) (fun n => n.Coprime p) (homPToHom0 p A B r)
          (toRational A.toGrp (Over.mk s) (fun n => n.Coprime p) x) =
        toRational B.toGrp (Over.mk s) (fun n => n.Coprime p) y) :
    ∃ f : A ⟶ B, homToHomP p f = r := by
  obtain ⟨n, hn, f, hf⟩ := exists_coprime_nsmul_eq p r
  have hnpos := Nat.pos_of_ne_zero (PrimeLocalIntegers.ne_zero_of_coprime p hn)
  let i : Index (fun n => n.Coprime p) := ⟨n, hnpos, hn⟩
  let T := Over.mk s
  let P := fun n : ℕ => n.Coprime p
  have hf0 : homToHom0 f = n • homPToHom0 p A B r := by
    rw [← map_nsmul, hf, homPToHom0_homToHomP]
  have hmap (x : GroupScheme.Tate.Away A.toGrp T p) :
      ∃ y : GroupScheme.Tate.Away B.toGrp T p,
        GroupScheme.Tate.map T P (groupHom f) x = n • y := by
    obtain ⟨y, hy⟩ := hr x
    refine ⟨y, away_toRational_injective p B.toGrp T ?_⟩
    calc
      toRational B.toGrp T P (GroupScheme.Tate.map T P (groupHom f) x) =
          rationalHomMap T P (homToHom0 f) (toRational A.toGrp T P x) := by
            rw [homToHom0, rationalHomMap_ofHom]
            exact (rationalMap_tmul T P f 1 x).symm
      _ = n • rationalHomMap T P (homPToHom0 p A B r) (toRational A.toGrp T P x) := by
            rw [hf0, map_nsmul]
            rfl
      _ = toRational B.toGrp T P (n • y) := by rw [hy, map_nsmul]
  have hz (z : GroupScheme.Tate.Level A.toGrp T n) :
      GroupScheme.Tate.levelMap T (groupHom f) n z = 0 := by
    obtain ⟨x, rfl⟩ := away_evaluation_surjective (A := A) p s i z
    obtain ⟨y, hy⟩ := hmap x
    change GroupScheme.Tate.levelMap T (groupHom f) i.val
      (GroupScheme.Tate.evaluation A.toGrp T P i x) = 0
    rw [← GroupScheme.Tate.evaluation_map T P (groupHom f), hy, map_nsmul]
    exact level_nsmul_eq_zero B.toGrp T n _
  have hker := kernel_comp_eq_one_of_levelMap_eq_zero htor s f n hnpos (hu i) hz
  let hi := multiplication_isIsogeny_of_isUnit A n (hu i)
  let g : A ⟶ B := Additive.ofMul
    (GroupScheme.IsogenyFactorization.lift hi (groupHom f) hker)
  have hfac : (n • 𝟙 A) ≫ g = f := by
    apply Additive.toMul.injective
    change groupHom (n • 𝟙 A) ≫ groupHom g = groupHom f
    rw [groupHom_nsmul_id]
    exact GroupScheme.IsogenyFactorization.fac hi (groupHom f) hker
  have hg : n • g = f := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using hfac
  refine ⟨g, sub_eq_zero.mp ?_⟩
  apply (PrimeLocalIntegers.isUnit_natCast p hn).smul_eq_zero.mp
  rw [Nat.cast_smul_eq_nsmul, smul_sub, ← map_nsmul, hg, hf, sub_self]

omit [Fact p.Prime] in
/-- Multiplication by a positive integer is cancellable on actual homomorphisms,
including when that integer is not invertible on the base. -/
theorem hom_nsmul_injective_of_pos {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun f : A ⟶ B => n • f) := by
  intro f g h
  have hcomp : (n • 𝟙 A) ≫ f = (n • 𝟙 A) ≫ g := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using h
  have hgrp := congrArg (fun a : A ⟶ B => groupHom a) hcomp
  change groupHom (n • 𝟙 A) ≫ groupHom f =
    groupHom (n • 𝟙 A) ≫ groupHom g at hgrp
  rw [groupHom_nsmul_id] at hgrp
  exact congrArg Additive.ofMul
    (GroupScheme.IsogenyFactorization.hom_ext
      (GroupScheme.multiplicationIsogeny S A.toGrp A.smooth A.proper
        A.geometricallyConnected (n : ℤ) (Nat.cast_ne_zero.mpr hn.ne')) _ _ hgrp)

omit [Fact p.Prime] in
/-- The rationalization map on actual homomorphisms is injective over any base. -/
theorem ofHom_injective_of_multiplicationIsogeny :
    Function.Injective (Rationalization.ofHom (X := A) (Y := B)) := by
  intro f g h
  obtain ⟨n, hn, hfg⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq f g).mp h
  apply hom_nsmul_injective_of_pos (Int.natAbs_pos.mpr hn)
  have hzero : n • (f - g) = 0 := by rw [smul_sub, hfg, sub_self]
  have hzero' : n.natAbs • (f - g) = 0 := natAbs_nsmul_eq_zero.mpr hzero
  simpa only [smul_sub, sub_eq_zero] using hzero'

/-- Actual homomorphisms inject into their prime-localizations over any base. -/
theorem homToHomP_injective :
    Function.Injective (homToHomP p (A := A) (B := B)) := by
  intro f g h
  apply ofHom_injective_of_multiplicationIsogeny
  simpa only [homPToHom0_homToHomP, homToHom0] using congrArg (homPToHom0 p A B) h

/-- A prime-local self-isomorphism whose arrows preserve the integral away Tate
lattice at one geometric point lifts to an actual self-isomorphism. -/
theorem exists_iso_eq_of_away_image
    (htor : TorsionFiniteEtaleStatement.{u})
    [IsLocallyNoetherian S] [ConnectedSpace S]
    (hu : ∀ n : Index (fun n => n.Coprime p), IsUnit (n.val : Γ(S, ⊤)))
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (e : (CoefficientExtension.of A : PrimeToPCategory p S) ≅ CoefficientExtension.of A)
    (he : ∀ r : HomP p A A, (r = e.hom ∨ r = e.inv) →
      ∀ x : GroupScheme.Tate.Away A.toGrp (Over.mk s) p,
        ∃ y : GroupScheme.Tate.Away A.toGrp (Over.mk s) p,
          rationalHomMap (Over.mk s) (fun n => n.Coprime p) (homPToHom0 p A A r)
              (toRational A.toGrp (Over.mk s) (fun n => n.Coprime p) x) =
            toRational A.toGrp (Over.mk s) (fun n => n.Coprime p) y) :
    ∃ a : A ≅ A, homToHomP p a.hom = e.hom ∧ homToHomP p a.inv = e.inv := by
  obtain ⟨f, hf⟩ := exists_hom_eq_of_away_image p htor hu s e.hom (he _ (Or.inl rfl))
  obtain ⟨g, hg⟩ := exists_hom_eq_of_away_image p htor hu s e.inv (he _ (Or.inr rfl))
  have hfg : f ≫ g = 𝟙 A := by
    apply homToHomP_injective p
    rw [← compP_homToHomP, hf, hg, homToHomP_id]
    exact e.hom_inv_id
  have hgf : g ≫ f = 𝟙 A := by
    apply homToHomP_injective p
    rw [← compP_homToHomP, hg, hf, homToHomP_id]
    exact e.inv_hom_id
  exact ⟨⟨f, g, hfg, hgf⟩, hf, hg⟩

omit [Fact p.Prime] in
/-- The rational Tate action at a prime invertible in an algebraically closed
field detects rational homomorphisms. -/
theorem rationalHomMap_prime_injective_of_ne_zero
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {q : ℕ} [Fact q.Prime] (hq : (q : Ω) ≠ 0)
    {A B : AbelianScheme (Spec (.of Ω))} :
    Function.Injective (PrimeAdic.rationalHomMap (A := A) (B := B) (Over.mk (𝟙 _)) q) := by
  let T : Over (Spec (.of Ω)) := Over.mk (𝟙 _)
  let F := PrimeAdic.rationalHomMap (A := A) (B := B) T q
  change Function.Injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro r hr
  obtain ⟨n, hn, f, hf⟩ := exists_positive_integral_multiple r
  have hrmap : PrimeAdic.rationalMap T q f = 0 := by
    have h := congrArg F hf
    change F ((1 : ℚ) ⊗ₜ[ℤ] f) = F (n • r) at h
    rw [map_nsmul, hr, smul_zero] at h
    simpa only [F, PrimeAdic.rationalHomMap_tmul, one_smul] using h
  have hf0 : f = 0 := PrimePowerTorsion.hom_eq_zero_of_dense_locus q
    (PrimePowerTorsion.dense_locus_of_ne_zero A q hq) f (fun k => by
      apply AddMonoidHom.ext
      intro y
      obtain ⟨x, rfl⟩ := GroupScheme.Tate.PrimeAdic.evaluation_surjective_of_pow
        A.toGrp T q (fun z => AbelianScheme.algClosedPointDivisibility _ A Ω (𝟙 _) q hq z) k y
      have h := GroupScheme.Tate.PrimeAdic.evaluation_map T q (groupHom f) k x
      change GroupScheme.Tate.PrimeAdic.evaluation B.toGrp T q k (PrimeAdic.map T q f x) = _ at h
      rw [PrimeAdic.map_eq_zero_of_rationalMap_eq_zero q f hrmap x, map_zero] at h
      exact h.symm)
  have hnzero : n • r = 0 := by rw [← hf, hf0, map_zero]
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hnzero
  exact (smul_eq_zero.mp hnzero).resolve_left (Nat.cast_ne_zero.mpr hn.ne')

end Langlands.AbelianScheme.Tate
