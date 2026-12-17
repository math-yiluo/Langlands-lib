import Langlands.CommutativeAlgebra.DiscInterpolation
import Mathlib.RingTheory.AdicCompletion.RingHom
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Ideal

/-! # Smooth lifting with prescribed values over the disc -/

noncomputable section

universe u v w

namespace Langlands.CommutativeAlgebra

open AdicCompletion hiding map_zero

private theorem retract {A : Type w} [CommRing A] {I J : Ideal A} [IsAdicComplete J A]
    (h : I ≤ J) : Nonempty (AdicCompletion I A →ₐ[A] A) := by
  let f := fun n : ℕ => (Ideal.Quotient.factorₐ A (Ideal.pow_right_mono h n)).comp (evalₐ I n)
  refine ⟨IsAdicComplete.liftAlgHom J f ?_⟩
  intro m n hmn
  apply AlgHom.ext
  intro x
  obtain ⟨a, rfl⟩ := mk_surjective I A x
  simp only [f, AlgHom.comp_apply, evalₐ_mk]
  change Ideal.Quotient.mk (J ^ m) (a.val n) = Ideal.Quotient.mk (J ^ m) (a.val m)
  rw [Ideal.Quotient.eq]
  apply Ideal.pow_right_mono h m
  have ha := (a.property hmn).symm
  rw [SModEq.sub_mem] at ha
  simpa using ha

theorem smallerIdealLifting : SmallerIdealLiftingStatement.{u,v,w} := by
  intro R _ S _ _ _ A _ _ I J _ hfg h f
  obtain ⟨r⟩ := retract h
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_adicCompletionEvalOneₐ_comp_eq f
  refine ⟨(r.restrictScalars R).comp g, ?_⟩
  apply AlgHom.ext
  intro s
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (f s)
  have ha' : g s - algebraMap A (AdicCompletion I A) a ∈
      I.map (algebraMap A (AdicCompletion I A)) := by
    rw [← ker_evalOneₐ_eq_map I hfg, RingHom.mem_ker, map_sub, sub_eq_zero]
    change evalOneₐ I (g s) = evalOneₐ I (algebraMap _ _ a)
    rw [show evalOneₐ I (g s) = f s from DFunLike.congr_fun hg s, ← ha]
    exact (evalOneₐ I).commutes a |>.symm
  have hle : I.map (algebraMap A (AdicCompletion I A)) ≤ I.comap r.toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change r (algebraMap _ _ a) ∈ I
    rw [r.commutes]
    exact ha
  change Ideal.Quotient.mk I (r (g s)) = f s
  rw [← ha, Ideal.Quotient.eq]
  have hm := hle ha'
  change r (g s - algebraMap _ _ a) ∈ I at hm
  rw [map_sub, r.commutes] at hm
  exact hm

private theorem liftCompatible {R S A T : Type*} [CommRing R] [CommRing S] [CommRing A]
    [CommRing T] [Algebra R S] [Algebra.FormallySmooth R S] [Algebra R A]
    [IsNoetherianRing A] (J : Ideal A) [IsAdicComplete J A]
    (e : A →+* T) (he : RingHom.ker e ≤ J) (z : S →+* T)
    (hz : ∀ r, z (algebraMap R S r) = e (algebraMap R A r))
    (g : S → A) (hg : ∀ s, e (g s) = z s) :
    ∃ f : S →ₐ[R] A, ∀ s, e (f s) = z s := by
  let I := RingHom.ker e
  have hq : ∀ a b : A, Ideal.Quotient.mk I a = Ideal.Quotient.mk I b ↔ e a = e b := by
    intro a b
    rw [Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
  let f : S →ₐ[R] A ⧸ I := {
    toFun s := Ideal.Quotient.mk I (g s)
    map_one' := by rw [← map_one (Ideal.Quotient.mk I), hq, hg, map_one, map_one]
    map_zero' := by rw [← map_zero (Ideal.Quotient.mk I), hq, hg, map_zero, map_zero]
    map_add' s t := by rw [← map_add, hq, map_add, hg, hg, hg, map_add]
    map_mul' s t := by rw [← map_mul, hq, map_mul, hg, hg, hg, map_mul]
    commutes' r := by
      change Ideal.Quotient.mk I _ = Ideal.Quotient.mk I (algebraMap R A r)
      rw [hq, hg, hz] }
  obtain ⟨l, hl⟩ := smallerIdealLifting ((isNoetherianRing_iff_ideal_fg A).mp inferInstance I) he f
  exact ⟨l, fun s => ((hq (l s) (g s)).mp (DFunLike.congr_fun hl s)).trans (hg s)⟩

open PowerSeries

private theorem discMap {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (p : B →ₐ[K] K) (r : PowerSeries K) :
    PowerSeries.map p.toRingHom (algebraMap (PowerSeries K) (PowerSeries B) r) = r := by
  change PowerSeries.map p.toRingHom (PowerSeries.map (algebraMap K B) r) = r
  ext n
  rw [coeff_map, coeff_map]
  exact p.commutes _

private theorem discRed {K B : Type*} [Field K] [CommRing B] [Algebra K B]
    (r : PowerSeries K) : constantCoeff (algebraMap (PowerSeries K) (PowerSeries B) r) =
      algebraMap K B (constantCoeff r) := by
  change constantCoeff (PowerSeries.map (algebraMap K B) r) = _
  rw [← coeff_zero_eq_constantCoeff, ← coeff_zero_eq_constantCoeff, coeff_map]

theorem discInterpolation : DiscInterpolationStatement.{u,v,w} := by
  refine ⟨smallerIdealLifting, ?_⟩
  intro K _ S _ _ _ B _ _ _ p q b hp hq x y z hz hx hy
  let J := Ideal.span ({PowerSeries.X} : Set (PowerSeries B))
  have : IsAdicComplete J (PowerSeries B) := by unfold J; infer_instance
  let e := constantCoeff.prod
    ((PowerSeries.map p.toRingHom).prod (PowerSeries.map q.toRingHom))
  let a := algebraMap (PowerSeries K) (PowerSeries B)
  let g := fun s => C (z s) + (1 - C b) * a (x s - C (p (z s))) +
    C b * a (y s - C (q (z s)))
  have he : RingHom.ker e ≤ J := by
    intro u hu
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    exact congrArg Prod.fst (RingHom.mem_ker.mp hu)
  have hz' : ∀ r, (z.prod (x.toRingHom.prod y.toRingHom)) (algebraMap (PowerSeries K) S r) =
      e (a r) := by
    intro r
    exact Prod.ext ((hz r).trans (discRed r).symm) (Prod.ext
      ((x.commutes r).trans (discMap p r).symm) ((y.commutes r).trans (discMap q r).symm))
  have hg : ∀ s, e (g s) = (z.prod (x.toRingHom.prod y.toRingHom)) s := by
    intro s
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change constantCoeff (g s) = z s
      simp only [g, a, map_add, map_mul, discRed, map_sub, constantCoeff_C, hx, hy,
        sub_self, mul_zero, add_zero]
    · change PowerSeries.map p.toRingHom (g s) = x s
      simp only [g, a, map_add, map_mul, discMap, map_sub, map_one, map_C]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hp, map_zero, sub_zero, one_mul,
        zero_mul, add_zero]
      rw [add_comm, sub_add_cancel]
    · change PowerSeries.map q.toRingHom (g s) = y s
      simp only [g, a, map_add, map_mul, discMap, map_sub, map_one, map_C]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hq, map_one, sub_self, zero_mul,
        one_mul, add_zero]
      rw [add_comm, sub_add_cancel]
  obtain ⟨f, hf⟩ := liftCompatible J e he _ hz' g hg
  exact ⟨f, fun s => congrArg Prod.fst (hf s), fun s => congrArg (fun z => z.2.1) (hf s),
    fun s => congrArg (fun z => z.2.2) (hf s)⟩

end Langlands.CommutativeAlgebra
