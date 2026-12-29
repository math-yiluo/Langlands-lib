import Langlands.Endoscopy.Cover.AdaptedPinning
import Langlands.Endoscopy.Cover.WeakChevalleyProof
import Langlands.Endoscopy.Cover.PinnedDualGroupRepinProof
import Langlands.Endoscopy.Cover.PinnedDualGroupRoots
import Langlands.Endoscopy.Cover.PinningCorrectionProof

/-! # Simultaneous adaptation by the common dual torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative Polynomial
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.Cover

open Generic Parameter TransferFactor LocalDuality
open Langlands.Stabilization.Elliptic.DualModelConstruction

universe u v w

private theorem curve_eq_of_velocity_smul {m : Type} [Fintype m] [DecidableEq m]
    {u v : ℂ → GL m ℂ} (hu : PolyCurve u) (hv : PolyCurve v) (c : ℂ)
    (h : c • hu.velocity = hv.velocity) : ∀ r, u (c * r) = v r := by
  have hs : PolyCurve (fun r => u (c * r)) := by
    refine ⟨fun r s => by rw [mul_add, hu.add], fun i k => ?_⟩
    refine ⟨(hu.mat i k).comp (C c * X), fun r => ?_⟩
    rw [eval_comp, eval_mul, eval_C, eval_X, hu.mat_eval_apply]
  apply congrFun (Repin.eq_of_velocity_eq hs hv ?_)
  rw [← h]
  ext i k
  have he : hs.mat i k = (hu.mat i k).comp (C c * X) := by
    apply Polynomial.funext
    intro r
    rw [hs.mat_eval_apply, eval_comp, eval_mul, eval_C, eval_X, hu.mat_eval_apply]
  change (hs.mat i k).coeff 1 = c * (hu.mat i k).coeff 1
  rw [he, coeff_one_comp_C_mul_X]

private theorem multiple_in_line {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} (e : ℂ ≃ₗ[ℂ] S) {x y : V}
    (hx : x ∈ S) (hx0 : x ≠ 0) (hy : y ∈ S) (hy0 : y ≠ 0) :
    ∃ c : ℂˣ, (c : ℂ) • x = y := by
  let f := Repin.lineEquiv e x hx hx0
  obtain ⟨c, hc⟩ := f.surjective ⟨y, hy⟩
  have h : c • x = y := by
    have h1 : (f 1).val = x := Repin.lineEquiv_one_val e x hx hx0
    rw [← h1, ← Submodule.coe_smul, ← map_smul, smul_eq_mul, mul_one, hc]
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy0 (h.symm.trans (zero_smul _ _))
  exact ⟨Units.mk0 c hc0, h⟩

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

/-- Two nontrivial parametrizations for the same dual root differ by a scalar. -/
theorem PinnedDualGroup.exists_scale_rootHom (D : PinnedDualGroup P b L) (k : I)
    {y z : Multiplicative ℂ →* ComplexGL L.n} (hy1 : y ≠ 1) (hz1 : z ≠ 1)
    (hy : IsDualRootHom L.group D.torusEmbedding (P.coroot k) y)
    (hz : IsDualRootHom L.group D.torusEmbedding (P.coroot k) z) :
    ∃ c : ℂˣ, ∀ r : ℂ, y (ofAdd ((c : ℂ) * r)) = z (ofAdd r) := by
  let a := D.datum.indexEquiv.symm k
  have ha : D.datum.weightMap (D.pinning.rootDatum.root a) = P.coroot k := by
    simpa [a] using congrFun D.datum.root_weightMap (D.datum.indexEquiv.symm k)
  obtain ⟨uy, χy, vy, hχy, hwy, hvy, hdy⟩ :=
    D.exists_lieVector_of_isDualRootHom (P.ne_zero' k) hy1 hy
  obtain ⟨uz, χz, vz, hχz, hwz, hvz, hdz⟩ :=
    D.exists_lieVector_of_isDualRootHom (P.ne_zero' k) hz1 hz
  obtain rfl : χy = D.pinning.rootDatum.root a :=
    D.datum.bijective_weightMap.1 (hχy.trans ha.symm)
  obtain rfl : χz = D.pinning.rootDatum.root a :=
    D.datum.bijective_weightMap.1 (hχz.trans ha.symm)
  obtain ⟨c, hc⟩ := multiple_in_line (D.rootLine a) hwy hvy hwz hvz
  refine ⟨c, curve_eq_of_velocity_smul uy uz c ?_⟩
  rw [← hdy, ← hdz, ← map_smul, hc]

private theorem conjugate_dual_data {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {d : GaloisPinningData F K H}
    {q : W →* (K ≃ₐ[F] K)} {n : ℕ} {B : Subgroup (ComplexGL n × W)}
    {j : PinnedDualTorus d →* ComplexGL n} {y : d.rootIndex → Multiplicative ℂ →* ComplexGL n}
    (hy : IsDualGroupData B d q j y) (t : PinnedDualTorus d) :
    IsDualGroupData B d q j (fun i => (MulAut.conj (j t)).toMonoidHom.comp (y i)) := by
  let e := MulAut.conj (j t)
  have he : ∀ s, e (j s) = j s := by
    intro s
    change j t * j s * (j t)⁻¹ = j s
    rw [← map_mul, mul_comm t s, map_mul, mul_inv_cancel_right]
  have hm : ∀ {g w}, (g, w) ∈ B → (e g, w) ∈ B := by
    intro g w hg
    have ht := hy.torus_mem t
    have hmem := B.mul_mem (B.mul_mem ht hg) (B.inv_mem ht)
    change (e g, 1 * w * (1 : W)⁻¹) ∈ B at hmem
    simpa only [one_mul, inv_one, mul_one] using hmem
  refine ⟨hy.rational, hy.torus_mem, hy.injective, hy.centralizer_le, hy.roots_eq,
    fun i hi => ⟨fun c => hm ((hy.root_hom i hi).1 c), ?_⟩,
    fun i hi => e.injective.comp (hy.root_injective i hi), ?_⟩
  · intro s c
    simpa only [map_mul, map_inv, he] using! congrArg e ((hy.root_hom i hi).2 s c)
  · intro w
    obtain ⟨g, hg, hgt, hgy⟩ := hy.galois w
    refine ⟨e g, hm hg, fun s => ?_, fun i hi => ?_⟩
    · simpa only [map_mul, map_inv, he] using congrArg e (hgt s)
    · obtain ⟨k, hk, hk'⟩ := hgy i hi
      exact ⟨k, hk, fun c => by simpa only [map_mul, map_inv] using! congrArg e (hk' c)⟩

private theorem scale_to_unitPoint (D : PinnedDualGroup P b L)
    (x : ∀ a, D.pinning.RootParametrization a)
    {χ : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)}
    (hχ : χ ≠ 0) {y : Multiplicative ℂ →* ComplexGL L.n}
    (hy : IsDualRootHom L.group D.torusEmbedding χ y) (hi : Function.Injective y) :
    ∃ (c : ℂˣ) (k : I), P.coroot k = χ ∧
      y (ofAdd (c : ℂ)) = D.matrix (x (D.datum.indexEquiv.symm k)).unitPoint := by
  have hy1 : y ≠ 1 := by
    intro h
    have h10 : y (ofAdd (1 : ℂ)) = y (ofAdd 0) := by simp [h]
    exact one_ne_zero (ofAdd.injective (hi h10))
  obtain ⟨k, rfl⟩ := D.mem_range_coroot_of_isDualRootHom hχ hy1 hy
  let a := D.datum.indexEquiv.symm k
  have hz1 : D.matrix.comp (D.rootParametrizationPoint (x a)) ≠ 1 := by
    intro h
    have h1 := DFunLike.congr_fun h (ofAdd 1)
    apply (x a).rationalPoint_ne_one one_ne_zero
    apply D.matrix_injective
    simpa [PinnedDualGroup.rootParametrizationPoint] using h1
  obtain ⟨c, hc⟩ := D.exists_scale_rootHom k hy1 hz1 hy
    (D.isDualRootHom_rootParametrization k (x a))
  refine ⟨c, k, rfl, ?_⟩
  have h1 := hc 1
  rw [mul_one] at h1
  exact h1

theorem adaptedPinning : AdaptedPinningStatement.{u,v,w} := by
  intro F K _ _ _ H _ _ d I _ P _ b W _ q L D B h Z y hB hZ hy
  obtain ⟨x, -, -, -, huniq⟩ := weakChevalley F K d.torus I P b W L D h
  let R := d.toSplitPinning.rootDatum
  let a := d.toSplitPinning.base
  have hroot (i : a.support) : IsDualRootHom L.group D.torusEmbedding (R.coroot i) (y i.val) :=
    ⟨fun c => hB ((hy.root_hom i.val i.property).1 c), (hy.root_hom i.val i.property).2⟩
  choose c k hk he using fun i : a.support =>
    scale_to_unitPoint D x (R.ne_zero' i) (hroot i) (hy.root_injective i.val i.property)
  obtain ⟨t, ht⟩ := simpleValues_surjective R a c
  refine ⟨t, conjugate_dual_data hy t, fun i => ⟨k i, hk i, ?_⟩⟩
  have hti : t (ofAdd (R.coroot i)) = c i := congrFun ht i
  have hc := (hroot i).2 t (ofAdd 1)
  have heval := congrArg (fun z : ℂˣ => y i.val (ofAdd ((z : ℂ) * 1))) hti
  have he' := congrArg (fun z : ℂ => y i.val (ofAdd z)) (mul_one (c i : ℂ))
  have hp := hc.trans (heval.trans (he'.trans (he i)))
  exact EqOrInv.trans (Or.inl hp) (huniq Z hZ (k i)).symm

end Langlands.Endoscopy.Cover
