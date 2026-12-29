import Langlands.Stabilization.Singular.TameTransport
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveProof
import Langlands.GroupScheme.AlgebraicGaloisPointDescent
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Rational descent of a geometric fixed coset -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison CharZeroLocalField Endoscopy.Weighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

section Groups

variable {Γ D G : Type*} [Group Γ] [Group D] [Group G]
  [MulDistribMulAction Γ D] [MulDistribMulAction Γ G]

/-- Correct the integral coordinate of a stable coset by an integral point of the subgroup.
Only the one Frobenius defect of the integral coordinate has to be lifted. -/
private theorem correct_integral_coordinate (s : Γ) (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d) (K : Subgroup G)
    (horbit : ∀ k ∈ K, ∀ t : Γ, t • k ∈ K ∧ ∃ n : ℕ, t • k = (s ^ n) • k)
    (lang : ∀ a ∈ K, PeriodicDefect s a ↔ ∃ b ∈ K, (s • b)⁻¹ * b = a)
    (langD : ∀ a ∈ K.comap j, PeriodicDefect s a ↔ ∃ b ∈ K.comap j, (s • b)⁻¹ * b = a)
    (d : D) (k : G) (hk : k ∈ K) (hx : s • (j d * k) * (j d * k)⁻¹ ∈ j.range) :
    ∃ d' : D, ∃ k' ∈ K, (∀ t : Γ, t • k' = k') ∧ j d * k = j d' * k' := by
  obtain ⟨a, ha⟩ := hx
  let z := (s • d)⁻¹ * a * d
  have hz : j z = (s • k) * k⁻¹ := by
    unfold z
    rw [map_mul, map_mul, map_inv, he, ha, smul_mul']
    group
  have hzk : j z ∈ K := hz.symm ▸ K.mul_mem (horbit k hk s).1 (K.inv_mem hk)
  obtain ⟨n, hn, hperiod⟩ := (lang _ hzk).mpr
    ⟨k⁻¹, K.inv_mem hk, by rw [smul_inv', inv_inv, hz]⟩
  have hsem : Function.Semiconj j (fun x : D => s • x * z) (fun x : G => s • x * j z) :=
    fun x => (map_mul j _ _).trans (congrArg (· * j z) (he s x))
  have hp : PeriodicDefect s z := by
    refine ⟨n, hn, hj ?_⟩
    rw [hsem.iterate_right n 1, map_one, hperiod]
  obtain ⟨b, hb, hbz⟩ := (langD z hzk).mp hp
  have hfix : s • (j b * k) = j b * k := by
    rw [← hbz, map_mul, map_inv, he] at hz
    rw [smul_mul']
    calc
      _ = (s • j b * (s • k * k⁻¹)) * k := by group
      _ = _ := congrArg (· * k) (inv_mul_eq_iff_eq_mul.mp hz).symm
  have hmem := K.mul_mem (show j b ∈ K from hb) hk
  refine ⟨d * b⁻¹, j b * k, hmem, ?_, by rw [map_mul, map_inv]; group⟩
  intro t
  obtain ⟨m, hm⟩ := (horbit _ hmem t).2
  rw [hm]
  clear hm
  induction m with
  | zero => rw [pow_zero, one_smul]
  | succ m ih => rw [pow_succ', mul_smul, ih, hfix]

end Groups

set_option maxHeartbeats 800000 in
/-- Integral model and rational transport for a tame automorphism at any residue characteristic. -/
theorem tameTransport : TameTransportStatement.{u} := by
  intro F _ _ _ _ _ G hG M hM α m hm hp hα hext D i hi hD hcl A j r
  obtain ⟨N, e, hN, he, hpts⟩ := exists_reductive_neutralFixedModel
    Geometry.Building.finiteFixedReductive M hM α m hm
    (isUnit_natCast_of_coprime_residueChar hp) hα hext.choose hext.choose_spec i hi
  obtain ⟨hinter, hcoset⟩ := geometricFixedCoset F G hG M hM α m hm hp hα hext D i hi N e hN he
  refine ⟨⟨N, e, hN, he, hpts, hinter⟩, ?_⟩
  obtain ⟨s, hs⟩ := unramifiedUnitLang F
  obtain ⟨hbase, horbit, hlang⟩ := hs G hG M hM
  have hlangD := (hs D hD N hN).2.2
  rw [hinter] at hlangD
  have hj : Function.Injective j := by
    have : Mono i.hom.hom := hcl.mono_overHom
    intro x y h
    exact (cancel_mono i.hom.hom).mp h
  have heq : ∀ (t : SeparableClosure F ≃ₐ[F] SeparableClosure F) (d : D.affinePoints A),
      j (t • d) = t • j d := fun t d =>
    (DFunLike.congr_fun (D.affinePointsTarget_naturality i (CommAlgCat.ofHom t.toAlgHom)) d).symm
  intro x hx
  constructor
  · intro hstable
    obtain ⟨d, k, hk, rfl⟩ := hcoset x hx
    obtain ⟨d', k', hk', hfix, he'⟩ := correct_integral_coordinate s j hj heq _
      (fun y hy => (horbit y hy).2) hlang hlangD d k hk (hstable s)
    have := hG.isAffineHom
    have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    obtain ⟨y, hy⟩ := (GaloisPoint.mem_range_extend_iff_algebraic F (SeparableClosure F) G k').mpr hfix
    let c := (rationalCoeffEquiv F G).symm y
    have hc : r c = k' := by
      simp only [c, r, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, hy]
    refine ⟨d', c, ?_, by rw [hc, he']⟩
    rw [hbase]
    change r c ∈ unramifiedUnit M
    rwa [hc]
  · rintro ⟨d, k, _, rfl⟩ t
    have hr : t • r k = r k := GaloisPoint.conjugate_extend F (SeparableClosure F) G t _
    refine ⟨(t • d) * d⁻¹, ?_⟩
    rw [map_mul, map_inv, heq, smul_mul', hr]
    group

end Langlands.Stabilization.Singular
