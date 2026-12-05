import Langlands.AlgebraicGeometry.PointManifold.Analytic.EvaluationDerivation
import Langlands.CommutativeAlgebra.DerivationCotangentGenerators
import Langlands.CommutativeAlgebra.TaylorVanishing
import Langlands.RingTheory.Smooth.CompleteIntersectionJacobian
import Langlands.RingTheory.Smooth.QuotientAwaySmooth

/-! # Smoothness from a parametrized tangent space

For a differentiable family of complex points of a standard smooth affine algebra, suppose an
ideal vanishes along the family and its annihilator in the point derivations is exactly the image
of the differentiated family. If the family has a system of independent regular coordinates,
the quotient by that ideal is standard smooth on a principal neighborhood of the distinguished
point. In the proof of `reducedSubmanifoldSmooth`, a Jacobian minor and Taylor
vanishing turn the tangent-space comparison into standard smoothness of the
localized quotient.
-/

open Filter Function
open scoped BigOperators KaehlerDifferential Topology

noncomputable section

namespace Langlands.AlgebraicGeometry.PointManifold.Analytic

open Langlands.CommutativeAlgebra Langlands.RingTheory Langlands.RingTheory.CompleteIntersectionJacobian

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- If the derivations annihilating the vanishing ideal of a point family are precisely the
derivatives of the family, and `d` regular evaluations give independent coordinates on its
`d`-dimensional parameter space, the affine quotient is standard smooth of dimension `d` after
inverting one element nonzero at the point. -/
theorem exists_isStandardSmoothOfRelativeDimension_away_vanishing {N d : ℕ}
    (hA : Algebra.IsStandardSmoothOfRelativeDimension N ℂ A)
    (I : Ideal A) (q : (Fin d → ℂ) → (A →ₐ[ℂ] ℂ)) (z : Fin d → ℂ)
    (hq : ∀ a, DifferentiableAt ℂ (fun x => q x a) z)
    (hI : ∀ a ∈ I, ∀ᶠ x in 𝓝 z, q x a = 0)
    (p : Fin d → A) {L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ)}
    (hp : HasFDerivAt (fun x i => q x (p i)) L z) (hL : Bijective L)
    (htan : letI := pointAlgebra (q z)
      ∀ D : Derivation ℂ A ℂ, (∀ a ∈ I, D a = 0) →
        ∃ v, evaluationDerivation q z v hq = D) :
    ∃ c : A, q z c ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension d ℂ
      (Localization.Away (Ideal.Quotient.mk I c)) := by
  classical
  let := pointAlgebra (q z)
  let : IsScalarTower ℂ A ℂ := IsScalarTower.of_algebraMap_eq fun c => ((q z).commutes c).symm
  have : Nontrivial A := (q z).toRingHom.domain_nontrivial
  have : Algebra.IsStandardSmooth ℂ A := hA.isStandardSmooth
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let V := Derivation ℂ A ℂ
  let b := Module.Free.chooseBasis A Ω[A⁄ℂ]
  let e : (_ → ℂ) ≃ₗ[ℂ] V :=
    (b.constr ℂ).trans ((KaehlerDifferential.linearMapEquivDerivation ℂ A).restrictScalars ℂ)
  let : Finite (Module.Free.ChooseBasisIndex A Ω[A⁄ℂ]) := Module.Finite.finite_basis b
  let := Fintype.ofFinite (Module.Free.ChooseBasisIndex A Ω[A⁄ℂ])
  have : FiniteDimensional ℂ V := FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective
  have hdim : Module.finrank ℂ V = N := by
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_basis b,
      Module.finrank, Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential N]
    simp
  let T : (Fin d → ℂ) →ₗ[ℂ] V :=
    { toFun := fun v => evaluationDerivation q z v hq
      map_add' := fun v w => by ext a; exact (fderiv ℂ (fun x => q x a) z).map_add v w
      map_smul' := fun c v => by ext a; exact (fderiv ℂ (fun x => q x a) z).map_smul c v }
  have hTp (v : Fin d → ℂ) (i : Fin d) : T v (p i) = L v i := by
    have h := (ContinuousLinearMap.proj i).hasFDerivAt.comp z hp
    exact congrArg (fun f : (Fin d → ℂ) →L[ℂ] ℂ => f v) h.fderiv
  let K := LinearMap.range T
  have hT : Injective T := by
    intro v w hvw
    exact hL.1 (funext fun i => by rw [← hTp, ← hTp, hvw])
  have hK : Module.finrank ℂ K = d := by
    rw [LinearMap.finrank_range_of_inj hT, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  let f (a : I) : Module.Dual ℂ V :=
    { toFun := fun D => D a
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨r, j, D, hr, hD, hker⟩ := exists_dual_pair_of_ker f K
    (fun a D hD => by
      obtain ⟨v, rfl⟩ := hD
      change fderiv ℂ (fun x => q x a) z v = 0
      have he : (fun x => q x a) =ᶠ[𝓝 z] fun _ => 0 := hI a a.property
      simp [he.fderiv_eq])
    (fun D hD => htan D fun a ha => hD ⟨a, ha⟩)
  rw [hK, hdim] at hr
  let h (i : Fin r) : A := j i
  have hh (i : Fin r) : h i ∈ I := (j i).property
  have hdet : (Matrix.of fun a b => D a (h b)).det ≠ 0 := by
    have heq : (Matrix.of fun a b => D a (h b)) = 1 := by
      ext a b
      exact (hD a b).trans Matrix.one_apply.symm
    simp [heq]
  have hh0 (i : Fin r) : q z (h i) = 0 := (hI _ (hh i)).self_of_nhds
  obtain ⟨g, hg, hR⟩ := exists_isStandardSmoothOfRelativeDimension_quotient_of_derivation d r
    (hr ▸ hA) h hh0 D hdet
  change q z g ≠ 0 at hg
  let S := Localization.Away g
  let J := Ideal.span (Set.range fun i => algebraMap A S (h i))
  let R := S ⧸ J
  let ρ : A →ₐ[ℂ] R := (Ideal.Quotient.mkₐ ℂ J).comp (IsScalarTower.toAlgHom ℂ A S)
  have hR' : Algebra.IsStandardSmooth ℂ R := hR.isStandardSmooth
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing ℂ R
  have hext (x : Fin d → ℂ) (hx : q x g ≠ 0 ∧ ∀ i, q x (h i) = 0) :
      ∃ s : R →ₐ[ℂ] ℂ, ∀ a, s (ρ a) = q x a := by
    have hgx : IsUnit (q x g) := isUnit_iff_ne_zero.mpr hx.1
    let s : S →ₐ[ℂ] ℂ := IsLocalization.Away.liftAlgHom g hgx
    have hs (a : A) : s (algebraMap A S a) = q x a := IsLocalization.Away.lift_eq g hgx a
    have hsJ : J ≤ RingHom.ker s := Ideal.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact (hs _).trans (hx.2 i))
    exact ⟨Ideal.Quotient.liftₐ J s (fun a ha => hsJ ha), hs⟩
  have hu : ∀ᶠ x in 𝓝 z, q x g ≠ 0 ∧ ∀ i, q x (h i) = 0 :=
    ((hq g).continuousAt.eventually_ne hg).and (eventually_all.mpr fun i => hI _ (hh i))
  let qR (x : Fin d → ℂ) : R →ₐ[ℂ] ℂ :=
    if hx : q x g ≠ 0 ∧ ∀ i, q x (h i) = 0 then (hext x hx).choose
    else (hext z hu.self_of_nhds).choose
  have hqR : ∀ᶠ x in 𝓝 z, ∀ a, qR x (ρ a) = q x a :=
    hu.mono fun x hx => by simpa only [qR, dite_eq_left hx] using (hext x hx).choose_spec
  let χ := qR z
  have hχ (a : A) : χ (ρ a) = q z a := hqR.self_of_nhds a
  have hclear (b : R) : ∃ (a : A) (t : Submonoid.powers g), ρ t * b = ρ a := by
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨⟨a, t⟩, ht⟩ := IsLocalization.surj (Submonoid.powers g) s
    refine ⟨a, t, ?_⟩
    rw [mul_comm]
    exact congrArg (Ideal.Quotient.mk J) ht
  have htne (t : Submonoid.powers g) : χ (ρ t) ≠ 0 := by
    rw [hχ]
    obtain ⟨k, hk⟩ := t.property
    rw [← hk, map_pow]
    exact pow_ne_zero _ hg
  have hcont (b : R) : ContinuousAt (fun x => qR x b) z := by
    obtain ⟨a, t, hb⟩ := hclear b
    have he : (fun x => qR x b) =ᶠ[𝓝 z] fun x => q x a / q x t := by
      filter_upwards [hqR, (hq (t : A)).continuousAt.eventually_ne (by
        simpa only [← hχ] using htne t)] with x hx hxt
      have hxb := congrArg (qR x) hb
      rw [map_mul, hx, hx, mul_comm] at hxb
      exact (eq_div_iff hxt).mpr hxb
    exact ((hq a).continuousAt.div (hq (t : A)).continuousAt (by
      simpa only [← hχ] using htne t)).congr he.symm
  let pR (i : Fin d) : R := ρ (p i) - algebraMap ℂ R (q z (p i))
  have hp0 (i : Fin d) : χ (pR i) = 0 := by simp [pR, hχ]
  have hpR : HasFDerivAt (fun x i => qR x (pR i)) L z := by
    have hs := hp.sub (hasFDerivAt_const (fun i => q z (p i)) z)
    exact (hs.congr_fderiv (sub_zero L)).congr_of_eventuallyEq
      (hqR.mono fun x hx => funext fun i => by simp [pR, hx])
  have hm := ker_le_span_sup_sq_of_derivation χ pR hp0 (by
    intro δ hleib hδ
    let D' : V := Derivation.mk' (δ.comp ρ.toLinearMap) (by
      intro a b
      change δ (ρ (a * b)) = q z a * δ (ρ b) + q z b * δ (ρ a)
      rw [map_mul, hleib, hχ, hχ])
    have hD' (a : A) : D' a = δ (ρ a) := rfl
    have hDh (i : Fin r) : f (j i) D' = 0 := by
      change D' (h i) = 0
      rw [hD']
      have hz : ρ (h i) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
      simp [hz]
    obtain ⟨v, hv⟩ := hker D' hDh
    have hv0 : v = 0 := hL.1 (by
      have hδ1 : δ 1 = 0 := by
        simpa using sub_eq_zero.mpr (hleib 1 1)
      ext i
      rw [← hTp, hv, hD', map_zero]
      have hi := hδ i
      rw [map_sub, sub_eq_zero] at hi
      rw [hi]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hδ1, smul_zero]
      rfl)
    have hDA : ∀ a, δ (ρ a) = 0 := by
      rw [hv0, map_zero] at hv
      intro a
      rw [← hD', ← hv]
      rfl
    exact eq_zero_of_comp_eq_zero χ ρ (fun b => by
      obtain ⟨a, t, ht⟩ := hclear b
      exact ⟨a, t, ht, htne t⟩) δ hleib hDA)
  obtain ⟨m, u, huI⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian I)
  have huMem (j : Fin m) : u j ∈ I := huI ▸ Ideal.subset_span ⟨j, rfl⟩
  have hmul (j : Fin m) : ∃ a : A, q z a ≠ 0 ∧ ρ (a * u j) = 0 := by
    have hvan : ∀ᶠ x in 𝓝 z, qR x (ρ (u j)) = 0 := by
      filter_upwards [hqR, hI _ (huMem j)] with x hx hx'
      exact (hx _).trans hx'
    obtain ⟨b, hb, hbu⟩ := TaylorVanishing.exists_mul_eq_zero_of_eventually_eq_zero
      χ pR hp0 hm qR rfl hcont hpR hL.2 hvan
    obtain ⟨a, t, hta⟩ := hclear b
    refine ⟨a, ?_, ?_⟩
    · rw [← hχ, ← hta, map_mul]
      exact mul_ne_zero (htne t) hb
    · rw [map_mul, ← hta, mul_assoc, hbu, mul_zero]
  choose a ha hkill using hmul
  let c := ∏ j, a j
  have hc : q z c ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ha j
  have hcI : ∀ G ∈ I, ρ (c * G) = 0 := by
    have hle : I ≤ (RingHom.ker ρ).colon {c} := by
      rw [← huI, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨c', hc'⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ j)
      change c = a j * c' at hc'
      apply Submodule.mem_colon_singleton.mpr
      change ρ (u j * c) = 0
      rw [mul_comm (u j), hc', mul_right_comm, map_mul, hkill, zero_mul]
    intro G hG
    rw [mul_comm]
    exact Submodule.mem_colon_singleton.mp (hle hG)
  exact ⟨g * c, by simpa only [map_mul] using mul_ne_zero hg hc,
    isStandardSmoothOfRelativeDimension_away_quotient I g c h hh hR hcI⟩

end Langlands.AlgebraicGeometry.PointManifold.Analytic
