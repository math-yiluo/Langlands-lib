import Langlands.CommutativeAlgebra.SeparableSectionDivisibility
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.CommutativeAlgebra.HenselianSections
import Langlands.AlgebraicGeometry.PointTopology.SmoothSeparablyClosedDensity
import Langlands.Galois.Local.SeparableHenselian
import Langlands.Galois.Local.SpectralIntegerExtensions
import Mathlib.RingTheory.Localization.BaseChange

/-! # Divisibility of regular functions tested on integral sections -/

noncomputable section

namespace Langlands.CommutativeAlgebra

open IsLocalRing LocalGalois LocalGalois.Separable
open scoped TensorProduct

universe u

namespace SeparableSectionDivisibility

open CategoryTheory Langlands.AlgebraicGeometry.PointTopology

private theorem residue_zero
    {S A : Type u} [CommRing S] [HenselianLocalRing S]
    [IsSepClosed (ResidueField S)] [CommRing A] [Algebra S A] [Algebra.Smooth S A]
    (a : A) (ha : ∀ x : A →ₐ[S] S, x a ∈ maximalIdeal S) :
    a ∈ (maximalIdeal S).map (algebraMap S A) := by
  let K := ResidueField S
  let B := K ⊗[S] A
  let b : B := 1 ⊗ₜ[S] a
  have hb : b = 0 := by
    by_contra h
    have : IsReduced B :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_of_domain K B
    let D := Localization.Away b
    have : Nontrivial D := by
      apply not_subsingleton_iff_nontrivial.mp
      intro hs
      obtain ⟨n, hn⟩ := (IsLocalization.subsingleton_iff
        (M := Submonoid.powers b) (S := D)).mp hs
      exact h (IsNilpotent.eq_zero ⟨n, hn⟩)
    have : Algebra.Smooth K D := Algebra.Smooth.comp K B D
    obtain ⟨p⟩ := nonempty_rationalPoint_of_smooth_algebra K (CommRingCat.of D)
    let f : D →ₐ[K] K := affineRingPointEquiv K D K (rationalPointEquiv K (ringTest K D) p)
    let g : A →ₐ[S] K :=
      ((f.comp (IsScalarTower.toAlgHom K B D)).restrictScalars S).comp
        Algebra.TensorProduct.includeRight
    obtain ⟨x, hx⟩ := HenselianSections.exists_lift_of_smooth
      (R := S) (K := K) residue_surjective g
    have hu : IsUnit (g a) := (IsLocalization.Away.algebraMap_isUnit b).map f
    have he : residue S (x a) = g a := congrArg (fun t : A →ₐ[S] K => t a) hx
    exact hu.ne_zero (he.symm.trans ((residue_eq_zero_iff _).mpr (ha x)))
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A (maximalIdeal S)).injective
  rw [map_zero]
  exact hb

open MvPolynomial

section Descent
variable {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
  {σ : Type} (i : R →+* S) [IsLocalHom i]

/-- Scalar extension of a polynomial ideal to a local extension reflects membership
modulo the maximal ideals, by injectivity of scalar extension between residue fields. -/
private theorem reflect (I : Ideal (MvPolynomial σ R)) (p : MvPolynomial σ R)
    (h : MvPolynomial.map i p ∈ (maximalIdeal S).map C ⊔ I.map (MvPolynomial.map i)) :
    p ∈ (maximalIdeal R).map C ⊔ I := by
  let J : Ideal (MvPolynomial σ R) := (maximalIdeal R).map C ⊔ I
  let B := MvPolynomial σ R ⧸ J
  let q : MvPolynomial σ R →+* B := Ideal.Quotient.mk J
  let k := ResidueField R
  let K := ResidueField S
  let v : k →+* B := Ideal.Quotient.lift (maximalIdeal R) (q.comp C) fun r hr =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem C hr))
  let : Algebra k B := v.toAlgebra
  let : Algebra k K := (ResidueField.map i).toAlgebra
  let j : B →ₐ[k] K ⊗[k] B := Algebra.TensorProduct.includeRight
  let w : S →+* K ⊗[k] B := (algebraMap K _).comp (residue S)
  let t : MvPolynomial σ S →+* K ⊗[k] B := eval₂Hom w (fun a => j (q (X a)))
  have he : t.comp (MvPolynomial.map i) = j.toRingHom.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, map_C, t, eval₂Hom_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom]
      change algebraMap K _ (ResidueField.map i (residue R r)) = j (algebraMap k B (residue R r))
      rw [j.commutes]
      exact (IsScalarTower.algebraMap_apply k K _ (residue R r)).symm
    · intro a
      simp only [RingHom.comp_apply, map_X, t, eval₂Hom_X']
      rfl
  have hm : (maximalIdeal S).map (C (σ := σ)) ≤ RingHom.ker t := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change t (C s) = 0
    rw [show t (C s) = w s from eval₂Hom_C _ _ _, RingHom.comp_apply,
      (residue_eq_zero_iff s).mpr hs, map_zero]
  have hi : I.map (MvPolynomial.map i) ≤ RingHom.ker t := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro f hf
    change (t.comp (MvPolynomial.map i)) f = 0
    rw [he, RingHom.comp_apply, show q f = 0 from
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right hf), map_zero]
  have hp : (t.comp (MvPolynomial.map i)) p = 0 := (sup_le hm hi) h
  rw [he, RingHom.comp_apply] at hp
  have hj : Function.Injective j := Algebra.TensorProduct.includeRight_injective
    (algebraMap k K).injective
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hj (hp.trans (map_zero j).symm))

end Descent

section Division

variable {R S A : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [CommRing S] [HenselianLocalRing S]
  [IsSepClosed (ResidueField S)] [CommRing A] [Algebra S A] [Algebra.Smooth S A]
  {σ : Type} (i : R →+* S) [IsLocalHom i]
  (f : MvPolynomial σ S →ₐ[S] A)

private theorem divide_once (hf : Function.Surjective f)
    (hk : RingHom.ker f.toRingHom ≤
      ((RingHom.ker f.toRingHom).comap (MvPolynomial.map i)).map (MvPolynomial.map i))
    {π : R} (hπ : Irreducible π) (p : MvPolynomial σ R)
    (hp : ∀ x : A →ₐ[S] S, i π ∣ x (f (MvPolynomial.map i p))) :
    ∃ q : MvPolynomial σ R, f (MvPolynomial.map i p) =
      algebraMap S A (i π) * f (MvPolynomial.map i q) := by
  have hπ' : i π ∈ maximalIdeal S := fun hu => hπ.not_isUnit (isUnit_of_map_unit i _ hu)
  have h := residue_zero (f (MvPolynomial.map i p))
    (fun x => (maximalIdeal S).mem_of_dvd (hp x) hπ')
  have he : f.toRingHom.comp C = algebraMap S A := RingHom.ext fun r => f.commutes r
  rw [← he, ← Ideal.map_map] at h
  have hm := (Ideal.mem_comap (f := f.toRingHom) (x := MvPolynomial.map i p)).mpr h
  rw [Ideal.comap_map_of_surjective f.toRingHom hf] at hm
  have hh := reflect i ((RingHom.ker f.toRingHom).comap (MvPolynomial.map i)) p
    ((sup_le_sup_left hk _) hm)
  rw [hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hh
  obtain ⟨c,hc,r,hr,rfl⟩ := Submodule.mem_sup.mp hh
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hc
  have hz : f (MvPolynomial.map i r) = 0 := hr
  refine ⟨q, ?_⟩
  rw [map_add, map_mul, map_C, map_add, hz, add_zero, map_mul]
  exact congrArg (· * _) (f.commutes (i π))

private theorem divide [IsDomain S] (hi : Function.Injective i)
    (hf : Function.Surjective f)
    (hk : RingHom.ker f.toRingHom ≤
      ((RingHom.ker f.toRingHom).comap (MvPolynomial.map i)).map (MvPolynomial.map i))
    {d : R} (hd : i d ≠ 0) (p : MvPolynomial σ R)
    (hp : ∀ x : A →ₐ[S] S, i d ∣ x (f (MvPolynomial.map i p))) :
    algebraMap S A (i d) ∣ f (MvPolynomial.map i p) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hd' : d ≠ 0 := by rintro rfl; exact hd (map_zero _)
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hd' hπ
  have hπ' : i π ≠ 0 := fun h => hπ.ne_zero (hi (h.trans (map_zero _).symm))
  simp only [map_mul, map_pow] at hp ⊢
  have hpow : ∀ x : A →ₐ[S] S, i π ^ n ∣ x (f (MvPolynomial.map i p)) :=
    fun x => dvd_trans (dvd_mul_left _ _) (hp x)
  apply dvd_trans (b := algebraMap S A (i π) ^ n)
  · simpa only [one_mul] using mul_dvd_mul
      (((u.isUnit.map i).map (algebraMap S A)).dvd : algebraMap S A (i u) ∣ 1)
      (dvd_refl (algebraMap S A (i π) ^ n))
  clear hp hd hd'
  induction n generalizing p with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ n ih =>
    obtain ⟨q, hq⟩ := divide_once i f hf hk hπ p
      (fun x => dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero n)) (hpow x))
    rw [hq, pow_succ']
    apply mul_dvd_mul_left
    apply ih q
    intro x
    have hx := hpow x
    rw [hq, map_mul, x.commutes, Algebra.algebraMap_self_apply, pow_succ'] at hx
    exact (mul_dvd_mul_iff_left hπ').mp hx

end Division

section Coefficients

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "O" => sepClosureIntegers F
local notation "K" => SeparableClosure F

private theorem coefficients (s : Finset O) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
      (i : R →+* O), IsLocalHom i ∧ Function.Injective i ∧ (s : Set O) ⊆ Set.range i := by
  classical
  let : NontriviallyNormedField F := localNormedField F
  let : IsUltrametricDist F := localNormedField_ultrametric F
  let : CompleteSpace F := localNormedField_complete F
  let T : Finset K := s.image (fun z : O => (z : K))
  let E := IntermediateField.adjoin F (T : Set K)
  have : FiniteDimensional F E := by unfold E; infer_instance
  let i : extensionIntegers F E →+* O := extensionIntegersMap E.val
  refine ⟨extensionIntegers F E, inferInstance, inferInstance, inferInstance, i,
    extensionIntegersMap_isLocalHom E.val, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (E.val.injective (congrArg (fun z : O => (z : K)) h))
  · intro z hz
    have hz' : (z : K) ∈ T := Finset.mem_image_of_mem (fun z : O => (z : K)) hz
    have hm : (z : K) ∈ E := IntermediateField.subset_adjoin F (T : Set K) hz'
    let y : E := ⟨z,hm⟩
    refine ⟨⟨y, ?_⟩, rfl⟩
    change spectralNorm F E y ≤ 1
    rw [spectralNorm.eq_of_tower (L := K) (x := y)]
    exact z.property

end Coefficients

end SeparableSectionDivisibility

open SeparableSectionDivisibility

theorem separableSectionDivisibility : SeparableSectionDivisibilityStatement.{u} := by
  classical
  intro F _ _ _ _ A _ _ _ d hd a ha
  let O := ↥(sepClosureIntegers F)
  let : HenselianLocalRing O := sepClosed_henselian (sepClosureIntegers F)
  have : IsSepClosed (ResidueField O) := residue_isSepClosed (sepClosureIntegers F)
  obtain ⟨n,f,hf,t,ht⟩ := Algebra.FinitePresentation.out (R := O) (A := A)
  obtain ⟨p,rfl⟩ := hf a
  let s := insert d ((insert p t).biUnion MvPolynomial.coeffs)
  obtain ⟨R,rR,dR,vR,i,hl,hi,hs⟩ := coefficients F s
  obtain ⟨b,rfl⟩ := hs (Finset.mem_insert_self d _)
  have lift (q : MvPolynomial (Fin n) O) (hq : q ∈ insert p t) :
      q ∈ Set.range (MvPolynomial.map i) := by
    apply MvPolynomial.mem_range_map_iff_coeffs_subset.mpr
    exact fun c hc => hs (Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨q,hq,hc⟩))
  obtain ⟨p',hp'⟩ := lift p (Finset.mem_insert_self _ _)
  rw [← hp'] at ha ⊢
  refine divide i f hi hf ?_ hd p' ha
  conv_lhs => rw [← ht]
  apply Ideal.span_le.mpr
  intro q hq
  obtain ⟨q',hq'⟩ := lift q (Finset.mem_insert_of_mem hq)
  rw [← hq']
  apply Ideal.mem_map_of_mem
  rw [Ideal.mem_comap, hq', ← ht]
  exact Ideal.subset_span hq

end Langlands.CommutativeAlgebra
