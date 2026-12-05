import Mathlib.RingTheory.Unramified.Basic
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Nilpotent.Lemmas
import WeilConjectures.RingTheory.IntegralOverHenselianPair
import WeilConjectures.RingTheory.HenselianIntegralIdempotentLifting
import WeilConjectures.RingTheory.TraceFormula.HenselianSmoothAlgebraLifting
import WeilConjectures.RingTheory.ProEtale.IndEtale
import WeilConjectures.RingTheory.ProEtale.ClosedLiftRetraction

/-!
# Retractions and clopen subsets over a henselian pair, and tensor products with a residue map

Let `(R, J)` be a henselian pair with `⋂ Jⁿ = 0`.

* An `R`-algebra map from an étale `R`-algebra to `R ⧸ J` lifts uniquely to `R`
  (`existsUnique_lift_of_etale`): existence is the lifting property of smooth algebras over
  henselian pairs (Stacks, Tag 0H74), uniqueness holds because étale algebras are formally
  unramified and `⋂ Jⁿ = 0`. By uniqueness the lifts over the étale stages of an ind-étale
  `R`-algebra are compatible, so maps from ind-étale algebras lift too
  (`exists_lift_of_indEtale`).
* If `R ⟶ C` is surjective with kernel `J` and every faithfully flat ind-étale `C`-algebra has
  a retraction, then so does every faithfully flat ind-étale `R`-algebra
  (`exists_retraction_of_henselianRing`).

For a henselian pair `(A, I)` and an integral `A`-algebra `B`, every nonempty open and closed
subset of `Spec B` contains a prime containing `I B` (`exists_le_of_isClopen`), by uniqueness of
lifts of idempotents (Stacks, Tag 09XI).

Let `k` be a field, `A` a `k`-algebra with a `k`-algebra retraction `ε : A ⟶ k` and `C` a
`k`-algebra. The residue map `A ⊗[k] C ⟶ C`, `a ⊗ c ↦ ε(a) c` (`tensorResidue`), is surjective
with kernel `(ker ε)(A ⊗[k] C)`. If `A` is henselian along `ker ε` with `⋂ (ker ε)ⁿ = 0` and `C`
is integral over `k`, then `A ⊗[k] C` is henselian along `(ker ε)(A ⊗[k] C)` (Stacks, Tag 09XK),
so:

* if every faithfully flat ind-étale `C`-algebra has a retraction, so does every faithfully flat
  ind-étale `A ⊗[k] C`-algebra (`exists_retraction_tensor`);
* every nonempty open and closed subset of `Spec (A ⊗[k] C)` contains a prime lying over
  `ker ε` (`exists_comap_eq_of_isClopen`).

Finally, an ind-étale algebra over a field is integral (`isIntegral_of_indEtale`).
-/

noncomputable section

universe u

open CategoryTheory Limits TensorProduct

namespace Langlands.RingTheory

section Lift

variable {R : Type u} [CommRing R] (J : Ideal R) [HenselianRing R J]

/-- Over a henselian pair `(R, J)` with `⋂ Jⁿ = 0`, an `R`-algebra map from an étale
`R`-algebra to `R ⧸ J` lifts uniquely to `R`. -/
theorem existsUnique_lift_of_etale (hJ : ⨅ i, J ^ i = ⊥) {D : Type u} [CommRing D]
    [Algebra R D] [Algebra.Etale R D] (σ : D →ₐ[R] R ⧸ J) :
    ∃! τ : D →ₐ[R] R, (Ideal.Quotient.mkₐ R J).comp τ = σ := by
  obtain ⟨τ, hτ⟩ := Algebra.Smooth.exists_lift_of_henselianRing R D R J σ
  refine ⟨τ, hτ, fun τ' hτ' => ?_⟩
  refine Algebra.FormallyUnramified.ext_of_iInf J hJ fun x => ?_
  have h₁ := DFunLike.congr_fun hτ' x
  have h₂ := DFunLike.congr_fun hτ x
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h₁ h₂
  rw [h₁, h₂]

/-- Over a henselian pair `(R, J)` with `⋂ Jⁿ = 0`, an `R`-algebra map from an ind-étale
`R`-algebra to `R ⧸ J` lifts to `R`: lift each étale stage uniquely, and use uniqueness to make
the lifts compatible. -/
theorem exists_lift_of_indEtale (hJ : ⨅ i, J ^ i = ⊥) {T : Type u} [CommRing T] [Algebra R T]
    [Algebra.IndEtale R T] (σ : T →ₐ[R] R ⧸ J) :
    ∃ τ : T →ₐ[R] R, (Ideal.Quotient.mkₐ R J).comp τ = σ := by
  classical
  obtain ⟨ι, _, _, P, hP⟩ := Algebra.IndEtale.exists_colimitPresentation (R := R) (S := T)
  have (i : ι) : Algebra.Etale R (P.diag.obj i) := hP i
  have h (i : ι) := existsUnique_lift_of_etale J hJ (σ.comp (P.ι.app i).hom)
  let l (i : ι) := (h i).choose
  have hl (i : ι) : (Ideal.Quotient.mkₐ R J).comp (l i) = σ.comp (P.ι.app i).hom :=
    (h i).choose_spec.1
  have hu (i : ι) (f : P.diag.obj i →ₐ[R] R)
      (hf : (Ideal.Quotient.mkₐ R J).comp f = σ.comp (P.ι.app i).hom) : f = l i :=
    (h i).choose_spec.2 f hf
  let c : Cocone P.diag :=
    { pt := CommAlgCat.of R R
      ι :=
        { app i := CommAlgCat.ofHom (l i)
          naturality {i i'} r := by
            apply CommAlgCat.hom_ext
            change (l i').comp (P.diag.map r).hom = (l i).comp (AlgHom.id R _)
            rw [AlgHom.comp_id]
            apply hu
            rw [← AlgHom.comp_assoc, hl, AlgHom.comp_assoc]
            exact congrArg (σ.comp ·) (congrArg CommAlgCat.Hom.hom (P.cocone.w r)) } }
  let f : T →ₐ[R] R := (P.isColimit.desc c).hom
  have hf (i : ι) : f.comp (P.ι.app i).hom = l i :=
    congrArg CommAlgCat.Hom.hom (P.isColimit.fac c i)
  refine ⟨f, ?_⟩
  suffices hh : CommAlgCat.ofHom ((Ideal.Quotient.mkₐ R J).comp f) = CommAlgCat.ofHom σ from
    congrArg CommAlgCat.Hom.hom hh
  apply P.isColimit.hom_ext
  intro i
  apply CommAlgCat.hom_ext
  change ((Ideal.Quotient.mkₐ R J).comp f).comp (P.ι.app i).hom = σ.comp (P.ι.app i).hom
  rw [AlgHom.comp_assoc, hf, hl]

/-- Let `(R, J)` be a henselian pair with `⋂ Jⁿ = 0` and `R ⟶ C` surjective with kernel `J`.
If every faithfully flat ind-étale `C`-algebra has a retraction, so does every faithfully flat
ind-étale `R`-algebra `T`: a retraction of `C ⊗_R T` gives an `R`-algebra map `T ⟶ C ≅ R ⧸ J`,
which lifts to an `R`-algebra map `T ⟶ R`. -/
theorem exists_retraction_of_henselianRing {C : Type u} [CommRing C] [Algebra R C]
    (hsurj : Function.Surjective (algebraMap R C)) (hker : RingHom.ker (algebraMap R C) = J)
    (hJ : ⨅ i, J ^ i = ⊥)
    (hC : ∀ (T : Type u) [CommRing T] [Algebra C T] [Algebra.IndEtale C T]
      [Module.FaithfullyFlat C T], ∃ f : T →+* C, f.comp (algebraMap C T) = RingHom.id C)
    (T : Type u) [CommRing T] [Algebra R T] [Algebra.IndEtale R T]
    [Module.FaithfullyFlat R T] :
    ∃ f : T →+* R, f.comp (algebraMap R T) = RingHom.id R := by
  have : Algebra.IndEtale C (TensorProduct R C T) :=
    Algebra.ClosedLift.indEtale_tensorProduct R C T
  obtain ⟨r, hr⟩ := hC (TensorProduct R C T)
  let σ₀ : T →ₐ[R] C :=
    { toRingHom := r.comp (Algebra.TensorProduct.includeRight : T →ₐ[R] TensorProduct R C T)
      commutes' := fun a ↦ by
        change r ((1 : C) ⊗ₜ[R] algebraMap R T a) = algebraMap R C a
        rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
          mul_one]
        exact RingHom.congr_fun hr (algebraMap R C a) }
  have hk : RingHom.ker (Algebra.ofId R C) = J := hker
  let e : (R ⧸ RingHom.ker (Algebra.ofId R C)) ≃ₐ[R] C :=
    Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R C) hsurj
  obtain ⟨τ, -⟩ := exists_lift_of_indEtale J hJ
    ((Ideal.quotientEquivAlgOfEq R hk).toAlgHom.comp (e.symm.toAlgHom.comp σ₀))
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

end Lift

section Clopen

/-- Let `(A, I)` be a henselian pair and `B` an integral `A`-algebra. Every nonempty clopen
subset of `Spec B` contains a prime containing `I B`: a nonzero idempotent of `B` stays nonzero
modulo `I B`, by uniqueness of idempotent lifts. -/
theorem exists_le_of_isClopen (A : Type u) [CommRing A] (I : Ideal A) [HenselianRing A I]
    {B : Type u} [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {s : Set (PrimeSpectrum B)} (hs : IsClopen s) (hne : s.Nonempty) :
    ∃ q ∈ s, I.map (algebraMap A B) ≤ q.asIdeal := by
  obtain ⟨e, f, hef, hadd, rfl⟩ := PrimeSpectrum.isClopen_iff_mul_add.1 hs
  have he : IsIdempotentElem e := by
    change e * e = e
    calc e * e = e * e + e * f := by rw [hef, add_zero]
      _ = e := by rw [← mul_add, hadd, mul_one]
  set J := I.map (algebraMap A B)
  have hē : ¬ IsNilpotent (Ideal.Quotient.mk J e) := by
    intro hn
    have h0 : Ideal.Quotient.mk J e = 0 :=
      (he.map (Ideal.Quotient.mk J)).eq_zero_of_isNilpotent hn
    obtain ⟨e', -, hu⟩ := Algebra.existsUnique_isIdempotentElem_of_henselianRing A I B 0
      IsIdempotentElem.zero
    have h1 := hu e ⟨he, h0⟩
    have h2 := hu 0 ⟨IsIdempotentElem.zero, map_zero _⟩
    obtain ⟨p, hp⟩ := hne
    rw [h1.trans h2.symm, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hp
    exact hp (Ideal.zero_mem _)
  obtain ⟨q, hq⟩ : ∃ q : PrimeSpectrum (B ⧸ J), Ideal.Quotient.mk J e ∉ q.asIdeal := by
    by_contra! H
    exact hē (nilpotent_iff_mem_prime.2 fun P hP => H ⟨P, hP⟩)
  refine ⟨PrimeSpectrum.comap (Ideal.Quotient.mk J) q, ?_, ?_⟩
  · rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    exact hq
  · intro x hx
    change Ideal.Quotient.mk J x ∈ q.asIdeal
    rw [Ideal.Quotient.eq_zero_iff_mem.2 hx]
    exact q.asIdeal.zero_mem

end Clopen

section Tensor

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] (ε : A →ₐ[k] k)
  (C : Type u) [CommRing C] [Algebra k C]

/-- The residue map `A ⊗[k] C ⟶ C`, `a ⊗ c ↦ ε(a) c`, of a `k`-algebra `A` with a `k`-algebra
retraction `ε : A ⟶ k`. -/
def tensorResidue : A ⊗[k] C →ₐ[k] C :=
  Algebra.TensorProduct.lift ((Algebra.ofId k C).comp ε) (AlgHom.id k C)
    fun _ _ ↦ Commute.all _ _

theorem tensorResidue_tmul (a : A) (c : C) :
    tensorResidue ε C (a ⊗ₜ c) = algebraMap k C (ε a) * c :=
  Algebra.TensorProduct.lift_tmul _ _ _ a c

theorem tensorResidue_surjective : Function.Surjective (tensorResidue ε C) := fun c =>
  ⟨1 ⊗ₜ c, by rw [tensorResidue_tmul, map_one, map_one, one_mul]⟩

theorem sub_tmul_tensorResidue_mem (x : A ⊗[k] C) :
    x - (1 : A) ⊗ₜ tensorResidue ε C x ∈ (RingHom.ker ε).map (algebraMap A (A ⊗[k] C)) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c =>
    rw [tensorResidue_tmul]
    have h : a ⊗ₜ[k] c - (1 : A) ⊗ₜ[k] (algebraMap k C (ε a) * c) =
        algebraMap A (A ⊗[k] C) (a - algebraMap k A (ε a)) * ((1 : A) ⊗ₜ c) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        one_mul, Algebra.algebraMap_self, RingHom.id_apply, TensorProduct.sub_tmul,
        Algebra.algebraMap_eq_smul_one (A := A), TensorProduct.smul_tmul, Algebra.smul_def]
    rw [h]
    refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  | add x y hx hy =>
    rw [map_add, TensorProduct.tmul_add]
    convert Ideal.add_mem _ hx hy using 1
    abel

theorem ker_tensorResidue :
    RingHom.ker (tensorResidue ε C) = (RingHom.ker ε).map (algebraMap A (A ⊗[k] C)) := by
  apply le_antisymm
  · intro x hx
    have h := sub_tmul_tensorResidue_mem ε C x
    rwa [RingHom.mem_ker.1 hx, TensorProduct.tmul_zero, sub_zero] at h
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Algebra.TensorProduct.algebraMap_apply,
      tensorResidue_tmul, Algebra.algebraMap_self, RingHom.id_apply, RingHom.mem_ker.1 ha,
      map_zero, zero_mul]

/-- If `⋂ (ker ε)ⁿ = 0` in `A`, then `⋂ ((ker ε)(A ⊗[k] C))ⁿ = 0`: the coordinates in an
`A`-basis of `A ⊗[k] C` coming from a `k`-basis of `C` of an element of `(ker ε)ⁿ (A ⊗[k] C)`
lie in `(ker ε)ⁿ`. -/
theorem iInf_map_pow_eq_bot (hI : ⨅ i, (RingHom.ker ε) ^ i = ⊥) :
    ⨅ i, ((RingHom.ker ε).map (algebraMap A (A ⊗[k] C))) ^ i = ⊥ := by
  classical
  let b := Module.Free.chooseBasis k C
  let B := Algebra.TensorProduct.basis A b
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_iInf] at hx
  have hcoord (I : Ideal A) (y : A ⊗[k] C) (hy : y ∈ I.map (algebraMap A (A ⊗[k] C)))
      (β : Module.Free.ChooseBasisIndex k C) : B.repr y β ∈ I := by
    have hy' : y ∈ I • (⊤ : Submodule A (A ⊗[k] C)) := by
      rw [Ideal.smul_top_eq_map]
      exact hy
    refine Submodule.smul_induction_on (p := fun y => B.repr y β ∈ I) hy' ?_ ?_
    · intro a ha z _
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul]
      exact I.mul_mem_right _ ha
    · intro y z hy hz
      rw [map_add, Finsupp.add_apply]
      exact I.add_mem hy hz
  rw [Submodule.mem_bot]
  apply B.repr.injective
  ext β
  rw [map_zero, Finsupp.coe_zero, Pi.zero_apply, ← Submodule.mem_bot A, ← hI,
    Submodule.mem_iInf]
  intro i
  have hxi := hx i
  rw [← Ideal.map_pow] at hxi
  exact hcoord _ x hxi β

variable [HenselianRing A (RingHom.ker ε)] [Algebra.IsIntegral k C]

/-- With `A` henselian along `ker ε`, `⋂ (ker ε)ⁿ = 0` and `C` integral over `k`, if every
faithfully flat ind-étale `C`-algebra has a retraction, so does every faithfully flat ind-étale
`A ⊗[k] C`-algebra. -/
theorem exists_retraction_tensor (hI : ⨅ i, (RingHom.ker ε) ^ i = ⊥)
    (hC : ∀ (T : Type u) [CommRing T] [Algebra C T] [Algebra.IndEtale C T]
      [Module.FaithfullyFlat C T], ∃ f : T →+* C, f.comp (algebraMap C T) = RingHom.id C)
    (T : Type u) [CommRing T] [Algebra (A ⊗[k] C) T] [Algebra.IndEtale (A ⊗[k] C) T]
    [Module.FaithfullyFlat (A ⊗[k] C) T] :
    ∃ f : T →+* A ⊗[k] C, f.comp (algebraMap (A ⊗[k] C) T) = RingHom.id _ := by
  let : Algebra (A ⊗[k] C) C := (tensorResidue ε C).toRingHom.toAlgebra
  have : HenselianRing (A ⊗[k] C) ((RingHom.ker ε).map (algebraMap A (A ⊗[k] C))) :=
    henselianRing_of_isIntegral A (RingHom.ker ε) (A ⊗[k] C)
  exact exists_retraction_of_henselianRing ((RingHom.ker ε).map (algebraMap A (A ⊗[k] C)))
    (tensorResidue_surjective ε C) (ker_tensorResidue ε C) (iInf_map_pow_eq_bot ε C hI) hC T

/-- With `A` henselian along `ker ε` and `C` integral over `k`, every nonempty clopen subset of
`Spec (A ⊗[k] C)` contains a prime lying over `ker ε`. -/
theorem exists_comap_eq_of_isClopen {s : Set (PrimeSpectrum (A ⊗[k] C))} (hs : IsClopen s)
    (hne : s.Nonempty) :
    ∃ q ∈ s, (PrimeSpectrum.comap (algebraMap A (A ⊗[k] C)) q).asIdeal = RingHom.ker ε := by
  obtain ⟨q, hq, hle⟩ := exists_le_of_isClopen A (RingHom.ker ε) (B := A ⊗[k] C) hs hne
  refine ⟨q, hq, ?_⟩
  have hmax : (RingHom.ker ε).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k A c, ε.commutes c⟩
  exact (hmax.eq_of_le (PrimeSpectrum.comap _ q).isPrime.ne_top
    (Ideal.map_le_iff_le_comap.1 hle)).symm

end Tensor

/-- An ind-étale algebra over a field is integral: every element comes from an étale stage,
which is finite over the field. -/
theorem isIntegral_of_indEtale (k C : Type u) [Field k] [CommRing C] [Algebra k C]
    [Algebra.IndEtale k C] : Algebra.IsIntegral k C := by
  refine ⟨fun c => ?_⟩
  obtain ⟨ι, hcat, hfilt, P, hP⟩ := Algebra.IndEtale.exists_colimitPresentation (R := k) (S := C)
  let : SmallCategory ι := hcat
  let : IsFiltered ι := hfilt
  have hcolim : IsColimit ((forget (CommAlgCat.{u} k)).mapCocone P.cocone) :=
    isColimitOfPreserves (forget (CommAlgCat.{u} k)) P.isColimit
  obtain ⟨i, cᵢ, hcᵢ⟩ := Types.jointly_surjective_of_isColimit hcolim c
  have : Algebra.Etale k (P.diag.obj i) := hP i
  have : Module.Finite k (P.diag.obj i) :=
    Algebra.FormallyUnramified.finite_of_free k (P.diag.obj i)
  have hint : IsIntegral k (show P.diag.obj i from cᵢ) := Algebra.IsIntegral.isIntegral _
  rw [← hcᵢ]
  exact hint.map (P.ι.app i).hom

end Langlands.RingTheory
