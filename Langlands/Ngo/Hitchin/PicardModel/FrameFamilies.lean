import Langlands.Ngo.Hitchin.PicardModel.FrameInterpolation
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.TensorProduct.Pi
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-! # Connected families of sections on finite schemes -/

noncomputable section
universe u v
open Polynomial
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Ngo.Hitchin.FrameWeil

variable {k D B R : Type u} [Field k] [CommRing D] [Algebra k D]
  [CommRing B] [Algebra D B] [CommRing R] [Algebra k R]

/-- Specialize the parameter of a family of sections. -/
def specialize (D : Type u) [CommRing D] [Algebra k D] (t : R →ₐ[k] k) : D ⊗[k] R →ₐ[D] D :=
  AlgHom.liftEquiv k D R D ((Algebra.ofId k D).comp t)

@[simp] theorem specialize_tmul (t : R →ₐ[k] k) (d : D) (x : R) :
    specialize D t (d ⊗ₜ[k] x) = d * algebraMap k D (t x) := rfl

private theorem split [IsAlgClosed k] [Module.Finite k D] :
    ∃ (I : Type u) (_ : Finite I) (q : D →ₐ[k] (I → k)),
      Function.Surjective q ∧ RingHom.ker q = nilradical D := by
  have : IsArtinianRing D := isArtinian_of_tower k inferInstance
  let I := MaximalSpectrum D
  let (i : I) : Field (D ⧸ i.asIdeal) := Ideal.Quotient.field i.asIdeal
  let e (i : I) : (D ⧸ i.asIdeal) ≃ₐ[k] k :=
    (AlgEquiv.ofBijective (Algebra.ofId k (D ⧸ i.asIdeal))
      (IsAlgClosed.ringHom_bijective_of_isIntegral (algebraMap k (D ⧸ i.asIdeal))
        Algebra.IsIntegral.isIntegral)).symm
  let E : (D ⧸ nilradical D) ≃ₐ[k] (I → k) :=
    ((IsArtinianRing.quotNilradicalEquivPi D).restrictScalars k).trans
      (AlgEquiv.piCongrRight e)
  refine ⟨I, inferInstance, E.toAlgHom.comp (Ideal.Quotient.mkₐ k _),
    E.surjective.comp Ideal.Quotient.mk_surjective, ?_⟩
  ext d
  rw [RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ← map_zero E,
    E.injective.eq_iff, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

section Split
variable {I : Type u} [Fintype I] [DecidableEq I] (q : D →ₐ[k] (I → k))

private def reduceFamily (R : Type u) [CommRing R] [Algebra k R] : D ⊗[k] R →ₐ[k] (I → R) :=
  (Algebra.TensorProduct.piScalarRight k k R I).toAlgHom.comp
    ((Algebra.TensorProduct.comm k (I → k) R).toAlgHom.comp
      (Algebra.TensorProduct.map q (AlgHom.id k R)))

private theorem reduceFamily_tmul (d : D) (x : R) (i : I) :
    reduceFamily q R (d ⊗ₜ[k] x) i = algebraMap k R (q d i) * x := by
  simp [reduceFamily, Algebra.smul_def]

private theorem reduceFamily_spec (t : R →ₐ[k] k) (z : D ⊗[k] R) (i : I) :
    q (specialize D t z) i = t (reduceFamily q R z i) := by
  induction z using TensorProduct.inductionOn with
  | tmul d x => simp [reduceFamily_tmul]
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]

private theorem reduceFamily_onto (R : Type u) [CommRing R] [Algebra k R]
    (hq : Function.Surjective q) : Function.Surjective (reduceFamily q R) :=
  (Algebra.TensorProduct.piScalarRight k k R I).surjective.comp
    ((Algebra.TensorProduct.comm k (I → k) R).surjective.comp
      (Algebra.TensorProduct.map_surjective q (AlgHom.id k R) hq Function.surjective_id))

private theorem reduceFamily_nil (R : Type u) [CommRing R] [Algebra k R]
    (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q)) :
    IsNilpotent (RingHom.ker (reduceFamily q R)) := by
  have he : RingHom.ker (reduceFamily q R) =
      RingHom.ker (Algebra.TensorProduct.map q (AlgHom.id k R)) := by
    ext z
    simp only [reduceFamily, RingHom.mem_ker, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      EmbeddingLike.map_eq_zero_iff]
  rw [he, Algebra.TensorProduct.rTensor_ker q hq]
  obtain ⟨n, hn⟩ := hn
  exact ⟨n, by rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]⟩

/-- Lift a family of reduced sections, preserving all specializations on
all branches of the reduction. -/
private theorem liftFamily [Algebra.FormallySmooth D B]
    (hq : Function.Surjective q) (hn : IsNilpotent (RingHom.ker q))
    (F : I → B →+* R) (hF : ∀ i d, F i (algebraMap D B d) = algebraMap k R (q d i)) :
    ∃ p : B →ₐ[D] D ⊗[k] R, ∀ (t : R →ₐ[k] k) b i,
      q (specialize D t (p b)) i = t (F i b) := by
  let ρ := reduceFamily q R
  let : Algebra D (I → R) := (ρ.toRingHom.comp (algebraMap D (D ⊗[k] R))).toAlgebra
  let π : D ⊗[k] R →ₐ[D] (I → R) := ⟨ρ.toRingHom, fun _ => rfl⟩
  let f : B →ₐ[D] (I → R) :=
    { toRingHom := RingHom.pi F
      commutes' := by
        intro d
        ext i
        change F i (algebraMap D B d) = reduceFamily q R (d ⊗ₜ[k] 1) i
        rw [hF, reduceFamily_tmul, mul_one] }
  let p := Algebra.FormallySmooth.liftOfSurjective f π
    (reduceFamily_onto q R hq) (reduceFamily_nil q R hq hn)
  refine ⟨p, fun t b i => ?_⟩
  rw [reduceFamily_spec]
  change t (π (p b) i) = t (f b i)
  rw [show π (p b) = f b from Algebra.FormallySmooth.liftOfSurjective_apply f π _ _ b]

end Split

/-- A connected affine family in a single fibre joining the restrictions
of any two sections. -/
def FibreFamilies (k D B : Type u) [Field k] [CommRing D] [Algebra k D]
    [CommRing B] [Algebra D B] : Prop :=
  ∀ (m : D →ₐ[k] k) (f g : B →ₐ[D] D),
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : ConnectedSpace (PrimeSpectrum R))
      (F : B →+* R) (a b : R →ₐ[k] k),
      (∀ d, F (algebraMap D B d) = algebraMap k R (m d)) ∧
      (∀ x, a (F x) = m (f x)) ∧ ∀ x, b (F x) = m (g x)

variable {α : Type v} (c : (B →ₐ[D] D) → α)

/-- Constancy on connected affine families of sections. -/
def ConstantInFamilies (k : Type u) [Field k] [Algebra k D] (c : (B →ₐ[D] D) → α) : Prop :=
  ∀ (R : Type u) [CommRing R] [Algebra k R] [ConnectedSpace (PrimeSpectrum R)]
    (p : B →ₐ[D] D ⊗[k] R) (a b : R →ₐ[k] k),
    c ((specialize D a).comp p) = c ((specialize D b).comp p)

variable [Algebra.FormallySmooth D B]

private theorem sameReduction [IsNoetherianRing D] (hc : ConstantInFamilies k c)
    (f g : B →ₐ[D] D) (h : ∀ x, IsNilpotent (g x - f x)) : c f = c g := by
  obtain ⟨p, h₀, h₁, _⟩ := interpolate f g h
  let z : D ⊗[k] k[X] := 1 ⊗ₜ[k] X
  have he := hc k[X] ((aeval z).comp p) (aeval 0) (aeval 1)
  rw [← AlgHom.comp_assoc, ← AlgHom.comp_assoc, ← aeval_algHom, ← aeval_algHom] at he
  simp only [z, specialize_tmul, aeval_X, map_zero, map_one, one_mul, h₀, h₁] at he
  exact he

private theorem branchInduction [IsNoetherianRing D] {I : Type u} [Fintype I] [DecidableEq I]
    (q : D →ₐ[k] (I → k)) (hq : Function.Surjective q) (hn : RingHom.ker q = nilradical D)
    (hf : FibreFamilies k D B) (hc : ConstantInFamilies k c)
    (g : B →ₐ[D] D) (s : Finset I) (f : B →ₐ[D] D)
    (he : ∀ i ∉ s, ∀ x, q (f x) i = q (g x) i) : c f = c g := by
  have hnil : IsNilpotent (RingHom.ker q) := by
    rw [hn]; exact IsNoetherianRing.isNilpotent_nilradical D
  have hconst (u v : B →ₐ[D] D) (e : ∀ i x, q (u x) i = q (v x) i) : c u = c v := by
    apply sameReduction c hc
    intro x
    change v x - u x ∈ nilradical D
    rw [← hn, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact funext fun i => (e i x).symm
  induction s using Finset.induction_on generalizing f with
  | empty => exact hconst f g (fun i => he i (by simp))
  | @insert i s _ ih =>
    let m : D →ₐ[k] k := (Pi.evalAlgHom k (fun _ : I => k) i).comp q
    obtain ⟨R, _, _, _, F, a, b, hF, ha, hb⟩ := hf m f g
    let other (j : I) : B →+* R := (algebraMap k R).comp
      (((Pi.evalAlgHom k (fun _ : I => k) j).comp q).toRingHom.comp f.toRingHom)
    let G (j : I) : B →+* R := if j = i then F else other j
    have hG (j : I) (d : D) : G j (algebraMap D B d) = algebraMap k R (q d j) := by
      by_cases h : j = i
      · subst j; rw [show G i = F by simp [G]]; exact hF d
      · rw [show G j = other j by simp [G, h]]
        change algebraMap k R (q (f (algebraMap D B d)) j) = _
        rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
    obtain ⟨p, hp⟩ := liftFamily q hq hnil G hG
    refine Eq.trans (hconst f ((specialize D a).comp p) ?_) ((hc R p a b).trans (ih _ ?_))
    · intro j x
      rw [AlgHom.comp_apply, hp]
      by_cases h : j = i
      · subst j; rw [show G i = F by simp [G]]; exact (ha x).symm
      · rw [show G j = other j by simp [G, h]]
        exact (a.commutes (q (f x) j)).symm
    · intro j hj x
      rw [AlgHom.comp_apply, hp]
      by_cases h : j = i
      · subst j; rw [show G i = F by simp [G]]; exact hb x
      · rw [show G j = other j by simp [G, h], ← he j (by simp [h, hj]) x]
        exact b.commutes (q (f x) j)

/-- Over a finite algebra over an algebraically closed field, a function on
sections constant on connected affine families is constant if each closed
fibre connects the specializations of any two sections. -/
theorem constant_of_fibreFamilies [IsAlgClosed k] [Module.Finite k D]
    (hf : FibreFamilies k D B) (hc : ConstantInFamilies k c)
    (f g : B →ₐ[D] D) : c f = c g := by
  classical
  have : IsNoetherianRing D := IsNoetherianRing.of_finite k D
  obtain ⟨I, _, q, hq, hn⟩ := split (k := k) (D := D)
  let := Fintype.ofFinite I
  exact branchInduction c q hq hn hf hc g Finset.univ f (by simp)

end Langlands.Ngo.Hitchin.FrameWeil
