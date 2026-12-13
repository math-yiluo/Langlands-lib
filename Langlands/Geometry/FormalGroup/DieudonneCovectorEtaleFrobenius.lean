import Langlands.Geometry.FormalGroup.DieudonneCovectorCotangent
import Langlands.Geometry.FormalGroup.DieudonneCovectorFiniteLength
import Mathlib.Algebra.CharP.Frobenius

/-! # Frobenius on the primitive module of an étale finite group -/

noncomputable section

open Function
open scoped TensorProduct

namespace Langlands.WittCovector.Full

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (R : Type*) [CommRing R] [CharP R p] [Algebra k R]

/-- In a reduced algebra the nilpotent bound forces the tail to be zero. -/
def reducedEquiv [IsReduced R] : EventuallyZero p k R ≃ₗ[WittVector p k] Full p R :=
  LinearEquiv.ofBijective ofEventuallyZeroLinear ⟨ofEventuallyZeroLinear_injective, fun x => by
    obtain ⟨B, hB⟩ := x.exists_tailBound
    have hzero : ∀ i > B.start, x.coeff i = 0 := by
      intro i hi
      apply IsNilpotent.eq_zero
      refine ⟨B.exponent + 1, ?_⟩
      have h := Ideal.pow_mem_pow (hB i hi.le) (B.exponent + 1)
      rwa [B.nilpotent, Ideal.mem_bot] at h
    let a : {s : ℕ → R // ∃ n, ∀ i > n, s i = 0} := ⟨x.coeff, B.start, hzero⟩
    refine ⟨(WittCovector.coeffEquiv p k R).symm a, Full.ext fun i => ?_⟩
    exact congrFun (congrArg Subtype.val ((WittCovector.coeffEquiv p k R).apply_symm_apply a)) i⟩

theorem frobenius_bijective_of_perfect [PerfectRing R p] :
    Function.Bijective (frobenius (p := p) (k := k) (R := R)) := by
  constructor
  · intro x y he
    apply Full.ext
    intro i
    exact _root_.injective_frobenius R p (congrArg (fun z : Full p R => z.coeff i) he)
  · intro x
    obtain ⟨B, hB⟩ := x.exists_tailBound
    let e := (_root_.frobeniusEquiv R p).symm
    let T : TailBound R :=
      ⟨B.ideal.map e.toRingHom, B.start, B.exponent, by
        rw [← Ideal.map_pow, B.nilpotent, Ideal.map_bot]⟩
    let y : Full p R := ⟨fun i => e (x.coeff i), ⟨T, fun i hi => Ideal.mem_map_of_mem e.toRingHom
      (hB i hi)⟩⟩
    refine ⟨y, Full.ext fun i => ?_⟩
    exact frobeniusEquiv_symm_pow_p R p (x.coeff i)

end Langlands.WittCovector.Full

namespace Langlands.DieudonneCovectors

private theorem surjective_of_semilinear_injective {R M : Type*} [Ring R] [AddCommGroup M]
    [Module R M] [IsArtinian R M] {σ : R →+* R} [RingHomSurjective σ]
    (f : M →ₛₗ[σ] M) (hf : Injective f) : Surjective f := by
  have h := ‹IsArtinian R M›
  contrapose h
  rw [IsArtinian, WellFoundedLT]
  refine (RelEmbedding.natGT (fun n => ((Submodule.map f)^[n]) (⊤ : Submodule R M)) ?_).not_wellFounded
  intro n
  rw [Function.iterate_succ_apply, Submodule.map_top]
  exact ((Submodule.map_strictMono_of_injective hf).iterate n)
    (lt_top_iff_ne_top.mpr (fun htop => h (LinearMap.range_eq_top.mp htop)))

section PerfectAlgebra

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type*) [CommRing A] [Algebra k A] [CharP A p]

/-- A reduced finite-dimensional algebra over a perfect field is perfect. -/
theorem perfectRing_of_reduced_finite [Module.Finite k A] [IsReduced A] : PerfectRing A p := by
  let : RingHomSurjective (_root_.frobenius k p) := ⟨surjective_frobenius k p⟩
  let : IsArtinian k A := inferInstance
  exact ⟨frobenius_inj A p,
    surjective_of_semilinear_injective (LinearMap.frobenius k A p) (frobenius_inj A p)⟩

local instance baseFrobeniusInvPair :
    RingHomInvPair (_root_.frobeniusEquiv k p).toRingHom (_root_.frobeniusEquiv k p).symm.toRingHom :=
  RingHomInvPair.of_ringEquiv (_root_.frobeniusEquiv k p)

local instance baseFrobeniusInvPairSymm :
    RingHomInvPair (_root_.frobeniusEquiv k p).symm.toRingHom (_root_.frobeniusEquiv k p).toRingHom :=
  RingHomInvPair.of_ringEquiv_symm (_root_.frobeniusEquiv k p)

/-- Frobenius on a tensor product over a perfect field is the tensor
of the semilinear Frobenius maps. -/
def tensorFrobenius [PerfectRing A p] : A ⊗[k] A ≃ₛₗ[(_root_.frobeniusEquiv k p).toRingHom]
    A ⊗[k] A :=
  let f : A →ₛₗ[(_root_.frobeniusEquiv k p).toRingHom] A := LinearMap.frobenius k A p
  let E : A ≃ₛₗ[(_root_.frobeniusEquiv k p).toRingHom] A :=
    LinearEquiv.ofBijective f (bijective_frobenius A p)
  TensorProduct.congr E E

theorem tensorFrobenius_apply [PerfectRing A p] [CharP (A ⊗[k] A) p] (x : A ⊗[k] A) :
    tensorFrobenius p k A x = x ^ p := by
  have h : (tensorFrobenius p k A).toLinearMap = LinearMap.frobenius k (A ⊗[k] A) p := by
    apply TensorProduct.ext'
    intro a b
    change tensorFrobenius p k A (a ⊗ₜ[k] b) = (a ⊗ₜ[k] b) ^ p
    rw [Algebra.TensorProduct.tmul_pow]
    rfl
  exact LinearMap.congr_fun h x

end PerfectAlgebra

section Primitive

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]
variable (A : Type*) [CommRing A] [Bialgebra k A] [CharP A p]

/-- On a perfect coordinate algebra the primitive covector Frobenius
is bijective. The tensor-product Frobenius reflects primitivity. -/
theorem frobenius_bijective_of_perfect [PerfectRing A p] :
    Function.Bijective (frobenius p k A) := by
  have hinj := (WittCovector.Full.frobenius_bijective_of_perfect p k A).injective
  refine ⟨fun x y h => Subtype.ext (hinj (congrArg Subtype.val h)), ?_⟩
  intro x
  obtain ⟨y, hy⟩ := (WittCovector.Full.frobenius_bijective_of_perfect p k A).surjective x.val
  let : CharP (A ⊗[k] A) p := bialgebraCharP p k _
  let : PerfectRing (A ⊗[k] A) p := ⟨by
    change Function.Bijective (fun z : A ⊗[k] A => z ^ p)
    simp only [← tensorFrobenius_apply p k A]
    exact (tensorFrobenius p k A).bijective⟩
  have hprim : y ∈ primitives p k A := by
    apply (mem_primitives_iff p k A).mpr
    apply (WittCovector.Full.frobenius_bijective_of_perfect p k (A ⊗[k] A)).injective
    rw [map_add, ← WittCovector.Full.map_frobenius, ← WittCovector.Full.map_frobenius,
      ← WittCovector.Full.map_frobenius, hy]
    exact (mem_primitives_iff p k A).mp x.property
  exact ⟨⟨y, hprim⟩, Subtype.ext hy⟩

/-- Frobenius on the primitive covectors of a finite reduced coordinate
bialgebra is bijective. -/
theorem frobenius_bijective_of_finite_reduced [Module.Finite k A] [IsReduced A] :
    Function.Bijective (frobenius p k A) := by
  let : PerfectRing A p := perfectRing_of_reduced_finite p k A
  exact frobenius_bijective_of_perfect p k A

attribute [local instance] cotangentWittModule frobeniusSurjective

private theorem augmentation_pow_two [PerfectRing A p] :
    (augmentation k A) ^ 2 = augmentation k A := by
  apply le_antisymm (Ideal.pow_le_self two_ne_zero)
  intro a ha
  obtain ⟨b, hb⟩ := surjective_frobenius A p a
  change b ^ p = a at hb
  have hbI : b ∈ augmentation k A := by
    change Bialgebra.counitAlgHom k A b = 0
    apply injective_frobenius k p
    change (Bialgebra.counitAlgHom k A b) ^ p = (0 : k) ^ p
    rw [← map_pow, hb, zero_pow (Fact.out : p.Prime).ne_zero]
    exact ha
  rw [← hb]
  exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow hbI p)

/-- The zeroth coefficient induces the cotangent equivalence for a perfect
coordinate algebra. Both the Frobenius quotient and the cotangent vanish. -/
def cotangentEquivOfPerfect [PerfectRing A p] :
    (primitives p k A ⧸ LinearMap.range (frobenius p k A)) ≃ₗ[WittVector p k]
      (augmentation k A).Cotangent := by
  let : Subsingleton (primitives p k A ⧸ LinearMap.range (frobenius p k A)) := by
    rw [LinearMap.range_eq_top.mpr (frobenius_bijective_of_perfect p k A).surjective]
    infer_instance
  let : Subsingleton (augmentation k A).Cotangent :=
    (Ideal.cotangent_subsingleton_iff _).mpr (by
      change augmentation k A * augmentation k A = augmentation k A
      rw [← pow_two, augmentation_pow_two p k A])
  exact LinearEquiv.ofBijective (cotangentQuotient p k A)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun x => ⟨0, Subsingleton.elim _ _⟩⟩

end Primitive

section FiniteEtale

open _root_.AlgebraicGeometry CategoryTheory Opposite
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual

universe u

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]

attribute [local instance] coordinateCharP

/-- Arithmetic Frobenius is bijective on the primitive module of an actual
finite étale commutative group scheme over the perfect field. -/
theorem frobenius_bijective_of_finiteEtale (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [IsAffine G.X.left] [IsFinite G.X.hom] [Etale G.X.hom] :
    Function.Bijective (frobenius p k (hopfAlgebra G.toGrp)) := by
  let A := hopfAlgebra G.toGrp
  let T := (hopfSpec (CommRingCat.of k)).obj (op A)
  let : AlgebraicGeometry.IsReduced G.X.left :=
    AlgebraicGeometry.EtaleReduced.isReduced_of_etale_to_field k G.X.hom
  let e : T.X.left ≅ G.X.left :=
    (Over.forget _).mapIso ((Grp.forget _).mapIso (hopfSpecIso G.toGrp))
  let : IsIso e.hom := inferInstance
  let : IsOpenImmersion e.hom := IsOpenImmersion.of_isIso e.hom
  let : AlgebraicGeometry.IsReduced T.X.left := isReduced_of_isOpenImmersion e.hom
  let : _root_.IsReduced A := (_root_.AlgebraicGeometry.affine_isReduced_iff (CommRingCat.of A)).mp
    (inferInstance : AlgebraicGeometry.IsReduced T.X.left)
  let : Module.Finite k A := hopfAlgebra_finite G.toGrp
  exact frobenius_bijective_of_finite_reduced p k A

end FiniteEtale

end Langlands.DieudonneCovectors
