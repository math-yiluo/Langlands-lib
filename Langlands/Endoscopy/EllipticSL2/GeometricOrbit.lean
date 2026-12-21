import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.Endoscopy.EllipticSL2.Orbital
import Langlands.Endoscopy.StableOrbit.Orbital
import Mathlib.FieldTheory.Galois.Infinite

/-! # The elliptic trace fibre as the fixed part of a geometric conjugacy orbit -/

noncomputable section

open Filter
open scoped MatrixGroups Topology

namespace Langlands.Endoscopy.EllipticSL2.Geometric

open TwistedConjugacy StableOrbit

variable {F K : Type} [Field F] [Field K] [Algebra F K]

/-- Keep the conjugation action separate from multiplication of matrices. -/
@[ext] structure Point (K : Type) [Field K] where
  mat : SL(2, K)

instance : MulAction (SL(2, K)) (Point K) where
  smul g x := ⟨g * x.mat * g⁻¹⟩
  one_smul x := by change Point.mk (1 * _ * (1 : SL(2, K))⁻¹) = x; simp
  mul_smul g h x := by
    change Point.mk (g * h * x.mat * (g * h)⁻¹) = Point.mk (g * (h * x.mat * h⁻¹) * g⁻¹)
    rw [mul_inv_rev]; simp only [mul_assoc]

scoped instance galoisAction : MulDistribMulAction (K ≃ₐ[F] K) (SL(2, K)) where
  smul σ := Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom
  one_smul g := by ext i j; rfl
  mul_smul σ τ g := by ext i j; rfl
  smul_one σ := map_one (Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom)
  smul_mul σ := map_mul (Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom)

instance : MulAction (K ≃ₐ[F] K) (Point K) where
  smul σ x := ⟨σ • x.mat⟩
  one_smul x := by change Point.mk ((1 : K ≃ₐ[F] K) • x.mat) = x; rw [one_smul]
  mul_smul σ τ x := by change Point.mk ((σ * τ) • x.mat) = Point.mk (σ • τ • x.mat); rw [mul_smul]

scoped instance : SMulDistribClass (K ≃ₐ[F] K) (SL(2, K)) (Point K) where
  smul_distrib_smul σ g x := by
    change Point.mk (σ • (g * x.mat * g⁻¹)) = Point.mk ((σ • g) * (σ • x.mat) * (σ • g)⁻¹)
    rw [smul_mul', smul_mul', smul_inv']

variable (F K)

abbrev extend : SL(2, F) →* SL(2, K) := Matrix.SpecialLinearGroup.map (algebraMap F K)

theorem extend_injective : Function.Injective (extend F K) := by
  intro x y h
  ext i j
  exact (algebraMap F K).injective (congrArg (fun a : SL(2, K) => a.val i j) h)

theorem fixed_extend (δ : SL(2, F)) (σ : K ≃ₐ[F] K) : σ • extend F K δ = extend F K δ := by
  ext i j
  exact σ.commutes (δ.val i j)

/-- A rational matrix viewed as a fixed point of the geometric space. -/
def point (δ : SL(2, F)) : MulAction.fixedPoints (K ≃ₐ[F] K) (Point K) :=
  ⟨⟨extend F K δ⟩, fun σ => Point.ext (fixed_extend F K δ σ)⟩

variable [IsGalois F K]

theorem exists_of_fixed (g : SL(2, K)) (hg : ∀ σ : K ≃ₐ[F] K, σ • g = g) :
    ∃ δ, extend F K δ = g := by
  have h : ∀ i j, ∃ a : F, algebraMap F K a = g.val i j := by
    intro i j
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro σ
    exact congrArg (fun a : SL(2, K) => a.val i j) (hg σ)
  choose a ha using h
  have hm : (algebraMap F K).mapMatrix (Matrix.of a) = g.val := Matrix.ext fun i j => ha i j
  refine ⟨⟨Matrix.of a, ?_⟩, Subtype.ext hm⟩
  apply (algebraMap F K).injective
  rw [RingHom.map_det, hm, g.property, map_one]

/-- Rational matrices are precisely the geometric matrices fixed entry by entry. -/
def fixedEquiv : SL(2, F) ≃* fixedGroup (K ≃ₐ[F] K) (SL(2, K)) :=
  MulEquiv.ofBijective ((extend F K).codRestrict (fixedGroup (K ≃ₐ[F] K) (SL(2, K)))
    (fixed_extend F K))
    ⟨fun _ _ h => extend_injective F K (congrArg Subtype.val h), fun g => by
      obtain ⟨δ, h⟩ := exists_of_fixed F K g.val g.property
      exact ⟨δ, Subtype.ext h⟩⟩

theorem action_lc (g : SL(2, K)) : IsLocallyConstant (fun σ : K ≃ₐ[F] K => σ • g) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro σ
  have he : ∀ᶠ τ : K ≃ₐ[F] K in 𝓝 σ, ∀ i j, τ (g.val i j) = σ (g.val i j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have ho := (stabilizer_isOpen_of_isIntegral (K := F) (g.val i j)).preimage
      (show Continuous (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) from continuous_const.mul continuous_id)
    have hs : σ ∈ (fun τ : K ≃ₐ[F] K => σ⁻¹ * τ) ⁻¹'
        (MulAction.stabilizer (K ≃ₐ[F] K) (g.val i j) : Set (K ≃ₐ[F] K)) := by simp
    filter_upwards [ho.mem_nhds hs] with τ ht
    exact σ.symm_apply_eq.mp ht
  filter_upwards [he] with τ ht
  ext i j
  exact ht i j

variable {F} [CharZero F] [IsAlgClosed K] {d : F} [Fact (¬ IsSquare d)]
  {z : Torus d}

abbrev base (z : Torus d) := point F K (embed d z)

/-- Scalar extension identifies the trace fibre with the fixed points in the orbit. -/
def pointEquiv (hz : z.val.val.im ≠ 0) : {δ : SL(2, F) // δ.val.trace = (embed d z).val.trace} ≃
    RationalPoint (SL(2, K)) (base K z) := by
  let f := fun δ : {δ : SL(2, F) // δ.val.trace = (embed d z).val.trace} =>
    (⟨(point F K δ.val).val, by
      obtain ⟨g, hg⟩ := isConj_iff.mp (((conjugacy F d z hz).1 K δ.val).mpr δ.property)
      exact ⟨⟨g, Point.ext hg⟩, (point F K δ.val).property⟩⟩ : RationalPoint (SL(2, K)) (base K z))
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (extend_injective F K (congrArg (fun p => p.val.mat) h))
  · intro p
    obtain ⟨δ, he⟩ := exists_of_fixed F K p.val.mat (fun σ => congrArg Point.mat (p.property.2 σ))
    obtain ⟨g, hg⟩ := p.property.1
    refine ⟨⟨δ, ((conjugacy F d z hz).1 K δ).mp (isConj_iff.mpr ⟨g, ?_⟩)⟩, Subtype.ext (Point.ext he)⟩
    exact (congrArg Point.mat hg).trans he.symm

/-- Passage to rational conjugacy classes over the same field. -/
def classesEquiv (hz : z.val.val.im ≠ 0) : matrixClasses z ≃ RationalClasses (SL(2, K)) (base K z) := by
  refine Quotient.congr (pointEquiv K hz) ?_
  intro x y
  change IsConj x.val y.val ↔ ∃ g : fixedGroup (K ≃ₐ[F] K) (SL(2, K)),
    g • (point F K y.val).val = (point F K x.val).val
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
    refine ⟨fixedEquiv F K g, Point.ext ?_⟩
    change extend F K g * extend F K y.val * (extend F K g)⁻¹ = extend F K x.val
    rw [← map_inv, ← map_mul, ← map_mul, hg]
  · rintro ⟨g, hg⟩
    obtain ⟨a, rfl⟩ := (fixedEquiv F K).surjective g
    refine IsConj.symm (isConj_iff.mpr ⟨a, extend_injective F K ?_⟩)
    rw [map_mul, map_mul, map_inv]
    exact congrArg Point.mat hg

variable {u : Fˣ}

/-- The two rational classes in the geometric orbit. -/
def twoClasses (hl : LocalClasses d) (hz : z.val.val.im ≠ 0) (hu : u ∉ normSubgroup d) :
    Bool ≃ RationalClasses (SL(2, K)) (base K z) :=
  (orbitEquiv hl hz hu).trans (classesEquiv K hz)

theorem exists_transporter (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool) :
    ∃ g : Transporter (SL(2, K)) (base K z),
      g.val • (base K z).val = (point F K (orbitRep z u i)).val := by
  obtain ⟨g, hg⟩ := (pointEquiv K hz ⟨orbitRep z u i, orbitRep_trace z u i⟩).property.1
  change g • (base K z).val = (point F K (orbitRep z u i)).val at hg
  exact ⟨⟨g, hg.symm ▸ (point F K (orbitRep z u i)).property⟩, hg⟩

theorem class_of_transporter (hl : LocalClasses d) (hz : z.val.val.im ≠ 0)
    (hu : u ∉ normSubgroup d) (i : Bool) (g : Transporter (SL(2, K)) (base K z))
    (hg : g.val • (base K z).val = (point F K (orbitRep z u i)).val) :
    rationalClass _ _ g = twoClasses K hl hz hu i := by
  apply congrArg (Quotient.mk _)
  exact Subtype.ext hg

end Langlands.Endoscopy.EllipticSL2.Geometric
