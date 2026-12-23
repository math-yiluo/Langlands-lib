import Langlands.Endoscopy.EllipticSL2.TorusExtension
import Langlands.HarmonicAnalysis.Distribution.ClosedRestrictionProof

/-! # Invariant tests on the elliptic torus in trace coordinates -/

noncomputable section

open scoped MatrixGroups QuadraticAlgebra
open Langlands.HarmonicAnalysis

namespace Langlands.Endoscopy.EllipticSL2

section Field

variable {F : Type} [Field F] {d : F}

/-- The trace of a norm-one element in the two-dimensional representation. -/
def torusTrace (z : Torus d) : F := (embed d z).val.trace

@[simp] theorem torusTrace_inv (z : Torus d) : torusTrace z⁻¹ = torusTrace z := by
  rw [torusTrace, torusTrace, trace_embed, trace_embed, torus_inv_val]
  simp

theorem torusTrace_eq_iff [CharZero F] [Fact (¬ IsSquare d)] (z w : Torus d) :
    torusTrace z = torusTrace w ↔ z = w ∨ z = w⁻¹ := by
  constructor
  · intro h
    rw [torusTrace, torusTrace, trace_embed, trace_embed] at h
    have hr := mul_left_cancel₀ (two_ne_zero : (2 : F) ≠ 0) h
    have hz := norm_one z
    have hw := norm_one w
    rw [QuadraticAlgebra.norm_def, hr] at hz
    rw [QuadraticAlgebra.norm_def] at hw
    have hd : d ≠ 0 := fun h => (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero)
    have he : z.val.val.im ^ 2 = w.val.val.im ^ 2 := by
      apply mul_left_cancel₀ hd
      linear_combination hw - hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hi | hi
    · exact Or.inl (Subtype.ext (Units.ext (QuadraticAlgebra.ext hr hi)))
    · right
      apply Subtype.ext
      apply Units.ext
      rw [torus_inv_val]
      apply QuadraticAlgebra.ext <;> simp [hr, hi]
  · rintro (rfl | rfl) <;> simp

end Field

attribute [local instance high] torusTopology
attribute [local instance] torus_compact

variable {F : Type} [NontriviallyNormedField F] {d : F}

theorem continuous_torusTrace (d : F) : Continuous (torusTrace (d := d)) :=
  (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp
    (embed_isEmbedding d).continuous).matrix_trace

/-- The subspace fixed by inversion in the Schwartz–Bruhat space of the torus. -/
def evenTests (d : F) : Submodule ℂ (SchwartzBruhat (Torus d)) where
  carrier := {g | ∀ z, g z⁻¹ = g z}
  zero_mem' _ := rfl
  add_mem' hf hg z := congrArg₂ (· + ·) (hf z) (hg z)
  smul_mem' c _ hf z := congrArg (c • ·) (hf z)

variable [ProperSpace F] [Fact (¬ IsSquare d)]

/-- Pullback of field tests by the trace on the compact torus. -/
def traceTest (d : F) [Fact (¬ IsSquare d)] : SchwartzBruhat F →ₗ[ℂ] SchwartzBruhat (Torus d) where
  toFun f := ⟨f ∘ torusTrace, f.locallyConstant.comp_continuous (continuous_torusTrace d),
    HasCompactSupport.of_compactSpace _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem traceTest_apply (f : SchwartzBruhat F) (z : Torus d) :
    traceTest d f z = f (torusTrace z) := rfl

variable [CharZero F] [TotallyDisconnectedSpace F]

theorem exists_trace_test (g : Torus d → ℂ) (hl : IsLocallyConstant g)
    (hi : ∀ z, g z⁻¹ = g z) : ∃ f : SchwartzBruhat F, ∀ z, f (torusTrace z) = g z := by
  let p := torusTrace (d := d)
  have hp : Continuous p := continuous_torusTrace d
  have hc := isCompact_range hp
  have := isCompact_iff_compactSpace.mp hc
  let q := Set.rangeFactorization p
  have hq : Continuous q := hp.subtype_mk _
  have hsurj : Function.Surjective q := by
    rintro ⟨_,z,rfl⟩
    exact ⟨z,rfl⟩
  let G := fun x => g (hsurj x).choose
  have he : G ∘ q = g := by
    funext z
    have ht : p (hsurj (q z)).choose = p z := congrArg Subtype.val (hsurj (q z)).choose_spec
    rcases (torusTrace_eq_iff _ _).mp ht with h|h
    · exact congrArg g h
    · exact (congrArg g h).trans (hi z)
  have hG : IsLocallyConstant G := by
    intro S
    rw [← (hq.isClosedMap.isQuotientMap hq hsurj).isCoinducing.isOpen_preimage,
      ← Set.preimage_comp, he]
    exact hl S
  let φ : SchwartzBruhat (Set.range p) := ⟨G,hG,HasCompactSupport.of_compactSpace _⟩
  obtain ⟨f,hf⟩ := SchwartzBruhat.closedRestrictionSurjective F _ hc.isClosed φ
  exact ⟨f, fun z => (congrArg (fun b : SchwartzBruhat (Set.range p) => b (q z)) hf).trans
    (congrFun he z)⟩

theorem range_traceTest (d : F) [Fact (¬ IsSquare d)] :
    LinearMap.range (traceTest d) = evenTests d := by
  apply Submodule.ext
  intro g
  constructor
  · rintro ⟨f,rfl⟩ z
    simp
  · intro h
    obtain ⟨f,hf⟩ := exists_trace_test g g.locallyConstant h
    exact ⟨f, Subtype.ext (funext hf)⟩

end Langlands.Endoscopy.EllipticSL2
