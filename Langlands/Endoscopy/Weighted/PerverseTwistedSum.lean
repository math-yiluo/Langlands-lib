import Langlands.Endoscopy.Weighted.TraceTwistedSum
import Langlands.Ngo.Nonstandard.PerverseTrace

/-! # Twisted trace identities from perverse comparison on an open -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj
namespace Langlands.Endoscopy.Weighted.WeilTrace
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard

attribute [local instance 30000] adicDerived
set_option maxHeartbeats 2000000
universe u
variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

variable {ι : Type*} [Fintype ι]

/-- An arithmetic comparison complex realizing the shifted twisted sum.
The perverse comparison is required only after restriction, with no boundary
subquotients on either side. -/
def OpenSum (K : Db ℓ X.left) (r : ι → ℕ) (F : ι → WeilComplex k ℓ X.left) : Prop :=
  ∃ (L : Db ℓ X.left) (U : Scheme.{u}) (j : U ⟶ X.left) (_ : IsOpenImmersion j)
      (hj : PreservesHeart ℓ j) (hX : HasMiddleCut ℓ X.left 0),
    Nonempty ((weilRealization k ℓ X).obj L ≅ twistedSum r F) ∧
    ∀ i : ℤ, let P := (perverseCohomology ℓ X.left hX i).obj K
             let Q := (perverseCohomology ℓ X.left hX i).obj L
             let J := restrictHeart ℓ j hj
             NoBoundarySubquotients J P ∧ NoBoundarySubquotients J Q ∧
               CommonSemisimplification (J.obj P) (J.obj Q)

variable {ℓ X}

/-- The comparison on the open determines traces at every point of the ambient scheme. -/
theorem OpenSum.trace {K : Db ℓ X.left} {r : ι → ℕ} {F : ι → WeilComplex k ℓ X.left}
    (H : OpenSum ℓ X K r F) (n : ℕ) (y : X.hom.fieldPoints (FiniteField.galoisExtension k n)) :
    arithmeticTrace ℓ X n y K =
      ∑ i, ((Nat.card k : PadicAlgCl ℓ) ^ n) ^ r i * (F i).traceFunction n y := by
  obtain ⟨L, U, j, hjopen, hj, hX, ⟨e⟩, hp⟩ := H
  have hk : IsFiniteOrGeometric k := .inl inferInstance
  have hℓ : ringChar k ≠ ℓ := Fact.out
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := ⟨⟩
  have : TopologicalSpace.NoetherianSpace U := j.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact j := ⟨fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _⟩
  let _ := abelianMiddle k hk ℓ hℓ X.left X.hom
  let _ := abelianMiddle k hk ℓ hℓ U (j ≫ X.hom)
  obtain ⟨_, I, hI⟩ := openIntermediate k hk ℓ hℓ X.left U X.hom j
  have he := arithmeticTrace_eq_of_perverse ℓ X n y hX K L (fun i =>
    (commonSemisimplification_iff hI (hp i).1 (hp i).2.1).mpr (hp i).2.2)
  exact he.trans ((WeilComplex.traceFunction_eq_of_iso e n y).trans (trace_twistedSum n y r F))

/-- Complex values of the traces at a rational point. -/
theorem OpenSum.map_trace_one {K : Db ℓ X.left} {r : ι → ℕ} {F : ι → WeilComplex k ℓ X.left}
    (H : OpenSum ℓ X K r F) (y : X.hom.fieldPoints (FiniteField.galoisExtension k 1))
    (φ : PadicAlgCl ℓ →+* ℂ) :
    φ (arithmeticTrace ℓ X 1 y K) = ∑ i, (Nat.card k : ℂ) ^ r i * φ ((F i).traceFunction 1 y) := by
  rw [H.trace 1 y, map_sum]
  simp only [pow_one, map_mul, map_pow, map_natCast]

end Langlands.Endoscopy.Weighted.WeilTrace
