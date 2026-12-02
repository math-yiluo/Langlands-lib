import Langlands.MathlibBase
import WeilConjectures.TraceFormula.ContractingGraphCriterion
import WeilConjectures.TraceFormula.Main

/-!
# The local term of the graph of a constant endomorphism

Let `X` be a scheme over a field `k` and `x` a `k`-rational point of `X`. The constant
endomorphism `X ⟶ Spec k ⟶ X` through `x` has fixed locus the point `x` itself. Its graph
correspondence on the constant complex `ℚ̄_ℓ`, with the canonical coefficient map, has local term
`1` along that point.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- The stalk of the spectrum of a field at its point has zero maximal ideal. -/
lemma maximalIdeal_stalk_spec_field_eq_bot (K : Type u) [Field K] (p : Spec (CommRingCat.of K)) :
    maximalIdeal ((Spec (CommRingCat.of K)).presheaf.stalk p) = ⊥ := by
  have : p.asIdeal.IsPrime := PrimeSpectrum.isPrime p
  let : Algebra K ((Spec (CommRingCat.of K)).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra (CommRingCat.of K) p
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of K)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk (CommRingCat.of K) p
  rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal
      ((Spec (CommRingCat.of K)).presheaf.stalk p),
    Ideal.eq_bot_of_prime p.asIdeal, Ideal.map_bot]

/-- A morphism of schemes factoring through the spectrum of a field kills the maximal ideal of
every stalk: its stalk maps send the maximal ideal to `0`. -/
lemma map_maximalIdeal_stalkMap_comp_spec_field_eq_bot {K : Type u} [Field K] {X Y : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of K)) (g : Spec (CommRingCat.of K) ⟶ Y) (y : X) :
    (maximalIdeal (Y.presheaf.stalk ((f ≫ g) y))).map ((f ≫ g).stalkMap y).hom = ⊥ := by
  rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_bot]
  have e : ((f ≫ g).stalkMap y).hom a = (f.stalkMap y).hom ((g.stalkMap (f y)).hom a) := by
    rw [Scheme.Hom.stalkMap_comp]
    rfl
  have h1 : (g.stalkMap (f y)).hom a ∈
      maximalIdeal ((Spec (CommRingCat.of K)).presheaf.stalk (f y)) :=
    map_nonunit (g.stalkMap (f y)).hom a ha
  rw [maximalIdeal_stalk_spec_field_eq_bot, Ideal.mem_bot] at h1
  rw [e, h1, map_zero]

namespace ConstantGraph

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding

variable (ℓ) in
/-- The graph correspondence `(X, 𝟙, h)` of an endomorphism `h` on the constant complex
`ℚ̄_ℓ`, with the canonical coefficient map `h^* ℚ̄_ℓ ≅ ℚ̄_ℓ`. -/
abbrev unitGraph (h : X ⟶ X) :=
  Correspondence.ofGraph (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) h
    (Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)).inv

/-- The constant endomorphism `X ⟶ Spec k ⟶ X` through a rational point `x`. -/
abbrev const (x : RationalPoint X) : X ⟶ X :=
  toPoint X ≫ x

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] in
lemma comp_const (x : RationalPoint X) : x ≫ const x = x := by
  rw [const, ← Category.assoc, comp_toPoint, toPoint_ext (toPoint (point k)) (𝟙 _),
    Category.id_comp]

omit [Fact (ringChar k).Prime] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] in
/-- The stalk map of a constant endomorphism kills the maximal ideal. -/
lemma map_maximalIdeal_stalkMap_const_le_sq (x : RationalPoint X) (y : X.left) :
    (maximalIdeal (X.left.presheaf.stalk ((const x).left y))).map
        ((const x).left.stalkMap y).hom ≤ maximalIdeal (X.left.presheaf.stalk y) ^ 2 := by
  have := map_maximalIdeal_stalkMap_comp_spec_field_eq_bot (toPoint X).left x.left y
  exact (le_of_eq this).trans bot_le

variable (ℓ) in
/-- The fixed locus of the graph of the constant endomorphism through `x` is the point `x`:
a morphism `g : T ⟶ X` satisfies `g = g ≫ toPoint X ≫ x` exactly when it factors through `x`. -/
def constFixedLocus (x : RationalPoint X) : (unitGraph ℓ (const x)).FixedLocus where
  F := point k
  ι := x
  w := by
    change x ≫ 𝟙 X = x ≫ const x
    rw [Category.comp_id, comp_const]
  isLimit := Fork.IsLimit.mk _ (fun s ↦ toPoint s.pt)
    (fun s ↦ by
      have h (g : s.pt ⟶ X) (hg : g ≫ 𝟙 X = g ≫ toPoint X ≫ x) : toPoint s.pt ≫ x = g := by
        rw [Category.comp_id, ← Category.assoc, comp_toPoint] at hg
        exact hg.symm
      exact h s.ι s.condition)
    (fun _ _ _ ↦ toPoint_ext _ _)

/-- The stalk map of the canonical coefficient map of the graph of a constant endomorphism, at
its fixed point, is the identity. -/
lemma graphStalkMap_unit_const (x : RationalPoint X) :
    Correspondence.graphStalkMap (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) (const x)
      (Functor.Monoidal.εIso
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (const x))).inv x
      (comp_const x) = 𝟙 _ := by
  rw [← cancel_mono (Functor.Monoidal.εIso
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x)).inv, Category.id_comp]
  unfold Correspondence.graphStalkMap
  simp only [Category.assoc]
  exact WeilBoundedConstructible.eqToHom_comp_upperStarComp_hom_app_unit x (const x)
    (comp_const x).symm _

/-- **The local term of the graph of a constant endomorphism is `1`.** For a rational point `x`
of `X` and the constant endomorphism `h = x ∘ a_X`, the local term of the trace class of the
graph correspondence `(X, 𝟙, h)` of `ℚ̄_ℓ`, along an open and closed part `B` of a fixed locus
whose underlying set is the point `x`, is `1`. The correspondence is contracting at `x`, as
`h^♯` kills the maximal ideal, so the local term is the trace of the stalk map, which is the
identity of the rank-one stalk. -/
theorem localTerm_traceClass_unitGraph_const_eq_one (x : RationalPoint X)
    (F : (unitGraph ℓ (const x)).FixedLocus) {B : Over (Spec (.of k))} [QuasiCompact B.hom]
    [IsProper B.hom] (j : B ⟶ F.F) [IsOpenImmersion j.left] [IsClosedImmersion j.left]
    (hB : Set.range j.left.base = {(F.liftPoint x (by
      change x ≫ 𝟙 X = x ≫ const x
      rw [Category.comp_id, comp_const])).left.base (default : Spec (.of k))}) :
    ((unitGraph ℓ (const x)).traceClass F).localTerm j = 1 := by
  have hc := Correspondence.isContractingAt_ofGraph_of_map_maximalIdeal_le_sq (const x)
    (Functor.Monoidal.εIso
      (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ (const x))).inv x
    (comp_const x) (map_maximalIdeal_stalkMap_const_le_sq x _)
  let e := (Functor.Monoidal.εIso
    (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x)).symm
  let _ : HasRightDual (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) := ⟨𝟙_ _⟩
  let _ : ExactPairing ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).obj
      (𝟙_ _)) (𝟙_ _) := exactPairingCongrLeft e
  let _ : HasRightDual ((boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ x).obj
      (𝟙_ _)) := ⟨𝟙_ _⟩
  have h2 := categoricalTrace_conj e (𝟙 _)
  rw [Category.id_comp, e.inv_hom_id, categoricalTrace_id_tensorUnit] at h2
  rw [Correspondence.localTerm_traceClass_ofGraph_eq_trace_of_isContractingAt _ _ F x hc j hB,
    graphStalkMap_unit_const (ℓ := ℓ) x]
  exact h2.symm

end ConstantGraph

end Langlands.Henniart.Laumon
