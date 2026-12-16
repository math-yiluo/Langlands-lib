import Langlands.GroupScheme.Rational.MaximalTorusRationalConjugacyFinitenessStatement
import Langlands.GroupScheme.Rational.TorusWeylGaloisAction

/-! # Realized Weyl cocycles and finite families of maximal tori -/

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

variable (F K : Type u) [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G)

local notation "b" => algebraBaseMap F K
local notation "cbc" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b)
local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange b) G
local notation "bc" => CategoryTheory.Functor.map (GroupScheme.baseChange b)
local notation "W_K" => relativeWeylGroup (T := cbc T) (bc i)

/-- The functions obtained from transporters to embedded maximal tori over `F`,
allowing all choices of geometric transporter. -/
def realizedTorusWeylCocycles : Set ((K ≃ₐ[F] K) → W_K) :=
  {c | ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
    IsMaximalTorus j ∧ ∃ (g : rationalPoints G_K) (e : cbc T ≅ cbc S)
      (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j),
      torusTransporterWeylCocycle F K i j hg = c}

/-- Realized projections satisfy the crossed-homomorphism law and are trivial
on the fixing subgroup of some finite intermediate field. -/
theorem realizedTorusWeylCocycles_subset [Algebra.IsAlgebraic F K]
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] :
    realizedTorusWeylCocycles F K i ⊆
      {c : (K ≃ₐ[F] K) → W_K |
        (∀ σ τ, c (σ * τ) = c σ * torusWeylGaloisAction F K i σ (c τ)) ∧
        ∃ E : IntermediateField F K, FiniteDimensional F E ∧
          ∀ σ ∈ E.fixingSubgroup, c σ = 1} := by
  rintro _ ⟨S, j, _, g, e, hg, rfl⟩
  exact ⟨torusTransporterWeylCocycle_mul F K i j hg,
    torusTransporterWeylCocycle_finite_fixing F K i j hg⟩

/-- Assemble finite families in the fibres of the realized Weyl cocycles.
The family for each fibre may depend on a transporter realizing its index. -/
theorem hasFiniteMaximalTorusConjugacyClasses_of_weyl_fibres
    (hfin : (realizedTorusWeylCocycles F K i).Finite)
    (htrans : ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
      IsMaximalTorus j → ∃ (g : rationalPoints G_K) (e : cbc T ≅ cbc S),
        bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j)
    (hfibre : ∀ (S₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j₀ : S₀.toGrp ⟶ G),
      IsMaximalTorus j₀ → ∀ (h : rationalPoints G_K) (e₀ : cbc T ≅ cbc S₀)
      (hh : bc i ≫ ((G_K).innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫ bc j₀),
      ∃ (n : ℕ) (U : Fin n → CommGroupScheme (Spec (CommRingCat.of F)))
        (k : ∀ a, (U a).toGrp ⟶ G), (∀ a, IsMaximalTorus (k a)) ∧
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
        IsMaximalTorus j → ∀ (g : rationalPoints G_K) (e : cbc T ≅ cbc S)
        (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j),
        (∀ σ, torusTransporterWeylCocycle F K i j hg σ =
          torusTransporterWeylCocycle F K i j₀ hh σ) → ∃ a, SubgroupConjugate j (k a)) :
    HasFiniteMaximalTorusConjugacyClasses G := by
  classical
  let D := realizedTorusWeylCocycles F K i
  have cover (c : D) :
      ∃ (n : ℕ) (U : Fin n → CommGroupScheme (Spec (CommRingCat.of F)))
        (k : ∀ a, (U a).toGrp ⟶ G), (∀ a, IsMaximalTorus (k a)) ∧
      ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (j : S.toGrp ⟶ G),
        IsMaximalTorus j → ∀ (g : rationalPoints G_K) (e : cbc T ≅ cbc S)
        (hg : bc i ≫ ((G_K).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ bc j),
        torusTransporterWeylCocycle F K i j hg = c.val → ∃ a, SubgroupConjugate j (k a) := by
    obtain ⟨S₀, j₀, hj₀, h, e₀, hh, hc⟩ := c.property
    obtain ⟨n, U, k, hk, hcov⟩ := hfibre S₀ j₀ hj₀ h e₀ hh
    exact ⟨n, U, k, hk, fun S j hj g e hg heq =>
      hcov S j hj g e hg (congrFun (heq.trans hc.symm))⟩
  choose n U k hk hcov using cover
  let : Fintype D := hfin.fintype
  let A := Σ c : D, Fin (n c)
  let r := Fintype.equivFin A
  refine ⟨Fintype.card A, fun a => U (r.symm a).1 (r.symm a).2,
    fun a => k (r.symm a).1 (r.symm a).2, fun a => hk _ _, ?_⟩
  intro S j hj
  obtain ⟨g, e, hg⟩ := htrans S j hj
  let c : D := ⟨torusTransporterWeylCocycle F K i j hg, S, j, hj, g, e, hg, rfl⟩
  obtain ⟨a, ha⟩ := hcov c S j hj g e hg rfl
  refine ⟨r ⟨c, a⟩, ?_⟩
  exact Eq.mpr (congrArg (fun y : A => SubgroupConjugate j (k y.1 y.2))
    (r.symm_apply_apply ⟨c, a⟩)) ha

end Langlands.GroupScheme
