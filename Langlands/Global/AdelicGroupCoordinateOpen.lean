import Langlands.Global.AdelicGroupLocalPoints

/-!
# Regular functions from natural coordinates, and open integrality conditions

For an affine group scheme `G` over a commutative ring `R`, a family of maps
`G(A) → A`, one for every `R`-algebra `A`, compatible with every algebra homomorphism, is
evaluation of a regular function of `G` (Yoneda's lemma, applied to the universal point
`G(Γ(G, 𝒪_G))`).  This is `exists_regularFunction_of_natural`.

For an affine group scheme `G` over a number field `F` and local subsets `U i ⊆ G(F_i)`, all
open, which at almost every finite place `v` are cut out by integrality of finitely many fixed
regular functions, the set of adelic points `x` with `x_i ∈ U i` for every place `i` outside
an arbitrary set `T` of places is open in `G(𝔸_F)`.  This is
`AdelicGroupPoints.isOpen_forall_atPlace_mem`; it follows from the description of the topology
of `G(𝔸_F)` by the values of regular functions and the openness in the finite adele ring of
the sets `{f | f_v ∈ O_v for all v in a given set}`
(`RestrictedProduct.isOpen_forall_imp_mem`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField Filter IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false

variable {R : Type u} [CommRing R] (G : GroupScheme (Spec (CommRingCat.of R)))
  [IsAffine G.X.left]

/-- Every point of an affine group scheme is the image of the universal point over its
coordinate ring under the algebra homomorphism the point corresponds to. -/
theorem eq_affinePointMap_universal (A : CommAlgCat.{u} (CommRingCat.of R))
    (p : G.affinePoints A) :
    p = G.affinePointMap
      (CommAlgCat.ofHom (affineSchemePointEquiv R G.X A p).toAlgHom :
        CommAlgCat.of R (AffineCoordinateRing R G.X) ⟶ A)
      ((affineSchemePointEquiv R G.X (AffineCoordinateRing R G.X)).symm
        (AlgPoint.ofAlgHom (AlgHom.id R (AffineCoordinateRing R G.X)))) := by
  apply G.affinePointEvaluation_injective A
  funext b
  show G.affinePointEvaluation A p b = G.affinePointEvaluation A (G.affinePointMap _ _) b
  rw [G.affinePointEvaluation_map, ← G.affineSchemePointEquiv_evaluation A p,
    ← G.affineSchemePointEquiv_evaluation, Equiv.apply_symm_apply]
  rfl

/-- Yoneda's lemma for an affine group scheme: a family of maps `G(A) → A`, natural in the
algebra `A`, is evaluation of a regular function. -/
theorem exists_regularFunction_of_natural
    (φ : ∀ A : CommAlgCat.{u} (CommRingCat.of R), G.affinePoints A → A)
    (hφ : ∀ (A B : CommAlgCat.{u} (CommRingCat.of R)) (f : A ⟶ B) (p : G.affinePoints A),
      φ B (G.affinePointMap f p) = f (φ A p)) :
    ∃ a : Γ(G.X.left, ⊤), ∀ (A : CommAlgCat.{u} (CommRingCat.of R)) (p : G.affinePoints A),
      G.affinePointEvaluation A p a = φ A p := by
  let D : CommAlgCat.{u} (CommRingCat.of R) := CommAlgCat.of R (AffineCoordinateRing R G.X)
  let univ : G.affinePoints D := (affineSchemePointEquiv R G.X (AffineCoordinateRing R G.X)).symm
    (AlgPoint.ofAlgHom (AlgHom.id R (AffineCoordinateRing R G.X)))
  refine ⟨φ D univ, fun A p => ?_⟩
  rw [← G.affineSchemePointEquiv_evaluation]
  conv_rhs => rw [G.eq_affinePointMap_universal A p, hφ]
  rfl

end Langlands.GroupScheme

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

variable (F : Type u) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Let `U i ⊆ G(F_i)` be open subsets such that, at almost every finite place `v`, a local
point lies in `U v` exactly when finitely many fixed regular functions take integral values
on it.  Then for every set `T` of places, the adelic points whose local points at the places
outside `T` lie in the `U i` form an open subset of `G(𝔸_F)`. -/
theorem isOpen_forall_atPlace_mem (U : ∀ i : Place F, Set (PlaceGroupPoints F G i))
    (hU : ∀ i, IsOpen (U i)) {J : Type*} [Finite J] (a : J → Γ(G.X.left, ⊤))
    (ha : ∀ᶠ v : FinitePlace F in cofinite, ∀ k : PlaceGroupPoints F G (.inr v),
      k ∈ U (.inr v) ↔ ∀ j, G.affinePointEvaluation (placeCompletion F (.inr v)) k (a j) ∈
        v.adicCompletionIntegers F)
    (T : Set (Place F)) :
    IsOpen {x : AdelicGroupPoints F G | ∀ i, i ∉ T → atPlace F G i x ∈ U i} := by
  set S : Set (FinitePlace F) := {v | ¬ ∀ k : PlaceGroupPoints F G (.inr v),
      k ∈ U (.inr v) ↔ ∀ j, G.affinePointEvaluation (placeCompletion F (.inr v)) k (a j) ∈
        v.adicCompletionIntegers F} with hS
  have hSfin : S.Finite := ha
  set Bad : Set (Place F) := (Set.range Sum.inl ∪ Sum.inr '' S) \ T with hBad
  have hBadfin : Bad.Finite := ((Set.finite_range _).union (hSfin.image _)).sdiff
  -- The finite-adele condition at the good places outside `T`.
  set B : Set (FiniteAdeleRing (𝓞 F) F) :=
    {f | ∀ v, (Sum.inr v ∉ T ∧ v ∉ S) → f.1 v ∈ v.adicCompletionIntegers F} with hB
  have hBopen : IsOpen B :=
    RestrictedProduct.isOpen_forall_imp_mem (fun v => Valued.isOpen_valuationSubring _)
  have heq : {x : AdelicGroupPoints F G | ∀ i, i ∉ T → atPlace F G i x ∈ U i} =
      (⋂ i ∈ Bad, atPlace F G i ⁻¹' U i) ∩
        ⋂ j, (fun x : AdelicGroupPoints F G =>
          (G.affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) x (a j)).2) ⁻¹' B := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx
      refine ⟨fun i hi => hx i hi.2, fun j v hv => ?_⟩
      have hgood : ∀ k : PlaceGroupPoints F G (.inr v),
          k ∈ U (.inr v) ↔ ∀ j, G.affinePointEvaluation (placeCompletion F (.inr v)) k (a j) ∈
            v.adicCompletionIntegers F := by
        by_contra h
        exact hv.2 h
      have := ((hgood _).mp (hx (.inr v) hv.1)) j
      rwa [atPlace_evaluation, adeleProjection_inr] at this
    · rintro ⟨hbad, hgood⟩ i hiT
      by_cases hi : i ∈ Bad
      · exact hbad i hi
      · rcases i with w | v
        · exact absurd ⟨Or.inl ⟨w, rfl⟩, hiT⟩ hi
        · have hvS : v ∉ S := fun hvS => hi ⟨Or.inr ⟨v, hvS, rfl⟩, hiT⟩
          have hv : ∀ k : PlaceGroupPoints F G (.inr v),
              k ∈ U (.inr v) ↔ ∀ j, G.affinePointEvaluation (placeCompletion F (.inr v)) k
                (a j) ∈ v.adicCompletionIntegers F := by
            by_contra h
            exact hvS h
          refine (hv _).mpr fun j => ?_
          rw [atPlace_evaluation, adeleProjection_inr]
          exact hgood j v ⟨hiT, hvS⟩
  rw [heq]
  refine IsOpen.inter (hBadfin.isOpen_biInter fun i _ => (hU i).preimage
    (atPlace F G i).continuous) (isOpen_iInter_of_finite fun j => hBopen.preimage ?_)
  exact continuous_snd.comp
    (G.continuous_affinePointEvaluation (CommAlgCat.of F (AdeleRing (𝓞 F) F)) (a j))

end Langlands.Global.AdelicGroupPoints
