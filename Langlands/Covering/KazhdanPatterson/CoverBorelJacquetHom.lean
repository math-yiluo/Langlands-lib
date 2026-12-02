import Langlands.Covering.KazhdanPatterson.CoverBorelOrbit
import Langlands.Representation.Aubert.General.NormalizedFrobenius
import Langlands.Representation.CuspidalSupport.JacquetVanishingHelpers
import Langlands.Representation.Filtration.CentralCharacterHom

/-!
# Intertwiners out of the Jacquet module of a principal series of a covering Borel subgroup

Let `X` be a `BorelCoverDatum`: a covering group `E` of `GL_r(F)` with a covering Borel subgroup
`P = M ⋉ U`. Order the double cosets `P \ E / P` with representatives `x_i` lying over the
permutation matrices of `w_i`. For smooth representations `τ₁`, `τ₂` of `M`, suppose that the
centre of `M` acts on `τ₁ ∘ Ad(x_i⁻¹)` through characters `χ i` that are pairwise distinct, and on
`τ₂` through a character `ω`. The Jacquet module `r_P(i_P(τ₁))` carries the filtration of the
geometric lemma, whose `i`-th successive quotient is `τ₁ ∘ Ad(x_i⁻¹)` (`jacquetGradedIso`), so
by the splitting along central characters:

* if `ω` is none of the `χ i`, there is no nonzero morphism `r_P(i_P(τ₁)) → τ₂`
  (`rank_jacquet_hom_eq_zero`);
* if `ω = χ i`, the morphisms `r_P(i_P(τ₁)) → τ₂` have the rank of the intertwiners
  `τ₁ ∘ Ad(x_i⁻¹) → τ₂` (`rank_jacquet_hom_eq_graded`).

The module also records that conjugation by `x_i` maps `M` onto itself (`leviConj_surjective`).
-/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)

universe u

/-- A representation equivalent to one on which `g` acts by the scalar `c` is acted on by `g`
through the same scalar. -/
theorem apply_eq_smul_of_equiv {k G V W : Type*} [CommRing k] [Monoid G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] {ρ : Representation k G V}
    {π : Representation k G W} (e : ρ.Equiv π) {g : G} {c : k} (h : ∀ w, π g w = c • w)
    (v : V) : ρ g v = c • v := by
  apply EquivLike.injective e
  change e.toIntertwiningMap (ρ g v) = e.toIntertwiningMap (c • v)
  rw [Representation.IntertwiningMap.isIntertwining ρ π e.toIntertwiningMap g v, h, map_smul]

namespace BorelCoverDatum

section Algebra

variable {F : Type u} [Field F] [TopologicalSpace F] {r n : ℕ} {E : Type u} [Group E]
  [TopologicalSpace E] (X : BorelCoverDatum F r n E)

/-- Conjugation by an element over a permutation matrix maps `M` onto itself. -/
theorem leviConj_surjective (x : E) (w : Equiv.Perm (Fin r)) (hx : X.q x = permutation r F w) :
    Function.Surjective (X.leviConj x w hx) := by
  intro l
  have hx' : X.q x⁻¹ = permutation r F w⁻¹ := by rw [map_inv, hx, map_inv]
  refine ⟨⟨x * l * x⁻¹, by simpa only [inv_inv] using X.conj_mem_M x⁻¹ w⁻¹ hx' l.property⟩, ?_⟩
  apply Subtype.ext
  change x⁻¹ * (x * (l : E) * x⁻¹) * x = l
  group

end Algebra

section Topology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} {E : Type u} [Group E] [TopologicalSpace E]
  [LocallyCompactSpace E] [T2Space E] [NonarchimedeanGroup E]
  (X : BorelCoverDatum F r n E) [SigmaCompactSpace E]
  [CompactSpace (Induction.LeftQuotient X.P)]
  {m : ℕ} (s : Geometric.OrderedDoubleCosets X.P X.P m) (e : Fin m → Equiv.Perm (Fin r))
  (hs : ∀ i, X.q (s.representative i) = permutation r F (e i))
  (τ₁ τ₂ : SmoothRep.{0, u, u} ℂ X.M) (χ : Fin m → Subgroup.center X.M →* ℂˣ)
  (hχ : Function.Injective χ)
  (hgr : ∀ (i : Fin m) (z : Subgroup.center X.M) (v : τ₁),
    τ₁.representation (X.leviConj (s.representative i) (e i) (hs i) z) v = (χ i z : ℂ) • v)
  (ω : Subgroup.center X.M →* ℂˣ)
  (hπ : ∀ (z : Subgroup.center X.M) (v : τ₂), τ₂.representation z v = (ω z : ℂ) • v)

/-- The filtration of the geometric lemma on the Jacquet module of `i_P(τ₁)`. -/
abbrev jacquetObjectFiltration :
    ObjectRepFiltration
      ((Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U ⋙
        Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U ⋙
          SmoothRep.toRep).obj τ₁) m :=
  CuspidalSupport.objectFiltrationAt
    (Aubert.General.jacquetSupportFiltration.{u, u} X.decomposition X.isClosed_U
      X.decomposition X.isClosed_U s) τ₁

include hgr in
/-- The centre of `M` acts on the `i`-th successive quotient through `χ i`. -/
theorem jacquetObjectFiltration_graded_apply (i : Fin m) (z : Subgroup.center X.M)
    (v : (X.jacquetObjectFiltration s τ₁).gradedRepresentation i) :
    ((X.jacquetObjectFiltration s τ₁).gradedRepresentation i).ρ (z : X.M) v =
      (χ i z : ℂ) • v :=
  apply_eq_smul_of_equiv
    (Representation.equivOfIso (X.jacquetGradedIso s i (e i) (hs i) τ₁)) (hgr i z) v

include hχ hgr hπ in
/-- If `ω` is none of the `χ i`, there is no nonzero morphism `r_P(i_P(τ₁)) → τ₂`. -/
theorem rank_jacquet_hom_eq_zero (h : ∀ i, χ i ≠ ω) :
    Module.rank ℂ ((Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U).obj
        ((Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U).obj
          τ₁) ⟶ τ₂) = 0 := by
  rw [(Aubert.General.homIntertwiningEquiv _ τ₂).rank_eq]
  exact CentralCharacterSplitting.rank_intertwiningMap_eq_zero (X.jacquetObjectFiltration s τ₁)
    χ hχ (X.jacquetObjectFiltration_graded_apply s e hs τ₁ χ hgr) hπ h

include hχ hgr hπ in
/-- If `ω = χ i`, the morphisms `r_P(i_P(τ₁)) → τ₂` have the rank of the intertwiners
`τ₁ ∘ Ad(x_i⁻¹) → τ₂`. -/
theorem rank_jacquet_hom_eq_graded (i : Fin m) (hi : χ i = ω) :
    Module.rank ℂ ((Aubert.General.jacquetFunctor.{u, u} X.decomposition X.isClosed_U).obj
        ((Aubert.General.normalizedInductionFunctor.{u, u} X.decomposition X.isClosed_U).obj
          τ₁) ⟶ τ₂) =
      Module.rank ℂ (Representation.IntertwiningMap (τ₁.representation.comp
        (X.leviConj (s.representative i) (e i) (hs i))) τ₂.representation) := by
  rw [(Aubert.General.homIntertwiningEquiv _ τ₂).rank_eq]
  refine (CentralCharacterSplitting.rank_intertwiningMap_eq_graded
    (X.jacquetObjectFiltration s τ₁) χ hχ (X.jacquetObjectFiltration_graded_apply s e hs τ₁ χ hgr)
    hπ i hi).trans ?_
  exact (CentralCharacterSplitting.intertwiningMapCongrLeft
    (Representation.equivOfIso (X.jacquetGradedIso s i (e i) (hs i) τ₁))).rank_eq

end Topology

end BorelCoverDatum

end Langlands.KazhdanPatterson
