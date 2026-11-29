import Langlands.Geometry.Building.KPLocalCoordinateCharacterCongruence
import Langlands.Representation.Plancherel.TorusNormKernel.NormCharacter
import Langlands.GroupScheme.Rational.RingEquivBaseChange

/-! # Character congruences under isomorphisms of fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.Plancherel.TorusNormKernel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Geometry.Building

private instance baseChangedAffine {k L : Type u} [Field k] [Field L] [Algebra k L]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    IsAffine (baseChanged k L G).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback G.X.hom (GaloisPointComparison.baseMap k L))
  infer_instance

/-- Along an extension of degree one with compatible additive valuations,
character congruence is preserved by extension of rational points. Every
character after the extension has a norm character over the ground field,
and the norm of a degree-one extension is the inverse of the structure map. -/
theorem characterCongruence_le_comap_of_bijective {L M : Type u} [Field L] [Field M]
    [Algebra L M] (h : Function.Bijective (algebraMap L M))
    (ωL : AddValuation L (WithTop ℝ)) (ωM : AddValuation M (WithTop ℝ))
    (hω : ∀ z, ωM (algebraMap L M z) = ωL z)
    (G : GroupScheme (Spec (CommRingCat.of L))) [IsAffine G.X.left] (r : ℝ≥0) :
    characterCongruence ωL G r ≤
      (characterCongruence ωM (baseChanged L M G) r).comap (rationalExtend L M G) := by
  have hrank : Module.finrank L M = 1 := Module.finrank_of_bijective_algebraMap h
  have : FiniteDimensional L M := Module.finite_of_finrank_eq_succ hrank
  intro g hg
  rw [Subgroup.mem_comap, mem_characterCongruence]
  rw [mem_characterCongruence] at hg
  intro χ
  have hn := hg (normCharacter χ)
  have heval := normCharacter_eval χ g
  obtain ⟨a, ha⟩ := h.2 ((rationalCharacterEval χ (rationalExtend L M G g) : Mˣ) : M)
  rw [← ha, Algebra.norm_algebraMap, hrank, pow_one] at heval
  rw [mem_addValuationUnitFiltration] at hn ⊢
  rw [← ha, hω, ← map_one (algebraMap L M), ← map_sub, hω, ← heval]
  exact hn

/-- Pointwise form of the functoriality of character congruence. -/
theorem map_mem_characterCongruence {k : Type u} [Field k] (ω : AddValuation k (WithTop ℝ))
    {G H : GroupScheme (Spec (CommRingCat.of k))} (f : H ⟶ G) {r : ℝ≥0}
    {g : rationalPoints H} (hg : g ∈ characterCongruence ω H r) :
    rationalPoints.map f g ∈ characterCongruence ω G r := by
  rw [mem_characterCongruence] at hg ⊢
  intro χ
  rw [← rationalCharacterEval_characterRestrict]
  exact hg _

section Tower

variable (k L M : Type u)
    [Field k] [Field L] [Field M] [Algebra k L] [Algebra k M] [Algebra L M]
    [IsScalarTower k L M]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] (r : ℝ≥0)

omit [Algebra k M] [IsScalarTower k L M] in
set_option maxHeartbeats 400000 in
/-- In a tower `k → L → M` with `L → M` bijective and compatible valuations, a
point in the extended character congruence over `L` stays in the character
congruence after the further extension to `M`. -/
theorem rationalExtend_rationalExtend_mem_characterCongruence_of_bijective (h : Function.Bijective (algebraMap L M))
    (ωL : AddValuation L (WithTop ℝ)) (ωM : AddValuation M (WithTop ℝ))
    (hω : ∀ z, ωM (algebraMap L M z) = ωL z)
    {x : rationalPoints G} (hx : x ∈ extendedCharacterCongruence k L ωL G r) :
    rationalExtend L M (baseChanged k L G) (rationalExtend k L G x) ∈
      characterCongruence ωM (baseChanged L M (baseChanged k L G)) r :=
  Subgroup.mem_comap.mp (characterCongruence_le_comap_of_bijective h ωL ωM hω
    (baseChanged k L G) r ((mem_extendedCharacterCongruence k L ωL G r x).mp hx))

omit [IsAffine G.X.left] in
set_option maxHeartbeats 400000 in
/-- Character congruence over the top of a tower `k → L → M`, read on the
iterated base change, gives character congruence on the direct base change to
`M`: the two are identified by the tower base-change isomorphism. -/
theorem rationalExtend_mem_characterCongruence_of_tower (ωM : AddValuation M (WithTop ℝ)) {x : rationalPoints G}
    (h1 : rationalExtend L M (baseChanged k L G) (rationalExtend k L G x) ∈
      characterCongruence ωM (baseChanged L M (baseChanged k L G)) r) :
    rationalExtend k M G x ∈ characterCongruence ωM (baseChanged k M G) r := by
  have h2 := map_mem_characterCongruence ωM (towerBaseChangeIso k L M G).hom h1
  rw [towerBaseChangeIso_rationalExtend] at h2
  exact h2

omit [IsAffine G.X.left] in
set_option maxHeartbeats 400000 in
/-- The converse transfer: character congruence on the direct base change to
`M` gives character congruence on the iterated base change through `L`. -/
theorem rationalExtend_rationalExtend_mem_characterCongruence_of_tower (ωM : AddValuation M (WithTop ℝ)) {x : rationalPoints G}
    (h : rationalExtend k M G x ∈ characterCongruence ωM (baseChanged k M G) r) :
    rationalExtend L M (baseChanged k L G) (rationalExtend k L G x) ∈
      characterCongruence ωM (baseChanged L M (baseChanged k L G)) r := by
  have h3 := map_mem_characterCongruence ωM (towerBaseChangeIso k L M G).inv h
  rw [towerBaseChangeIso_inv_rationalExtend] at h3
  exact h3

end Tower

private instance fieldIsoBaseChangeAffine {k K : Type u} [Field k] [Field K] (e : k ≃+* K)
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] :
    IsAffine ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom e.toRingHom))).obj G).X.left := by
  change IsAffine (CategoryTheory.Limits.pullback G.X.hom _)
  infer_instance

/-- Extended character congruence is transported by a compatible square of
field isomorphisms `e : k ≃ K` and `f : L ≃ M` whose valuations correspond.
The points are moved by changing sections along `Spec e`. -/
theorem baseChangeSectionHom_mem_extendedCharacterCongruence_fieldIso_square
    {k K L M : Type u} [Field k] [Field K] [Field L] [Field M] [Algebra k L] [Algebra K M]
    (e : k ≃+* K) (f : L ≃+* M)
    (hcomm : (algebraMap K M).comp e.toRingHom = f.toRingHom.comp (algebraMap k L))
    (ωL : AddValuation L (WithTop ℝ)) (ωM : AddValuation M (WithTop ℝ))
    (hω : ∀ z, ωM (f z) = ωL z)
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] (r : ℝ≥0)
    {x : rationalPoints G} (hx : x ∈ extendedCharacterCongruence k L ωL G r) :
    baseChangeSectionHom (Spec.map (CommRingCat.ofHom e.toRingHom)) G x ∈
      extendedCharacterCongruence K M ωM
        ((GroupScheme.baseChange (Spec.map (CommRingCat.ofHom e.toRingHom))).obj G) r := by
  let : Algebra k K := e.toRingHom.toAlgebra
  let : Algebra L M := f.toRingHom.toAlgebra
  let : Algebra k M := (f.toRingHom.comp (algebraMap k L)).toAlgebra
  let : IsScalarTower k L M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower k K M := IsScalarTower.of_algebraMap_eq' hcomm.symm
  have h1 := rationalExtend_rationalExtend_mem_characterCongruence_of_bijective k L M G r f.bijective ωL ωM hω hx
  have h2 := rationalExtend_mem_characterCongruence_of_tower k L M G r ωM h1
  have h3 := rationalExtend_rationalExtend_mem_characterCongruence_of_tower k K M G r ωM h2
  have h4 : baseChangeSectionHom (Spec.map (CommRingCat.ofHom e.toRingHom)) G x =
      rationalExtend k K G x :=
    (DFunLike.congr_fun (rationalExtend_hom_eq_baseChangeSectionHom k K G) x).symm
  rw [h4]
  exact (mem_extendedCharacterCongruence K M ωM (baseChanged k K G) r _).mpr h3

end Langlands.Geometry.Building
