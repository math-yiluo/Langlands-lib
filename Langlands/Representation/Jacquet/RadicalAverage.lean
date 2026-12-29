import Langlands.Representation.Compact.ProPOrder
import Langlands.Representation.Jacquet.DirectedAverage
import Langlands.Representation.Jacquet.RadicalCompactCover

/-! # Averaging over the rational image of a parabolic's unipotent radical -/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Jacquet

open GroupScheme Langlands.Compact

universe u uK uV

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G P U : GroupScheme (Spec (CommRingCat.of F))}

/-- All compact subgroups in the rational image form an averaging cover over `k`. -/
theorem isAveragingCover_radical (k : Type uK) [Field k] (hG : IsConnectedReductive G)
    (p : P ⟶ G) (r : U ⟶ P) (hp : IsParabolicSubgroup p) (hr : IsUnipotentRadical r)
    (hk : IsUnit ((ringChar 𝓀[F] : ℕ) : k)) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map (r ≫ p)).range
    IsAveragingCover k N (fun K : CompactSubgroupIn N => K.val) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have h := compactCover_radical hG p r hp hr
  exact ⟨h.1, fun K => K.property.2, fun K => InvertibleProOrder.of_isProPSubgroup (h.2 K) hk⟩

variable {k : Type uK} [Field k] {V : Type uV} [AddCommGroup V] [Module k V]
  (hG : IsConnectedReductive G) (p : P ⟶ G) (r : U ⟶ P)
  (hp : IsParabolicSubgroup p) (hr : IsUnipotentRadical r)
  (hk : IsUnit ((ringChar 𝓀[F] : ℕ) : k)) (ρ : Representation k (rationalPoints G) V)

/-- The normalized average at a compact subgroup of the rational unipotent radical. -/
noncomputable abbrev radicalAverage :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    IsSmooth ρ → CompactSubgroupIn (rationalPoints.map (r ≫ p)).range → V →ₗ[k] V := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact fun hρ K => normalizedAverage ρ hρ K.val K.property.2
    ((isAveragingCover_radical k hG p r hp hr hk).2.2 K)

/-- Detection of a zero class for coinvariants by the rational radical. -/
theorem mk_radical_eq_zero_iff (v : V) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    ∀ hρ : IsSmooth ρ, mk ρ (rationalPoints.map (r ≫ p)).range v = 0 ↔
      ∃ K, radicalAverage hG p r hp hr hk ρ hρ K v = 0 := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact fun hρ => mk_eq_zero_iff_exists_normalizedAverage ρ hρ _
    (isAveragingCover_radical k hG p r hp hr hk) v

/-- Simultaneous detection for a finite set in rational radical coinvariants. -/
theorem forall_mk_radical_eq_zero_iff {s : Set V} (hs : s.Finite) :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map (r ≫ p)).range
    ∀ hρ : IsSmooth ρ, (∀ v ∈ s, mk ρ N v = 0) ↔
      ∃ K, ∀ v ∈ s, radicalAverage hG p r hp hr hk ρ hρ K v = 0 := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  exact fun hρ => forall_mk_eq_zero_iff_exists_normalizedAverage ρ hρ _
    (isAveragingCover_radical k hG p r hp hr hk) hs

/-- Persistence under inclusion of compact subgroups of the rational radical. -/
theorem radicalAverage_eq_zero_of_le {v : V} :
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let N := (rationalPoints.map (r ≫ p)).range
    ∀ (hρ : IsSmooth ρ) (A B : CompactSubgroupIn N), A.val ≤ B.val →
      radicalAverage hG p r hp hr hk ρ hρ A v = 0 →
      radicalAverage hG p r hp hr hk ρ hρ B v = 0 := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : Smooth G.X.hom := hG.smooth
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have h := isAveragingCover_radical k hG p r hp hr hk
  exact fun hρ A B hle => normalizedAverage_eq_zero_of_le ρ hρ hle (h.2.1 A) (h.2.2 A)
    (h.2.1 B) (h.2.2 B)

end Langlands.Jacquet
