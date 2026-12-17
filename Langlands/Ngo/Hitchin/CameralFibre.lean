import Langlands.Ngo.Hitchin.Delta
import Langlands.Ngo.Hitchin.SplitCameralPairProof
import Langlands.AlgebraicGeometry.StratifiedMonodromyGeometry

/-! # Geometric fibres of the split cameral family and their defects -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.StratifiedMonodromy

universe u v w

namespace Langlands.Ngo.Hitchin

variable {B : Scheme.{u}} (X : Over B) [Smooth X.hom] [QuasiCompact X.hom]
  {A : Over B} {T C : Over X.left} (rs : C.left.Opens) (a : Parameter X C A)
  (π : T ⟶ C) [IsFinite π.left] (P : Over X.left) [IsFinite P.hom]
  (Ω : Type u) [Field Ω] (b : Spec (.of Ω) ⟶ (regularBase X rs a).left)

private lemma splitCameralFamily_finiteType :
    let f := (splitCameralFamily X rs a π P).hom
    LocallyOfFiniteType f ∧ QuasiCompact f := by
  let c := regularParameter X rs a
  let p := (splitCameralCover X P π c).hom ≫ projection X (regularBase X rs a)
  exact ⟨inferInstanceAs (LocallyOfFiniteType p), inferInstanceAs (QuasiCompact p)⟩

/-- A field-valued parameter in the regular base has a reduced one-dimensional
split cameral fibre, even when the parameter scheme is not quasi-compact. -/
theorem splitCameralFibre_geometry [SmoothOfRelativeDimension 1 X.hom]
    [GeometricallyConnected X.hom] [Flat π.left] [Surjective π.left] [Etale (π.left ∣_ rs)]
    [Etale P.hom] [Surjective P.hom] :
    let f := (splitCameralFamily X rs a π P).hom
    IsNoetherian (pullback f b) ∧ IsReduced (pullback f b) ∧
      topologicalKrullDim (pullback f b : Scheme.{u}) = 1 := by
  let U := regularBase X rs a
  let c := regularParameter X rs a
  let S := Over.mk (b ≫ U.hom)
  let z : S ⟶ U := Over.homMk b rfl
  let d := (Over.pullback X.hom).map z ≫ c
  have hd : genericallyRegular X rs d = ⊤ := by
    rw [genericallyRegular_pullback, genericallyRegular_regularParameter]
    rfl
  have hU : (regularOpen X rs d : Set (family X S).left).Nonempty := by
    obtain ⟨y, hy, -⟩ := (mem_genericallyRegular X rs d (IsLocalRing.closedPoint Ω)).mp
      (by rw [hd]; trivial)
    exact ⟨y, hy⟩
  have : Surjective (cameralCover X π d).hom :=
    inferInstanceAs (Surjective (pullback.snd π.left d.left))
  have : Etale ((cameralCover X π d).hom ∣_ regularOpen X rs d) :=
    CameralReducedProof.etale_restrict_pullbackSnd π.left d.left rs
  obtain ⟨hred, hdim⟩ := reduced_dim (projection X S) (cameralCover X π d).hom
    (regularOpen X rs d) hU
  have : IsFinite (splitCameralFst X P π d) :=
    MorphismProperty.of_isPullback (SplitCameralPairProof.frame_square X P π d) inferInstance
  have : Surjective (splitCameralFst X P π d) :=
    MorphismProperty.of_isPullback (SplitCameralPairProof.frame_square X P π d) inferInstance
  obtain ⟨j, -, -, hj⟩ := SplitCameralPairProof.change_parameter X P π c z
  let f := (splitCameralFamily X rs a π P).hom
  let e : (splitCameralCover X P π d).left ≅ pullback f b := hj.isoPullback
  obtain ⟨hl, hq⟩ := splitCameralFamily_finiteType X rs a π P
  exact ⟨stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f b),
    isReduced_of_isOpenImmersion e.inv,
    (finite_dim e.inv).trans ((finite_dim (splitCameralFst X P π d)).trans hdim)⟩

/-- The infimum defining the fibrewise defect is attained by a normalization
and a lift of the given action on the fibre. -/
theorem splitCameralFibre_realized {G : Type v} [Group G] {L : Type w} [AddCommGroup L]
    (ρ : G →* Aut (splitCameralFamily X rs a π P)) (κ : G →* (L ≃ₗ[ℤ] L))
    [IsReduced (pullback (splitCameralFamily X rs a π P).hom b)] :
    let f := (splitCameralFamily X rs a π P).hom
    fibrewiseNormalizationDefect f ρ κ Ω b ∈ fibreNormalizationDefects f ρ κ Ω b := by
  let f := (splitCameralFamily X rs a π P).hom
  obtain ⟨hl, hq⟩ := splitCameralFamily_finiteType X rs a π P
  have : IsNoetherian (pullback f b) :=
    stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f b)
  obtain ⟨N, hN⟩ := normalization (pullback.snd f b)
  obtain ⟨σ, hσ, -⟩ := (normalizationAction G _ _ N.hom hN).1 (fibreAction f ρ Ω b)
  exact Nat.sInf_mem (s := fibreNormalizationDefects f ρ κ Ω b) ⟨_, N.left, N.hom, hN, σ, hσ, rfl⟩

end Langlands.Ngo.Hitchin
