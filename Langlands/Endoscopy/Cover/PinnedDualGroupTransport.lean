import Langlands.Endoscopy.Cover.PinnedDualGroupSchemeIso
import Langlands.Endoscopy.Cover.PinnedDualGroupChange
import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.GroupScheme.Reductive.AdjointOuterFiniteOrder
import Langlands.GroupScheme.Reductive.PinnedIsoAlignment
import Langlands.GroupScheme.Reductive.PinnedIsomorphismFunctoriality
import Langlands.GroupScheme.Reductive.PinnedWeylInner
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.HomConjugacy
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.Endoscopy.TransferFactor.DualTitsCocycle

/-! # Transport between two pinned dual groups in one matrix L-group

For two pinned dual groups `D` and `D'` in the same matrix L-group, the pinning of `D'` is
carried to that of `D` by a pinned isomorphism which, on complex points, is conjugation by a
matrix of `L.dual`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b b' : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

/-- Let `e` identify a root pairing `Q` with the flip of `R`. Conjugating an element `w` of the
Weyl group of `Q` by `e` gives, on the coweight space `Y` of `R`, the coweight action of an
element of the Weyl group of `R`. -/
theorem exists_mem_weylGroup_coweightEquiv {J J' M N X Y : Type*} [AddCommGroup M]
    [AddCommGroup N] [AddCommGroup X] [AddCommGroup Y] {Q : RootPairing J ℤ M N}
    {R : RootPairing J' ℤ X Y} (e : RootPairing.Equiv Q R.flip) {w : Q.Aut}
    (hw : w ∈ Q.weylGroup) :
    ∃ ω ∈ R.weylGroup, ∀ y : Y,
      ω.coweightEquiv y = e.weightEquiv (w.weightEquiv (e.weightEquiv.symm y)) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem a =>
    refine ⟨RootPairing.Equiv.reflection R (e.indexEquiv a),
      R.reflection_mem_weylGroup _, fun y => ?_⟩
    rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.Equiv.reflection_weightEquiv,
      RootPairing.Equiv.weightEquiv_reflection, LinearEquiv.apply_symm_apply]
    rfl
  | one => exact ⟨1, one_mem _, fun y => (LinearEquiv.apply_symm_apply e.weightEquiv y).symm⟩
  | mul x z _ _ ihx ihz =>
    obtain ⟨ωx, hωx, hx⟩ := ihx
    obtain ⟨ωz, hωz, hz⟩ := ihz
    refine ⟨ωz * ωx, mul_mem hωz hωx, fun y => ?_⟩
    have h1 : (ωz * ωx).coweightEquiv y = ωx.coweightEquiv (ωz.coweightEquiv y) := rfl
    rw [h1, hz, hx, LinearEquiv.symm_apply_apply]
    rfl

namespace PinnedDualGroup

/-- On complex points, the inner automorphism of `x` is conjugation by `x`. -/
theorem map_innerIso (D : PinnedDualGroup P b L) (x h : rationalPoints D.group) :
    rationalPoints.map (D.group.innerIso x).hom h = x * h * x⁻¹ :=
  rationalPoints_map_innerIso_hom D.group x h

/-- The matrix of an inner conjugate is the conjugate matrix. -/
theorem matrix_innerIso (D : PinnedDualGroup P b L) (x h : rationalPoints D.group) :
    D.matrix (rationalPoints.map (D.group.innerIso x).hom h) =
      D.matrix x * D.matrix h * (D.matrix x)⁻¹ := by
  rw [map_innerIso, map_mul, map_mul, map_inv]

/-- The pinning of `D'` is carried to the pinning of `D` by a pinned isomorphism that is the
isomorphism `groupIso D D'` of the underlying group schemes followed by an inner automorphism. -/
theorem exists_pinnedIso_inner (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) :
    ∃ (x : rationalPoints D.group) (f : D'.pinning.Iso D.pinning),
      f.groupIso = groupIso D D' ≪≫ D.group.innerIso x := by
  obtain ⟨g₁, φT, e, hsq, he, hb⟩ :=
    D'.pinning.exists_inner_comp_based D.pinning (groupIso D D')
  obtain ⟨f, ⟨hfχ, -, -⟩, -⟩ :=
    pinnedIsomorphism ℂ D'.group D.group D'.pinning D.pinning e hb
  have hφ : f.torusIso = φT := by
    apply D'.pinning.isSplitTorus.iso_ext_of_character_congr
    ext χ
    have h1 := LinearEquiv.congr_fun hfχ χ
    rw [characterLattice.congr_apply, characterLattice.congr_apply]
    change characterLattice.congr f.torusIso χ = e.weightEquiv χ at h1
    rw [characterLattice.congr_apply] at h1
    rw [h1, RootPairing.Equiv.weightEquiv_apply, he]
  set E := groupIso D D' ≪≫ D.group.innerIso g₁ with hE
  have h1 : D.pinning.inclusion ≫ E.inv =
      CommGroupScheme.groupHom φT.inv ≫ D'.pinning.inclusion := by
    rw [Iso.comp_inv_eq, Category.assoc, hsq, ← Category.assoc]
    change _ = CommGroupScheme.groupHom (φT.inv ≫ φT.hom) ≫ _
    rw [Iso.inv_hom_id]
    exact (Category.id_comp _).symm
  have ha : D.pinning.inclusion ≫ (E.symm ≪≫ f.groupIso).hom = D.pinning.inclusion := by
    change D.pinning.inclusion ≫ E.inv ≫ f.groupIso.hom = _
    rw [← Category.assoc, h1, Category.assoc, f.square, hφ, ← Category.assoc]
    change CommGroupScheme.groupHom (φT.inv ≫ φT.hom) ≫ _ = _
    rw [Iso.inv_hom_id]
    exact Category.id_comp _
  obtain ⟨c, hc⟩ := D.pinning.exists_eq_rootScalingIso _ ha
  obtain ⟨A, q, hq⟩ := adjointQuotientExistence ℂ D.group D.pinning.isConnectedReductive
  have : LocallyOfFinitePresentation q.hom.hom.left := hq.locallyOfFinitePresentation
  have : Surjective q.hom.hom.left := hq.surjective
  obtain ⟨x₂, hx₂⟩ := exists_rationalPointLift q
    (D.pinning.rootScalingPoint c ≫ (D.pinning.rootScalingAdjointHom hq).hom.hom)
  have hinner : D.pinning.rootScalingIso c = D.group.innerIso x₂ := by
    rw [← D.pinning.innerAction_basePointIso_rootScaling hq c, ← hx₂,
      SplitPinning.innerAction_basePointIso_lift hq x₂]
  refine ⟨x₂ * g₁, f, ?_⟩
  have hf : f.groupIso = E ≪≫ (E.symm ≪≫ f.groupIso) := by
    ext
    simp
  rw [hf, hc, hinner]
  ext
  simp only [hE, Iso.trans_hom, innerIso_mul_hom, Category.assoc]

/-- On matrices, `D'` is the conjugate of `D` along a pinned isomorphism by a matrix of
`L.dual`. -/
theorem exists_matrix_eq_conj (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L) :
    ∃ (g : L.dual) (f : D'.pinning.Iso D.pinning), ∀ h,
      D'.matrix h = g.val * D.matrix (rationalPoints.map f.groupIso.hom h) * g.val⁻¹ := by
  obtain ⟨x, f, hf⟩ := exists_pinnedIso_inner D D'
  have hmem : (D.matrix x)⁻¹ ∈ L.dual := by
    rw [D.dual_eq]
    exact ⟨x⁻¹, map_inv _ _⟩
  refine ⟨⟨_, hmem⟩, f, fun h => ?_⟩
  have h2 : rationalPoints.map f.groupIso.hom h =
      rationalPoints.map (D.group.innerIso x).hom
        (rationalPoints.map (groupIso D D').hom h) := by
    rw [hf]
    simp only [rationalPoints.map_apply, Iso.trans_hom]
    rfl
  rw [h2, matrix_innerIso, matrix_groupIso_hom]
  simp only [inv_inv]
  group

/-- If the torus embeddings of `D` and `D'` are conjugate up to the Weyl group, then `D'` is a
transport of `D`: the pinned isomorphism of `exists_matrix_eq_conj` identifies the two dual
tori with `Hom(Y, ℂ^×)` up to an element of the Weyl group. -/
theorem exists_isTransport (D : PinnedDualGroup P b L) (D' : PinnedDualGroup P b' L)
    (hg₀ : ∃ (g₀ : L.dual) (ω₀ : P.weylGroup), ∀ t,
      D'.torusEmbedding t = g₀.val * D.torusEmbedding (weylOnDual P ω₀ t) * g₀.val⁻¹) :
    ∃ (g : L.dual) (ω : P.weylGroup) (φ : D'.pinning.Iso D.pinning), IsTransport D D' g ω φ := by
  obtain ⟨g₀, ω₀, h₀⟩ := hg₀
  obtain ⟨g, f, hf⟩ := exists_matrix_eq_conj D D'
  obtain ⟨x, hx⟩ : g.val⁻¹ * g₀.val ∈
      (D.rep.rationalMatrix : rationalPoints D.group →* ComplexGL L.n).range := by
    rw [← D.dual_eq]
    exact L.dual.mul_mem (L.dual.inv_mem g.property) g₀.property
  change D.matrix x = g.val⁻¹ * g₀.val at hx
  -- Conjugation by `x` carries the `D`-torus point of `ω₀ t` to the image of the `D'`-torus
  -- point of `t` under the pinned isomorphism.
  have hconj : ∀ t, x * rationalPoints.map D.pinning.inclusion
      (D.torusPoint (weylOnDual P ω₀ t)) * x⁻¹ = rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom f.torusIso.hom) (D'.torusPoint t)) := by
    intro t
    apply D.matrix_injective
    have h1 : D'.torusEmbedding t = g.val * D.matrix (rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom f.torusIso.hom) (D'.torusPoint t))) *
          g.val⁻¹ := by
      change D'.matrix (rationalPoints.map D'.pinning.inclusion (D'.torusPoint t)) = _
      rw [hf, f.map_inclusion]
    have h2 : D.matrix (rationalPoints.map D.pinning.inclusion
        (rationalPoints.map (CommGroupScheme.groupHom f.torusIso.hom) (D'.torusPoint t))) =
        g.val⁻¹ * (g₀.val * D.torusEmbedding (weylOnDual P ω₀ t) * g₀.val⁻¹) * g.val := by
      rw [← h₀ t, h1]
      group
    rw [h2, map_mul, map_mul, map_inv, hx]
    change _ * D.torusEmbedding (weylOnDual P ω₀ t) * _ = _
    group
  have hsurj : ∀ u, ∃ t, D.torusPoint (weylOnDual P ω₀ t) = u := by
    intro u
    obtain ⟨s, rfl⟩ := torusPoint_surjective D u
    refine ⟨weylOnDual P ω₀⁻¹ s, ?_⟩
    congr 1
    change weylOnDual P (ω₀ * ω₀⁻¹) s = s
    rw [mul_inv_cancel]
    rfl
  have hsurj' : ∀ u, ∃ t,
      rationalPoints.map (CommGroupScheme.groupHom f.torusIso.hom) (D'.torusPoint t) = u := by
    intro u
    obtain ⟨t, ht⟩ := torusPoint_surjective D'
      (rationalPoints.map (CommGroupScheme.groupHom f.torusIso.inv) u)
    refine ⟨t, ?_⟩
    rw [ht]
    simp only [rationalPoints.map_apply]
    rw [Category.assoc, ← Grp.comp_hom_hom]
    change u ≫ (CommGroupScheme.groupHom (f.torusIso.inv ≫ f.torusIso.hom)).hom.hom = u
    rw [Iso.inv_hom_id]
    exact Category.comp_id u
  -- Hence `x` normalizes the torus of the pinning of `D`.
  have hxN : x ∈ normalizerPoints D.pinning.inclusion := by
    rw [(normalizerPointsInfiniteField ℂ D.group D.pinning.isConnectedReductive D.pinning.torus
      D.pinning.inclusion ⟨D.pinning.isSplitTorus, D.pinning.isMaximalTorus.2.1⟩).1,
      Subgroup.mem_set_normalizer_iff]
    intro y
    simp only [SetLike.mem_coe, SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨u, rfl⟩
      obtain ⟨t, rfl⟩ := hsurj u
      exact ⟨_, (hconj t).symm⟩
    · rintro ⟨u, hu⟩
      obtain ⟨t, rfl⟩ := hsurj' u
      refine ⟨D.torusPoint (weylOnDual P ω₀ t), ?_⟩
      have h1 : x * rationalPoints.map D.pinning.inclusion (D.torusPoint (weylOnDual P ω₀ t)) *
          x⁻¹ = x * y * x⁻¹ := (hconj t).trans hu
      exact mul_left_cancel (mul_right_cancel h1)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : D.pinning.torus ≅ D.pinning.torus,
      IsNormalizingPoint D.pinning.inclusion x ρ := hxN
  obtain ⟨w, hw, hwχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint D.pinning hρ
  have hρpt : ∀ u, rationalPoints.map D.pinning.inclusion
      (rationalPoints.map (CommGroupScheme.groupHom ρ.hom) u) =
        x * rationalPoints.map D.pinning.inclusion u * x⁻¹ := by
    intro u
    rw [← map_innerIso D]
    have h := congrArg (fun φ => u ≫ φ.hom.hom) hρ
    simp only [rationalPoints.map_apply]
    simpa only [Grp.comp_hom_hom, Category.assoc] using h.symm
  have hfρ : ∀ t, rationalPoints.map (CommGroupScheme.groupHom f.torusIso.hom) (D'.torusPoint t) =
      rationalPoints.map (CommGroupScheme.groupHom ρ.hom) (D.torusPoint (weylOnDual P ω₀ t)) := by
    intro t
    apply D.inclusion_map_injective
    rw [hρpt, hconj]
  have hρχ : ∀ χ : characterLattice D.pinning.torus, ρ.hom ≫ χ = (w⁻¹).weightMap χ := by
    intro χ
    have h := hwχ ((w⁻¹).weightMap χ)
    have h1 : w.weightMap ((w⁻¹).weightMap χ) = χ := by
      change (w * w⁻¹).weightMap χ = χ
      rw [mul_inv_cancel]
      rfl
    rw [h1] at h
    have h' : ρ.hom ≫ χ = ρ.hom ≫ (ρ.inv ≫ (w⁻¹).weightMap χ) := congrArg (ρ.hom ≫ ·) h
    rw [h', ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  obtain ⟨ω₁, hω₁, hω₁y⟩ := exists_mem_weylGroup_coweightEquiv D.datum (inv_mem hw)
  refine ⟨g, ⟨ω₁, hω₁⟩ * ω₀, f, hf, fun χ => ?_⟩
  have h2 : D.datum.weightMap ((w⁻¹).weightMap χ) =
      ω₁.toHom.coweightMap (D.datum.weightMap χ) := by
    have h := hω₁y (D.datum.weightMap χ)
    rw [RootPairing.Equiv.weightEquiv_symm_weightMap] at h
    exact h.symm
  apply DualTits.eq_of_forall_dual P
  intro t
  apply Units.ext
  rw [← D'.characterValues_torusPoint, characterLattice.congr_symm_apply,
    ← characterValues_map_groupHom, hfρ, characterValues_map_groupHom,
    D.characterValues_torusPoint, hρχ, h2]
  rfl

end PinnedDualGroup

end Langlands.Endoscopy.Cover
