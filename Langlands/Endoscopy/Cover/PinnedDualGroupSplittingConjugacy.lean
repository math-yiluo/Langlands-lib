import Langlands.Endoscopy.Cover.PinnedFixedBruhat
import Langlands.Endoscopy.Cover.PinnedDualGroupTransportCenter
import Langlands.Endoscopy.Cover.PinnedTorusCentralRoots

/-! # Conjugacy of Weil-stable pinnings -/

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

namespace PinnedDualGroup

variable [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)} {s : W → ComplexGL L.n}

/-- A transport between `D` and `D'` can be modified, keeping `ω` and `φ`, so that its matrix
commutes with a common pinned Weil section. -/
theorem IsTransport.exists_commute {D : PinnedDualGroup P b L} {D' : PinnedDualGroup P b' L}
    {g : L.dual} {ω : P.weylGroup} {φ : D'.pinning.Iso D.pinning}
    (hT : IsTransport D D' g ω φ) (hs : IsPinnedWeilSection P b L q D s)
    (hs' : IsPinnedWeilSection P b' L q D' s) :
    ∃ g' : L.dual, (∀ w, s w * g'.val = g'.val * s w) ∧ IsTransport D D' g' ω φ := by
  choose θ hθ using hs.pinned
  have hθm : ∀ w h, D.matrix (rationalPoints.map (θ w).groupIso.hom h) =
      s w * D.matrix h * (s w)⁻¹ := fun w => (hθ w).1
  obtain ⟨y, hy⟩ : g.val ∈
      (D.rep.rationalMatrix : rationalPoints D.group →* ComplexGL L.n).range := by
    rw [← D.dual_eq]
    exact g.property
  change D.matrix y = g.val at hy
  have hcent : ∀ θ' ∈ Set.range θ, ∀ h : rationalPoints D.group,
      Commute (y⁻¹ * rationalPoints.map θ'.groupIso.hom y) h := by
    rintro _ ⟨w, rfl⟩ h
    have hc := hT.commute_commutator hs hs' w ⟨D.matrix h, by rw [D.dual_eq]; exact ⟨h, rfl⟩⟩
    set z := y⁻¹ * rationalPoints.map (θ w).groupIso.hom y with hz
    have e : D.matrix z = g.val⁻¹ * s w * g.val * (s w)⁻¹ := by
      rw [hz, map_mul, map_inv, hθm, hy]
      group
    change z * h = h * z
    apply D.matrix_injective
    rw [map_mul D.matrix z h, map_mul D.matrix h z, e]
    exact hc.eq
  obtain ⟨x, t, u, hyx, hfix⟩ :=
    SplitPinning.exists_fixed_mul_torusPoint_mul D.pinning (Set.range θ) y hcent
  obtain ⟨t₁, ht₁fix, ht₁val⟩ := SplitPinning.exists_fixed_torusPoint_of_simple D.pinning
    (Set.range θ) t fun θ' hθ' a ha =>
      SplitPinning.characterValues_root_indexEquiv_eq_of_commute D.pinning θ' t (hfix θ' hθ').2.2 a ha
  set c := rationalPoints.map D.pinning.inclusion (t₁⁻¹ * t) with hc
  have hcc : ∀ h, Commute c h := by
    refine SplitPinning.commute_of_simpleRoot_characterValues_eq_one D.pinning (t₁⁻¹ * t) ?_
    intro a ha
    have h := ht₁val a ha
    rw [characterValues_apply, characterValues_apply] at h
    rw [characterValues_apply, map_mul, map_inv, Units.ext h, inv_mul_cancel, Units.val_one]
  have hct : rationalPoints.map D.pinning.inclusion t =
      rationalPoints.map D.pinning.inclusion t₁ * c := by
    rw [hc, ← map_mul, mul_inv_cancel_left]
  set y' := x * rationalPoints.map D.pinning.inclusion t₁ * u with hy'
  have hyy : y = y' * c := by
    rw [hyx, hct, hy']
    calc x * (rationalPoints.map D.pinning.inclusion t₁ * c) * u =
        x * rationalPoints.map D.pinning.inclusion t₁ * (c * u) := by group
      _ = x * rationalPoints.map D.pinning.inclusion t₁ * (u * c) := by rw [(hcc u).eq]
      _ = x * rationalPoints.map D.pinning.inclusion t₁ * u * c := by group
  have hy'fix : ∀ w, rationalPoints.map (θ w).groupIso.hom y' = y' := by
    intro w
    obtain ⟨hx, hu, -⟩ := hfix (θ w) ⟨w, rfl⟩
    rw [hy', map_mul, map_mul, hx, hu, SplitPinning.Iso.map_inclusion, ht₁fix (θ w) ⟨w, rfl⟩]
  refine ⟨⟨D.matrix y', by rw [D.dual_eq]; exact ⟨y', rfl⟩⟩, fun w => ?_, ⟨fun h => ?_, hT.datum_eq⟩⟩
  · have h := hθm w y'
    rw [hy'fix w] at h
    change s w * D.matrix y' = D.matrix y' * s w
    calc s w * D.matrix y' = s w * D.matrix y' * (s w)⁻¹ * s w := by group
      _ = D.matrix y' * s w := by rw [← h]
  · rw [hT.matrix_eq h]
    change g.val * _ * g.val⁻¹ = D.matrix y' * _ * (D.matrix y')⁻¹
    have hcm : D.matrix c * D.matrix (rationalPoints.map φ.groupIso.hom h) =
        D.matrix (rationalPoints.map φ.groupIso.hom h) * D.matrix c := by
      rw [← map_mul, ← map_mul, (hcc _).eq]
    rw [← hy, hyy, map_mul]
    calc D.matrix y' * D.matrix c * D.matrix (rationalPoints.map φ.groupIso.hom h) *
          (D.matrix y' * D.matrix c)⁻¹ =
        D.matrix y' * (D.matrix c * D.matrix (rationalPoints.map φ.groupIso.hom h)) *
          (D.matrix c)⁻¹ * (D.matrix y')⁻¹ := by group
      _ = D.matrix y' * (D.matrix (rationalPoints.map φ.groupIso.hom h) * D.matrix c) *
          (D.matrix c)⁻¹ * (D.matrix y')⁻¹ := by rw [hcm]
      _ = _ := by group

/-- **Conjugacy of Weil-stable pinnings** (Langlands–Shelstad 1987, §2.6.1; Kottwitz 1984,
Lemma 1.6). -/
theorem splittingConjugacy : SplittingConjugacyStatement.{u, v, w} := by
  intro F K _ _ _ T I P b b' W _ _ q L D D' s hs hs' hg₀
  obtain ⟨g, ω, φ, hT⟩ := exists_isTransport D D' hg₀
  obtain ⟨g', hg', hT'⟩ := hT.exists_commute hs hs'
  exact ⟨g', ω, φ, hg', hT'⟩

end PinnedDualGroup

end Langlands.Endoscopy.Cover
