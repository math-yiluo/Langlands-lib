import Langlands.Ngo.Hitchin.DeltaFreeDeck
import Langlands.Ngo.Hitchin.DeltaSplitGeometry
import Langlands.Ngo.Hitchin.DeltaDeckStabilizer
import Langlands.Ngo.DeltaStrataConstancy
import Langlands.AlgebraicGeometry.NormalizationDefect.LocalFree

/-! # Constancy of the cameral defect on the pointed strata for a free outer action -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Defect
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.Ngo

/-- When the outer factor `D` of `W ⋊ D` moves every geometric point of every geometric fibre,
invertibility of the order of `W` on the ground field suffices for all of the local
comparisons, including extensions of geometric points. -/
theorem defect_on_strata_free {A : Scheme.{u}} {k : Type u} [Field k] (a : A ⟶ Spec (.of k))
    {Y : Scheme.{u}} (y : Y ⟶ A) {W : Type v} [Group W] [Finite W] {D : Type w} [Group D]
    [Finite D] {φ : D →* MulAut W} (ρ : W ⋊[φ] D →* Aut (Over.mk y))
    {L : Type z} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (κ : W ⋊[φ] D →* (L ≃ₗ[ℤ] L)) (hu : (Nat.card W : k) ≠ 0)
    (hy : ∀ (S : Scheme.{u}) (b : S ⟶ A), IsReducedCurveFamily (pullback.snd y b))
    (hfree : ∀ (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ A)
      (q : Spec (.of K) ⟶ pullback y b) (g : W ⋊[φ] D),
      q ≫ (fibreAction y ρ K b g).asIso.hom = q → g.right = 1) :
    let Δ : GeometricDeltaFunction A := fun K _ _ b => fibrewiseNormalizationDefect y ρ κ K b
    DeltaExtensionInvariant A Δ ∧ ∀ (N : Scheme.{u}) (p : N ⟶ A),
      (∀ (B : Scheme.{u}) (c : B ⟶ N), Nonempty (EquivariantNormalizationFamily ρ (c ≫ p))) →
      ∀ (P : Scheme.{u}) (r : P ⟶ A) (S : RadicialStratification (pullback.snd p r))
        (i : S.strata.Index), ∃ d : ℕ, ∀ z : P, S.strata.label z = i →
          deltaAtPoint A Δ (r z) = d := by
  let := Fintype.ofFinite D
  have : Finite (W ⋊[φ] D) := Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  let Δ : GeometricDeltaFunction A := fun K _ _ b => fibrewiseNormalizationDefect y ρ κ K b
  have hA (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ A) := hy _ b
  have hunit {R : Type u} [CommRing R] (b : Spec (.of R) ⟶ A) : IsUnit (Nat.card W : R) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hu).map (Spec.preimage (b ≫ a)).hom
  have hΔ : DeltaExtensionInvariant A Δ := by
    intro K K' _ _ _ _ b t
    obtain ⟨M⟩ := ((normalizationGeometricPoints.{u, max v w} Y A y hA).2.2 _ ρ |>.1 K b).1
    have h := local_constancy_free M κ K (hunit b) hA (hy _ b) hfree (𝟙 _)
    rw [Category.id_comp] at h
    exact (local_constancy_free M κ K' (hunit b) hA (hy _ b) hfree t).trans h.symm
  refine ⟨hΔ, fun N p hN P r S i => delta_on_strata Δ hΔ p ?_ r S i⟩
  intro R _ _ c
  obtain ⟨M⟩ := hN _ c
  exact ⟨rankW M κ / Fintype.card D, fun K _ _ t =>
    local_constancy_free M κ K (hunit (c ≫ p)) hA (hy _ (c ≫ p)) hfree t⟩

end Langlands.Ngo

namespace Langlands.Ngo.Hitchin

/-- Ngô, Lemme 5.6.1, when the outer group acts freely on the geometric points of the
splitting cover. A point of a geometric fibre of the split cameral family fixed by `g` gives a
point of the splitting cover fixed by the image of `g` in `D`, so the stabilizers lie in `W`,
and only the order of `W` has to be invertible. -/
theorem deltaConstantOnStrataFreeDeck : DeltaConstantOnStrataFreeDeckStatement.{u,v,w,z} := by
  intro k _ X _ _ hX A _ _ T C π _ _ _ rs _ Wₛ _ _ ρ hπ a x W _ _ D _ _ φ P _ _ F L _ _ _ κ ho
    hfr
  let : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let U := regularBase X rs a
  let y := (splitCameralFamily X rs a π P).hom
  let σ := splitCameralFamilyAction X rs a ρ π hπ P F
  rcases splitCameralFamily_geometry k X hX A T C π rs Wₛ ρ hπ a W D φ P F with hp | ⟨hy, hN⟩
  · have : IsEmpty (splitCameralFamily X rs a π P).left :=
      Function.isEmpty (splitCameralSnd X P π (regularParameter X rs a) ≫
        pullback.fst P.hom (family X U).hom)
    have hd (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ U.left) :
        cameralDelta X rs a ρ π hπ P F κ K b = 0 :=
      fibrewiseNormalizationDefect_of_isEmpty y σ κ K b
    exact ⟨fun _ _ _ _ _ _ _ _ => (hd _ _).trans (hd _ _).symm,
      fun _ _ _ _ _ _ => ⟨0, fun _ _ => hd _ _⟩⟩
  · obtain ⟨he, hs⟩ := defect_on_strata_free U.hom y σ κ ho hy
      (fun K _ _ b q g hg => splitCameralFamilyAction_stabilizer X rs a ρ π hπ P F hfr K b q g hg)
    exact ⟨he, fun N p M hM S i => hs N p (fun B c => hN B (c ≫ p) (hM.1 B c).choose)
      _ (forgetToRegular X rs a π x) S i⟩

end Langlands.Ngo.Hitchin
