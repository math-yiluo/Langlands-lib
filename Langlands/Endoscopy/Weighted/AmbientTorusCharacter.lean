import Langlands.Endoscopy.Weighted.AmbientTorusComplex
import Langlands.GroupScheme.SimplyConnected.CommutatorCoverImage

/-! # The character attached to an ambient dual cycle -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusAbelianization
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Principal GeometricLie
open scoped _root_.CategoryTheory.MonObj

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

section
variable {Γ U V G₀ Gsc Gbar : Type*} [Group Γ] [CommGroup U] [CommGroup V]
  [Group G₀] [Group Gsc] [Group Gbar] [MulDistribMulAction Γ Gsc]
  {C : TorusComplex Γ U V} {π : Gsc →* Gbar} (L : TorusAbelianization C G₀ π)
  {W B N : Type*} [Group W] [CommGroup B] [CommGroup N]
  {D : TorusComplex W B N} (P : TorusComplex.Pairing C D) {y : (W → B) × N}

/-- A central first representative can be multiplied into any second one. -/
theorem rep_mul {a b : G₀} {g h : Gsc} {x z : (Γ → U) × V}
    (hx : L.Rep a g x) (hz : L.Rep b h z)
    (hc : L.torus x.2 ∈ Subgroup.center Gbar)
    (hs : ∀ σ, L.sc (x.1 σ) ∈ Subgroup.center Gsc)
    (hr : C.regular (x.1 * z.1)) : L.Rep (a * b) (g * h) (x * z) := by
  refine ⟨⟨hr, ?_, ?_⟩, ?_, ?_⟩
  · intro σ τ
    simp only [Prod.fst_mul, Pi.mul_apply, hx.1.2.1, hz.1.2.1, map_mul]
    ac_rfl
  · intro σ
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, map_mul, hx.1.2.2, hz.1.2.2, mul_inv_rev]
    ac_rfl
  · rw [map_mul, hx.2.1, hz.2.1, Prod.snd_mul, map_mul, map_mul, mul_assoc, ← mul_assoc (L.torus x.2),
      ← Subgroup.mem_center_iff.mp hc (π h), mul_assoc, mul_assoc]
  · intro σ
    rw [Prod.fst_mul, Pi.mul_apply, map_mul, hz.2.2, ← mul_assoc,
      ← Subgroup.mem_center_iff.mp (hs σ), hx.2.2, smul_mul', mul_inv_rev]
    simp only [mul_assoc]

/-- The pairing is independent of both choices in a representative. -/
theorem pair_eq (hy : D.IsCycle y) {a : G₀} {g h : Gsc} {x z : (Γ → U) × V}
    (hx : L.Rep a g x) (hz : L.Rep a h z) : P.pair x y = P.pair z y := by
  obtain ⟨u, rfl⟩ := L.change hx hz
  exact (P.change_left _ _ _ hx.1 hy hz.1).symm

end

variable {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} (a : AlgebraicFundamentalGroup.Choice F G)

/-- A geometric point projecting to the scheme centre is central upstairs. -/
theorem central_of_projection (g : Points K a.cover)
    (hg : projection K a g ∈ (center G).carrier _) : g ∈ Subgroup.center (Points K a.cover) := by
  have h : g ∈ (center a.cover).carrier _ := by
    apply SecondCenter.secondCenterTrivial_of_centralDerivedProduct reductiveCentralDerivedProduct F
      a.cover a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
    intro T b s
    apply a.isCover.isSimplyConnectedCover.isCentralIsogeny.mem_center_of_comp_eq_one
    rw [← a.isCover.comp_eq_one_iff]
    change (g ≫ (a.covering ≫ a.derivedInclusion).hom.hom) ∈ (center G).carrier _ at hg
    have hc := hg T b (s ≫ (a.covering ≫ a.derivedInclusion).hom.hom)
    rw [← Category.assoc] at hc
    simp only [MonObj.mul_comp, GrpObj.inv_comp]
    rw [hc.eq, mul_inv_cancel_right, mul_inv_cancel]
  exact Subgroup.mem_center_iff.mpr fun s => (commute_of_mem_center h s).symm.eq

theorem ambient_rep_mul {r s : rationalPoints G} {g h : Points K a.cover}
    {x z : ((K ≃ₐ[F] K) → Points K a.scTorus.toGrp) × Points K a.torus.toGrp}
    (hx : (ambient K a).Rep r g x) (hz : (ambient K a).Rep s h z)
    (hc : (ambient K a).torus x.2 ∈ (center G).carrier _) :
    (ambient K a).Rep (r * s) (g * h) (x * z) := by
  refine (ambient K a).rep_mul hx hz
    (Subgroup.mem_center_iff.mpr fun t => (commute_of_mem_center hc t).symm.eq) ?_ ?_
  · intro σ
    apply central_of_projection K a
    rw [← (ambient K a).cover, hx.1.2.2, map_mul, map_inv]
    refine ((center G).carrier _).mul_mem (((center G).carrier _).inv_mem hc) ?_
    rw [show (ambient K a).torus ((ambientComplex K a).act₁ σ x.2) =
        GaloisPoint.conjugate F K G σ ((ambient K a).torus x.2) from
      (LeviCoverIndexProof.conjugate_comp a.inclusion σ x.2).symm]
    exact (center G).comp_mem _ hc
  · exact IsLocallyConstant.mul hx.1.1 hz.1.1

variable [IsGalois F K] [IsAlgClosed K]
  {W B N : Type*} [Group W] [CommGroup B] [CommGroup N] {D : TorusComplex W B N}
  (P : TorusComplex.Pairing (ambientComplex K a) D) {y : (W → B) × N}

/-- The ambient character exists for every dual cycle. -/
theorem exists_character (hy : D.IsCycle y) :
    ∃ ω, (ambient K a).HasParameter ω P y := by
  choose g x hx hc using fun r => exists_rep K a r
  have hm (r s : rationalPoints G) : P.pair (x (r * s)) y = P.pair (x r) y * P.pair (x s) y := by
    have h := ambient_rep_mul K a (hx r) (hx s) (hc r)
    exact ((ambient K a).pair_eq P hy (hx _) h).trans (P.mul_left _ _ _ (hx r).1 (hx s).1 h.1 hy)
  exact ⟨MonoidHom.mk' (fun r => P.pair (x r) y) hm, hy, fun r => ⟨g r, x r, hx r, rfl⟩⟩

/-- Pair a dual cycle with the abelianization of each ambient rational point. -/
def character (hy : D.IsCycle y) : rationalPoints G →* ℂˣ :=
  Classical.choose (exists_character K a P hy)

theorem hasParameter_iff (hy : D.IsCycle y) (ω : rationalPoints G →* ℂˣ) :
    (ambient K a).HasParameter ω P y ↔ ω = character K a P hy := by
  have h : (ambient K a).HasParameter (character K a P hy) P y :=
    Classical.choose_spec (exists_character K a P hy)
  refine ⟨fun hω => ?_, fun e => e.symm ▸ h⟩
  apply MonoidHom.ext
  intro r
  obtain ⟨g, x, hx, he⟩ := hω.2 r
  exact he.trans ((ambient K a).eval h hx).symm

end Langlands.Endoscopy.Weighted.TorusAbelianization
