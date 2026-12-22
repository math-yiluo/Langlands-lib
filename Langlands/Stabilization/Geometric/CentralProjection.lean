import Langlands.Stabilization.Geometric.HeightComparison
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.Rational.SplitTorusFactorization
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.CharacterRestrictionProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Quotient by the height space of a central torus -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

section Restriction

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {e : T.toGrp ⟶ G}

/-- Restriction to a central subtorus contains a positive multiple of every
rational character, even if the subtorus does not split over the ground field. -/
theorem multiple_on_central_torus (hG : IsConnectedReductive G) (hT : IsTorus T.toGrp)
    (he : IsClosedSubgroup e) (hc : IsCentral e) (χ : rationalCharacters T.toGrp) :
    ∃ n : ℕ, 0 < n ∧ ∃ ψ : rationalCharacters G, characterRestrict e ψ = n • χ := by
  have := hG.isAffineHom
  have ht := hT.isConnectedReductive_of_fieldSplitting
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F G hG).1
  obtain ⟨B, b, hb⟩ := (splitComponentStatement F T.toGrp ht).1
  obtain ⟨f, hf⟩ := ha.exists_factor hb.1.1.1 (hc.comp b)
  have hclosed : IsClosedSubgroup f := IsClosedSubgroup.of_comp ha.1.1.2
    (by rw [hf]; exact hb.1.1.2.comp he)
  have : IsClosedImmersion f.hom.hom.left := hclosed
  obtain ⟨ξ, hξ⟩ := hb.1.1.1.characterRestrict_surjective_of_mono ha.1.1.1 f
    (characterRestrict b χ)
  let D := (characterRestrict a).range
  have hD : D.FiniteIndex := (characterRestriction F G hG A a ha).2
  obtain ⟨ψ, hψ⟩ := D.nsmul_index_mem ξ
  refine ⟨D.index, Nat.pos_of_ne_zero hD.index_ne_zero, ψ, ?_⟩
  apply (characterRestriction F T.toGrp ht B b hb).1
  rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, ← hf,
    characterRestrict_comp, AddMonoidHom.comp_apply, hψ, map_nsmul, hξ, map_nsmul]

theorem ambientHeight_injective_of_central (hG : IsConnectedReductive G) (hT : IsTorus T.toGrp)
    (he : IsClosedSubgroup e) (hc : IsCentral e) : Function.Injective (ambientHeight e) := by
  intro x y hxy
  apply DFunLike.ext
  intro χ
  obtain ⟨n, hn, ψ, hψ⟩ := multiple_on_central_torus hG hT he hc χ
  have h : x (characterRestrict e ψ) = y (characterRestrict e ψ) := DFunLike.congr_fun hxy ψ
  rw [hψ, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity) h

end Restriction

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
  (W : GlobalCentralTorus M) (i : M.Index)

namespace GlobalCentralTorus

/-- The central subspace in additive notation. -/
def centralDirections : Submodule ℝ (RealCharacterDual F (M.component i).G) :=
  LinearMap.range (realCharacterDualMap F W.Z.toGrp (M.component i).G (W.embed i))

/-- The absolute height modulo the real height space of the common torus. -/
def quotientHeight : RealCharacterDual F (M.component i).G →ₗ[ℝ]
    (RealCharacterDual F (M.component i).G ⧸ W.centralDirections i) :=
  (W.centralDirections i).mkQ

theorem quotientHeight_eq_zero (x : Multiplicative (RealCharacterDual F (M.component i).G)) :
    W.quotientHeight i x.toAdd = 0 ↔ x ∈ W.heightImage i := by
  exact Submodule.Quotient.mk_eq_zero (W.centralDirections i)

theorem mem_componentDomain_iff (V : Finset (Place F)) (x : M.ComponentPoints V (M.indices V i)) :
    x ∈ W.componentDomain V i ↔ W.quotientHeight i (M.height V i x).toAdd = 0 :=
  (W.quotientHeight_eq_zero i (M.height V i x)).symm

end GlobalCentralTorus

variable {W} {Z : GlobalCentralTorus G} {m : GlobalLeviEmbedding M G}

/-- No nonzero relative height is killed upon passage to the quotient by
central directions for the common central data of a Levi and ambient group. -/
theorem GlobalLeviEmbedding.Center.eq_zero_of_quotientHeight (c : m.Center Z W) :
    ∀ x : relativeHeight (m.map i), W.quotientHeight i x.val = 0 → x = 0 := by
  intro x hx
  obtain ⟨t, ht⟩ := (W.quotientHeight_eq_zero i (Multiplicative.ofAdd x.val)).mp hx
  change ambientHeight (W.embed i) t = x.val at ht
  have h : ambientHeight (W.embed i ≫ m.map i) t = 0 := by
    change ambientHeight (m.map i) (ambientHeight (W.embed i) t) = 0
    rw [ht]
    exact LinearMap.mem_ker.mp x.property
  rw [c.respects i] at h
  have hz := ambientHeight_injective_of_central (G.component (m.index i)).reductive
    Z.induced.isTorus (Z.closed (m.index i)) (Z.central (m.index i))
  have he : ambientHeight (Z.embed (m.index i)) (ambientHeight c.iso.hom t) = 0 := h
  have ht' : ambientHeight c.iso.hom t = 0 := hz (he.trans (map_zero _).symm)
  have ht0 : t = 0 := by
    apply DFunLike.ext
    intro χ
    have e : t (characterRestrict c.iso.hom (characterRestrict c.iso.inv χ)) = 0 :=
      DFunLike.congr_fun ht' (characterRestrict c.iso.inv χ)
    rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, Iso.hom_inv_id,
      characterRestrict_id, AddMonoidHom.id_apply] at e
    exact e
  apply Subtype.ext
  exact ht.symm.trans (ht0 ▸ map_zero _)

theorem GlobalLeviEmbedding.Center.quotientHeight_injective (c : m.Center Z W) :
    Function.Injective (fun x : relativeHeight (m.map i) => W.quotientHeight i x.val) := by
  intro x y h
  apply sub_eq_zero.mp
  apply c.eq_zero_of_quotientHeight i
  change W.quotientHeight i (x.val - y.val) = 0
  erw [map_sub, sub_eq_zero]
  exact h

end Langlands.Stabilization.Geometric
