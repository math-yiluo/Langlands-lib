import Langlands.Endoscopy.Weighted.FacetTameDescentModel
import Langlands.GroupScheme.Rational.SplitTorusMonomorphism
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # The split clause of the geometric model from an invariant torus and a rank bound -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GradedNilpotent
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- The integral directions `ℓ` on the characters with `ℓ ∘ t.weight τ = ℓ` for every tame
operator `τ`: the cocharacters fixed by the whole tame Galois action of the transport. -/
def Transport.invariantDirections {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
    (t : Transport R k) : Submodule ℤ (D.X →ₗ[ℤ] ℤ) where
  carrier := {ℓ | ∀ τ χ, ℓ (t.weight τ χ) = ℓ χ}
  add_mem' := by
    intro a b ha hb τ χ
    simp only [LinearMap.add_apply, ha τ χ, hb τ χ]
  zero_mem' := by
    intro τ χ
    rfl
  smul_mem' := by
    intro c a ha τ χ
    simp only [LinearMap.smul_apply, ha τ χ]

theorem Transport.mem_invariantDirections {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r}
    [Field k] (t : Transport R k) (ℓ : D.X →ₗ[ℤ] ℤ) :
    ℓ ∈ t.invariantDirections ↔ ∀ τ χ, ℓ (t.weight τ χ) = ℓ χ :=
  Iff.rfl

/-- For a grading descending a standard geometric grading, the identity component of the
fixed group contains a split subtorus over the residue field whose rank is the rank of the
invariant directions, and every cocharacter of it has the weight subspaces of an invariant
direction on the graded pieces: the clause of `Grading.Split` without maximality. -/
def GeometricInvariantTorusStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} (Γ : GeometricGrading t v w),
    Γ.Standard → ∀ {M : Residual t v} (L : M.Grading), L.Descends Γ →
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of k))) (s : S.toGrp ⟶ identityComponent L.C),
      IsSplitSubtorus s ∧
      (∃ (I : Type r) (_ : Finite I),
        Nonempty (S.toGrp ≅ splitTorus (Spec (CommRingCat.of k)) I) ∧
          Nat.card I = Module.finrank ℤ t.invariantDirections) ∧
      ∀ ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ S.toGrp,
        ∃ ℓ : D.X →ₗ[ℤ] ℤ, (∀ τ χ, ℓ (t.weight τ χ) = ℓ χ) ∧
          ∀ (d : ℚ) (X : t.grade v d),
            (L.lie d X ∈ weightSpace (ν ≫ s ≫ identityComponentι L.C ≫ L.j)
              (Gm.powerHom (Spec (CommRingCat.of k)) 2) ↔ t.weightTwo v d ℓ X) ∧
            (L.lie d X ∈ weightAtLeast (ν ≫ s ≫ identityComponentι L.C ≫ L.j) 3 ↔
              X ∈ t.higher v d ℓ)

/-- At positions with tame root values, if the torus of a chart normalized by the words and
realizing the transport contains a maximal split torus, then for every grading descending a
standard geometric grading the split rank of the identity component of the fixed group is at
most the rank of the invariant directions. -/
def GeometricSplitRankStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    (∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsAffineHom S.toGrp.X.hom)
      (s : S.toGrp ⟶ C.G), IsMaximalSplitTorus s ∧
      ∀ z : GeometricLie.Points (SeparableClosure F) S.toGrp,
        ∃ a, z ≫ s.hom.hom = C.point a) →
    ∀ Γ : GeometricGrading t v w, Γ.Standard → ∀ {M : Residual t v} (L : M.Grading),
      L.Descends Γ →
      splitRank (identityComponent L.C) ≤ (Module.finrank ℤ t.invariantDirections : ℕ∞)

/-- A closed split torus `S ≅ 𝔾ₘ^I` in `G` with `|I|` at least the split rank of `G` is a
maximal split torus. -/
theorem isMaximalSplitTorus_of_splitRank_le {k : Type r} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} {S : CommGroupScheme (Spec (CommRingCat.of k))}
    {s : S.toGrp ⟶ G} (hs : IsSplitSubtorus s) {I : Type r} [Finite I]
    (e : S.toGrp ≅ splitTorus (Spec (CommRingCat.of k)) I)
    (hrank : splitRank G ≤ (Nat.card I : ℕ∞)) : IsMaximalSplitTorus s := by
  refine ⟨hs, ?_⟩
  intro T' i' hi' f hf
  obtain ⟨J, hJ, ⟨e'⟩⟩ := hi'.1
  have hJle : (Nat.card J : ℕ∞) ≤ splitRank G := hi'.card_le_splitRank J e'
  let g : splitTorus (Spec (CommRingCat.of k)) I ⟶ splitTorus (Spec (CommRingCat.of k)) J :=
    e.inv ≫ f ≫ e'.hom
  have hg : g ≫ (e'.inv ≫ i') = e.inv ≫ s := by
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, hf]
  have : IsClosedImmersion (e.inv ≫ s).hom.hom.left := hs.2.iso_comp e.symm
  have : Mono (e.inv ≫ s).hom.hom := Over.mono_of_mono_left _
  have : Mono g.hom.hom := mono_of_mono_fac (congrArg (fun b => b.hom.hom) hg)
  have hge : Nat.card I ≤ Nat.card J := splitTorus.card_le_card_of_mono I J g
  have hle : Nat.card J ≤ Nat.card I := by exact_mod_cast hJle.trans hrank
  have : IsIso g := splitTorus.isIso_of_mono_of_card_eq I J g (le_antisymm hge hle)
  have hfg : f = e.hom ≫ g ≫ e'.inv := by
    simp only [g, Category.assoc, Iso.hom_inv_id, Category.comp_id, Iso.hom_inv_id_assoc]
  rw [hfg]
  infer_instance

/-- The split clause of the geometric model follows from the invariant split torus and the
split rank bound. -/
theorem geometricSplit_of_pieces (hT : GeometricInvariantTorusStatement.{i,x,y,r})
    (hR : GeometricSplitRankStatement.{i,x,y,r,u}) : GeometricSplitStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hCw htC htv hv hS M L hL
  obtain ⟨Γ, hΓ, hLΓ⟩ := hL
  obtain ⟨S, s, hs, ⟨I, hI, ⟨e⟩, hcard⟩, hν⟩ := hT Γ hΓ L hLΓ
  have hrank := hR hp hr hCw htC htv hv hS Γ hΓ L hLΓ
  refine ⟨S, s, isMaximalSplitTorus_of_splitRank_le hs e ?_, hν⟩
  rw [hcard]
  exact hrank

end Langlands.Endoscopy.Weighted.Facet
