import Langlands.Endoscopy.Weighted.LeviPreimageDescent
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent

/-! # Geometric conjugation of the ambient connected centralizers -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GaloisPointComparison FixedLeviCentralizerProof

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Fixed
variable {k : Type u} [Field k] {G D D' : GroupScheme (Spec (CommRingCat.of k))}
  {α α' : Aut G} {j : D ⟶ G} {j' : D' ⟶ G}

theorem IsConnectedFixed.mono_hom (h : IsConnectedFixed α j) : Mono j.hom.hom := by
  obtain ⟨-, _, f, i, hf, hi, rfl⟩ := h
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have := hf.1
  rw [Grp.comp_hom_hom]
  infer_instance

/-- An intertwiner on the ambient group restricts to the neutral fixed groups. -/
theorem IsConnectedFixed.transport (h : IsConnectedFixed α j) (h' : IsConnectedFixed α' j')
    (c : G ≅ G) (hc : α.asIso.hom ≫ c.hom = c.hom ≫ α'.asIso.hom) :
    ∃ e : D ≅ D', e.hom ≫ j' = j ≫ c.hom := by
  have := h.1
  have := h'.1
  have := h.mono_hom
  have := h'.mono_hom
  obtain ⟨f, hf⟩ := exists_lift_of_isConnectedFixed h' (j ≫ c.hom) (by
    rw [Category.assoc, ← hc, ← Category.assoc, comp_hom_eq_of_isConnectedFixed h])
  obtain ⟨g, hg⟩ := exists_lift_of_isConnectedFixed h (j' ≫ c.inv) (by
    apply (cancel_mono c.hom).mp
    simp only [Category.assoc, hc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
      comp_hom_eq_of_isConnectedFixed h'])
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · apply eq_of_comp_eq_of_mono j
    rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc, Iso.hom_inv_id,
      Category.comp_id, Category.id_comp]
  · apply eq_of_comp_eq_of_mono j'
    rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc, Iso.inv_hom_id,
      Category.comp_id, Category.id_comp]
end Fixed

namespace CentralizerPoint
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {X : Type v} {B : TwistedSpace (rationalPoints G) X}
  {U : TwistedUnit B} {m : M ⟶ G} {T : TwistedLeviModel B U m}
  {H : Type w} [Group H] [TopologicalSpace H] {i : rationalPoints G →* H} {j : X → H}
  (P P' : CentralizerPoint T i j) {K : Type u} [Field K] [Algebra F K]

local notation "𝔹" => GroupScheme.baseChange (baseMap F K)

/-- Twisted conjugacy of the two Levi coordinates, in the orientation
sending the first point to the second by left conjugation. -/
def Conjugates (y : rationalPoints ((𝔹).obj M)) : Prop :=
  y * rationalExtend F K M P.x =
    rationalExtend F K M P'.x * rationalPoints.map ((𝔹).map T.δM.hom) y

theorem connectedFixed : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
  ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩

variable {P P'} {y : rationalPoints (baseChanged F K M)}

theorem Conjugates.ambient (h : P.Conjugates P' y) :
    let z := rationalPoints.map ((𝔹).map m) y
    z * rationalExtend F K G (rationalPoints.map m P.x) =
      rationalExtend F K G (rationalPoints.map m P'.x) * rationalPoints.map ((𝔹).map T.δ.hom) z := by
  have hs := congrArg (rationalPoints.map ((𝔹).map m)) h
  rw [map_mul, map_mul] at hs
  dsimp only
  rw [rationalExtend_map, rationalExtend_map, hs]
  congr 1
  simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, ← Functor.map_comp,
    T.preserves]

theorem Conjugates.intertwines (h : P.Conjugates P' y) :
    let z := rationalPoints.map ((𝔹).map m) y
    (𝔹).map P.adjoint.hom ≫ (((𝔹).obj G).innerIso z).hom =
      (((𝔹).obj G).innerIso z).hom ≫ (𝔹).map P'.adjoint.hom := by
  dsimp only [adjoint, Iso.trans_hom]
  rw [Functor.map_comp, Functor.map_comp, baseChange_innerIso_hom, baseChange_innerIso_hom,
    ← rationalExtend_eq_baseChangeBasePoint, ← rationalExtend_eq_baseChangeBasePoint,
    Category.assoc, ← innerIso_mul_hom, ← Category.assoc _ ((𝔹).map T.δ.hom),
    innerIso_hom_comp, Category.assoc, ← innerIso_mul_hom, h.ambient]
  rfl

/-- Geometric alignment of two embeddings in the corresponding ambient
centralizers follows from the square in the original group. -/
theorem Conjugates.aligned (h : P.Conjugates P' y)
    {N : GroupScheme (Spec (CommRingCat.of F))} {a : N ⟶ P.D} {a' : N ⟶ P'.D}
    (hs : (𝔹).map (a ≫ P.incl) ≫
      (((𝔹).obj G).innerIso (rationalPoints.map ((𝔹).map m) y)).hom = (𝔹).map (a' ≫ P'.incl)) :
    LeviPreimage.Aligned K a a' := by
  have h₀ := P.connectedFixed.baseChange (baseMap F K)
  have h₁ := P'.connectedFixed.baseChange (baseMap F K)
  obtain ⟨e, he⟩ := h₀.transport h₁
    (((𝔹).obj G).innerIso (rationalPoints.map ((𝔹).map m) y)) h.intertwines
  refine ⟨e, ?_⟩
  have := h₁.mono_hom
  apply eq_of_comp_eq_of_mono ((𝔹).map P'.incl)
  rw [Category.assoc, he, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
  exact hs

end CentralizerPoint
end Langlands.Endoscopy.Weighted
