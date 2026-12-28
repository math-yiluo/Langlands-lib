import Langlands.Stabilization.Geometric.FrameCharacters
import Langlands.Stabilization.Geometric.RegularOrbitLevels

/-! # Stable conjugacy and the height domain across components -/

noncomputable section

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Endoscopy CategoryTheory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u
namespace Langlands.Stabilization.Geometric

section Local
variable {F K : Type u} [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]
    {M : MultipleGroup F} {N : MultipleGroup K} (L : Localization M N)
    {i j : M.Index}

def Localization.characterAt (i : M.Index) (χ : rationalCharacters (M.component i).G) :
    rationalCharacters (N.component (L.index i)).G :=
  characterRestrict (L.component i).iso.inv (rationalCharacters.baseChange (algebraBaseMap F K) χ)

theorem Localization.eval_characterAt (i : M.Index) (χ : rationalCharacters (M.component i).G)
    (T : Over (Spec (CommRingCat.of K))) (x : T ⟶ (N.component (L.index i)).G.X) :
    characterEval (L.characterAt i χ) T x =
      characterEval χ ((Over.map (algebraBaseMap F K)).obj T) ((L.component i).forget x) := by
  rw [Localization.characterAt,characterEval_characterRestrict,
    rationalCharacters.characterEval_baseChange]
  rfl

theorem Localization.eval_match
    {χ : rationalCharacters (M.component i).G} {ψ : rationalCharacters (M.component j).G}
    (h : M.CharacterMatch i j χ ψ)
    {x : (N.component (L.index i)).points} {y : (N.component (L.index j)).points}
    (hc : N.GeometricallyConjugate (i := L.index i) (j := L.index j) x y) :
    rationalCharacterEval (L.characterAt i χ) x = rationalCharacterEval (L.characterAt j ψ) y := by
  let a : barSpec K ⟶ Over.mk (𝟙 (Spec (CommRingCat.of K))) := Over.homMk (barSpec K).hom
  have hp := fieldExtension_fpqc K (AlgebraicClosure K)
  have : Surjective (algebraBaseMap K (AlgebraicClosure K)) := hp.1
  have : Flat (algebraBaseMap K (AlgebraicClosure K)) := hp.2.1
  have : Epi a.left := Flat.epi_of_flat_of_surjective (algebraBaseMap K (AlgebraicClosure K))
  have : Epi a := Over.epi_of_epi_left _
  obtain ⟨f,hf,k,hk,he,_⟩ := L.compatible
  obtain ⟨g,hg⟩ := isConj_iff.mp (hc k hk)
  have ev := congrArg (characterEval (L.characterAt i χ) (barSpec K)) hg
  rw [map_mul,map_mul,map_inv,mul_comm _ (characterEval _ _ (a ≫ x)),mul_inv_cancel_right] at ev
  have eq : characterEval (L.characterAt i χ) (barSpec K) (a ≫ x) =
      characterEval (L.characterAt j ψ) (barSpec K) (a ≫ y) := by
    rw [ev,L.eval_characterAt,L.eval_characterAt,he,characterEval_apply,characterEval_apply,
      h f hf (L.closure.test (𝟙 (barSpec K)))]
  rw [rationalCharacterEval_apply,rationalCharacterEval_apply]
  apply congrArg
  apply (cancel_epi a).mp
  rw [characterEval_apply,characterEval_apply,Category.assoc,Category.assoc] at eq
  exact (Gm.pointsEquiv _ _).injective eq

end Local

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}

namespace GlobalKGroup

theorem height_character (M : GlobalKGroup F) (i : M.Index) (v : Place F)
    (x : M.factorPoints i v) (χ : rationalCharacters (M.component i).G) :
    (M.localHeight i v x).toAdd χ =
      Real.log ((placeNorm F v (Units.map
        (CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom).hom.toRingHom.toMonoidHom
        (rationalCharacterEval ((M.localization v).characterAt i χ) x)) : ℝ≥0) : ℝ) := by
  have := (M.component i).reductive.isAffineHom
  have := isAffine_of_isAffineHom (M.component i).G.X.hom
  let A := (M.component i).G
  let e := (M.localization v).component i
  let m := CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom
  let b := GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) A
  have hu : characterUnits F A χ.toMul (placeCompletion F v) (e.toPlacePoints x) =
      Units.map m.hom.toRingHom.toMonoidHom
        (rationalCharacterEval ((M.localization v).characterAt i χ) x) := by
    refine (characterUnits_naturality F A χ.toMul m (b (rationalPoints.map e.iso.inv x))).trans ?_
    exact congrArg (Units.map m.hom.toRingHom.toMonoidHom)
      ((characterUnits_baseChange χ (rationalPoints.map e.iso.inv x)).trans
        (rationalCharacterEval_characterRestrict e.iso.inv _ x).symm)
  exact congrArg (fun a : ℝ≥0ˣ => Real.log ((a : ℝ≥0) : ℝ))
    ((characterNorm_ofPlace F A χ.toMul v (e.toPlacePoints x)).trans
      (congrArg (placeNorm F v) hu))

theorem height_match (M : GlobalKGroup F) (i j : M.Index)
    (x : M.ComponentPoints V (M.indices V i)) (y : M.ComponentPoints V (M.indices V j))
    (hc : ∀ w : V, (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := M.indices V i w) (j := M.indices V j w) (x w) (y w))
    {χ : rationalCharacters (M.component i).G} {ψ : rationalCharacters (M.component j).G}
    (h : M.toMultipleGroup.CharacterMatch i j χ ψ) :
    (M.height V i x).toAdd χ = (M.height V j y).toAdd ψ := by
  rw [M.height_eq_sumHeight,M.height_eq_sumHeight]
  unfold sumHeight
  rw [AddMonoidHom.finsetSum_apply,AddMonoidHom.finsetSum_apply]
  apply Finset.sum_congr rfl
  intro w _
  rw [M.height_character,M.height_character,(M.localization w.val).eval_match h (hc w)]

end GlobalKGroup

namespace RegularOrbit
variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

include hV in
/-- Related tuples satisfy the same height condition even if they lie on
different components. -/
theorem domain_across {x y : M.Points V} (hy : y.2 ∈ W.domain V y.1)
    (h : W.StableRelated x y) : x.2 ∈ W.domain V x.1 := by
  obtain ⟨l,x⟩ := x
  obtain ⟨k,y⟩ := y
  obtain ⟨i,rfl⟩ : ∃ i, M.indices V i = l := M.onto V l
  obtain ⟨j,rfl⟩ : ∃ j, M.indices V j = k := M.onto V k
  choose z hz using h
  let t := W.embedAt V (M.indices V j) z * y
  have ht : t ∈ W.domain V (M.indices V j) :=
    (W.domain V _).mul_mem ((centralHeight W).2.2.2 V _ z) hy
  change x ∈ W.domain V (M.indices V i)
  rw [W.domain_indices hV] at ht ⊢
  obtain ⟨b,hb⟩ := ht
  change realCharacterDualMap F W.Z.toGrp (M.component j).G (W.embed j) b =
    (M.height V j t).toAdd at hb
  refine ⟨b,?_⟩
  change realCharacterDualMap F W.Z.toGrp (M.component i).G (W.embed i) b =
    (M.height V i x).toAdd
  apply DFunLike.ext
  intro χ
  obtain ⟨ψ,hm⟩ := M.toMultipleGroup.exists_match i j χ
  change b (characterRestrict (W.embed i) χ) = _
  rw [hm.central W.toCentralTorus,M.height_match i j x t hz hm,← hb]
  rfl

include hV in
/-- Every choice of local ordinary factors of a regular stable class
occurs in its sum over the height domain. -/
theorem admissible (δ : ζ.RegularStableClass V) (p : Box δ) : Admissible δ p := by
  obtain ⟨x,hx⟩ := choose_point δ p
  obtain ⟨b,hb⟩ := δ.nonempty
  obtain ⟨_,j,a,_,he,_⟩ := b.property
  have ha : (⟨j,a.val⟩ : M.Points V) ∈ b.val := by rw [he]; exact ⟨1,1,by simp⟩
  refine ⟨x,domain_across hV (in_domain ha) ?_,hx⟩
  intro w
  obtain ⟨c,hc,ep⟩ := Finset.mem_image.mp (p w).property
  obtain ⟨y,hy,ey⟩ : atPlace w x ∈ projection w c := ep.symm ▸ hx w
  let R (z : (M.localGroup w.val).toMultipleGroup.points) : Prop :=
    ∃ t : W.LocalPoints w.val, (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := z.1) (j := j w) z.2 (rationalPoints.map ((W.localTorus w.val).embed (j w)) t * a.val w)
  change R (atPlace w x)
  rw [← ey]
  exact δ.related c hc y hy b hb ⟨j,a.val⟩ ha w

def boxEquiv (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (δ : ζ.RegularStableClass V) :
    ↥δ.orbits ≃ Box δ :=
  Equiv.ofBijective (project δ)
    ⟨project_injective hV δ,fun p => (admissible_iff hV δ p).mp (admissible hV δ p)⟩

end RegularOrbit
end Langlands.Stabilization.Geometric
