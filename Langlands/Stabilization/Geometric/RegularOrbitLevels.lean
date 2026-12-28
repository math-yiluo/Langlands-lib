import Langlands.Stabilization.Geometric.RegularOrbitFactors
import Langlands.Stabilization.Geometric.LeviStableHeights
import Langlands.Stabilization.Geometric.HeightComparison
import Langlands.Stabilization.Geometric.LeviDomainSupport
import Langlands.Stabilization.Geometric.Descent.DescendantHeight

/-! The remaining height condition on a tuple of ordinary projections. -/

noncomputable section
set_option autoImplicit false
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme Langlands.Endoscopy CategoryTheory AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj NNReal

universe u
namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}

set_option maxHeartbeats 600000 in
theorem GlobalKGroup.localHeight_conj (M : GlobalKGroup F) (i : M.Index) (v : Place F)
    (x y : M.factorPoints i v)
    (h : (M.localGroup v).toMultipleGroup.GeometricallyConjugate
      (i := (M.localization v).index i) (j := (M.localization v).index i) x y) :
    M.localHeight i v x = M.localHeight i v y := by
  have := (M.component i).reductive.isAffineHom
  have := isAffine_of_isAffineHom (M.component i).G.X.hom
  let A := (M.component i).G
  let e := (M.localization v).component i
  have hu (χ : rationalCharacters A) :
      characterUnits F A χ.toMul (placeCompletion F v) (e.toPlacePoints x) =
        characterUnits F A χ.toMul (placeCompletion F v) (e.toPlacePoints y) := by
    let m := CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom
    let b := GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) A
    let ψ := rationalCharacters.baseChange (algebraBaseMap F (AtPlace F v)) χ
    have he (t : M.factorPoints i v) :
        characterUnits F A χ.toMul (placeCompletion F v) (e.toPlacePoints t) =
          Units.map m.hom.toRingHom.toMonoidHom
            (rationalCharacterEval (characterRestrict e.iso.inv ψ) t) := by
      refine (characterUnits_naturality F A χ.toMul m (b (rationalPoints.map e.iso.inv t))).trans ?_
      exact congrArg (Units.map m.hom.toRingHom.toMonoidHom)
        ((characterUnits_baseChange χ (rationalPoints.map e.iso.inv t)).trans
          (rationalCharacterEval_characterRestrict e.iso.inv ψ t).symm)
    exact (he x).trans ((congrArg (Units.map m.hom.toRingHom.toMonoidHom)
      (h.character (characterRestrict e.iso.inv ψ))).trans (he y).symm)
  suffices (M.localHeight i v x).toAdd = (M.localHeight i v y).toAdd from
    congrArg Multiplicative.ofAdd this
  apply DFunLike.ext
  intro χ
  have hn : localCharacterNorm F A χ.toMul v (e.toPlacePoints x) =
      localCharacterNorm F A χ.toMul v (e.toPlacePoints y) := congrArg (placeNorm F v) (hu χ)
  exact congrArg (fun a : ℝ≥0ˣ => Real.log ((a : ℝ≥0) : ℝ))
    ((characterNorm_ofPlace F A χ.toMul v (e.toPlacePoints x)).trans
      (hn.trans (characterNorm_ofPlace F A χ.toMul v (e.toPlacePoints y)).symm))

namespace RegularOrbit
open GeometricTests

variable (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V)

theorem stable_level (i : M.Index) (w : V) (x y : M.factorPoints i w.val)
    (z : W.LocalPoints w.val)
    (h : (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
      (i := (M.localization w.val).index i) (j := (M.localization w.val).index i) x
      (rationalPoints.map ((W.localTorus w.val).embed ((M.localization w.val).index i)) z * y)) :
    W.quotientHeight i (M.localHeight i w.val x).toAdd =
      W.quotientHeight i (M.localHeight i w.val y).toAdd := by
  let t := rationalPoints.map ((W.localTorus w.val).embed ((M.localization w.val).index i)) z
  have he := M.localHeight_conj i w.val x (t * y) h
  rw [he, map_mul, toAdd_mul, map_add,
    W.quotientHeight_factorImage V i w t ⟨z,rfl⟩, zero_add]

include hV in
theorem domain_of_related {j : M.Indices V} (x y : M.ComponentPoints V j)
    (hy : y ∈ W.domain V j)
    (h : W.StableRelated (⟨j,x⟩ : M.Points V) ⟨j,y⟩) : x ∈ W.domain V j := by
  obtain ⟨i,rfl⟩ : ∃ i, M.indices V i = j := M.onto V j
  rw [W.domain_indices hV, W.mem_componentDomain_iff] at hy ⊢
  rw [M.height_eq_sumHeight] at hy ⊢
  unfold sumHeight at hy ⊢
  rw [map_sum] at hy ⊢
  refine Eq.trans ?_ hy
  apply Finset.sum_congr rfl
  intro w _
  obtain ⟨z,hz⟩ := h w
  exact stable_level i w (x w) (y w) z hz

variable (δ : ζ.RegularStableClass V) (p : Box δ)

/-- A common component pattern with a member of the stable class. -/
def Compatible : Prop :=
  ∃ (c : ↥δ.orbits) (x y : M.Points V), (∀ w, atPlace w x ∈ (p w).val) ∧
    y ∈ c.val.val ∧ x.1 = y.1

include hV in
theorem compatible_iff : Compatible δ p ↔ Admissible δ p := by
  constructor
  · rintro ⟨c,⟨j,x⟩,⟨k,y⟩,hx,hy,hjk⟩
    change j = k at hjk
    subst k
    refine ⟨⟨j,x⟩,domain_of_related hV x y (in_domain hy) ?_,hx⟩
    intro w
    obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (p w).property
    obtain ⟨z,hz,ez⟩ : atPlace w (⟨j,x⟩ : M.Points V) ∈ projection w b :=
      he.symm ▸ hx w
    let P (a : (M.localGroup w.val).toMultipleGroup.points) :=
      ∃ t : W.LocalPoints w.val, (M.localGroup w.val).toMultipleGroup.GeometricallyConjugate
        (i := a.1) (j := j w) a.2
        (rationalPoints.map ((W.localTorus w.val).embed (j w)) t * y w)
    exact (congrArg P ez).mp (δ.related b hb z hz c.val c.property _ hy w)
  · intro ha
    obtain ⟨c,rfl⟩ := (admissible_iff hV δ p).mp ha
    obtain ⟨_,j,a,_,hc,_⟩ := c.val.property
    have hx : (⟨j,a.val⟩ : M.Points V) ∈ c.val.val := by
      rw [hc]
      exact ⟨1,1,by simp⟩
    exact ⟨c,⟨j,a.val⟩,⟨j,a.val⟩,fun _ => ⟨_,hx,rfl⟩,hx,rfl⟩

theorem choose_point : ∃ x : M.Points V, ∀ w, atPlace w x ∈ (p w).val := by
  have hex (w : V) : ∃ x : M.Points V, atPlace w x ∈ (p w).val := by
    obtain ⟨b,_,he⟩ := Finset.mem_image.mp (p w).property
    obtain ⟨_,j,a,_,hc,_⟩ := b.property
    refine ⟨⟨j,a.val⟩,?_⟩
    rw [← he]
    exact ⟨⟨j,a.val⟩,by rw [hc]; exact ⟨1,1,by simp⟩,rfl⟩
  choose x hx using hex
  exact ⟨⟨fun w => (x w).1 w, fun w => (x w).2 w⟩,hx⟩

include hV in
theorem admissible_single [Subsingleton M.Index] : Admissible δ p := by
  obtain ⟨x,hx⟩ := choose_point δ p
  obtain ⟨b,hb⟩ := δ.nonempty
  obtain ⟨_,j,a,_,hc,_⟩ := b.property
  have ha : (⟨j,a.val⟩ : M.Points V) ∈ b.val := by rw [hc]; exact ⟨1,1,by simp⟩
  refine (compatible_iff hV δ p).mp ⟨⟨b,hb⟩,x,⟨j,a.val⟩,hx,ha,?_⟩
  obtain ⟨i,hi⟩ := M.onto V x.1
  obtain ⟨k,hk⟩ := M.onto V j
  exact hi.symm.trans ((congrArg (M.indices V) (Subsingleton.elim i k)).trans hk)

include hV in
theorem admissible_one_infinite (v : InfinitePlace F) (hv : ∀ u : InfinitePlace F, u = v) :
    Admissible δ p := by
  let w : V := ⟨.inl v,hV v⟩
  obtain ⟨x,hx⟩ := choose_point δ p
  obtain ⟨b,hb,he⟩ := Finset.mem_image.mp (p w).property
  obtain ⟨y,hy,ey⟩ : atPlace w x ∈ projection w b := he.symm ▸ hx w
  refine (compatible_iff hV δ p).mp ⟨⟨b,hb⟩,x,y,hx,hy,?_⟩
  funext i
  rcases i with ⟨u|u,hu⟩
  · obtain rfl := hv u
    exact congrArg Sigma.fst ey.symm
  · exact (M.finite_index_subsingleton u).elim _ _

end RegularOrbit
end Langlands.Stabilization.Geometric
