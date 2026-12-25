import Langlands.Stabilization.Geometric.HeightInsertion
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism
import Mathlib.Data.Finset.NoncommProd

/-! # The character logarithm on a finite product of local components -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

private theorem localization_injective {v : Place F} {C : Component F}
    {D : Component (AtPlace F v)} (l : ComponentLocalization C D) :
    Function.Injective l.toPlacePoints := by
  let e := CommAlgCat.isoMk (AtPlace.equiv F v)
  have hi : Function.Injective (C.G.affinePointMap e.hom) := by
    intro x y h
    have h' := congrArg (C.G.affinePointMap e.inv) h
    rwa [← MonoidHom.comp_apply, ← C.G.affinePointMap_comp, ← MonoidHom.comp_apply,
      ← C.G.affinePointMap_comp, e.hom_inv_id, C.G.affinePointMap_id] at h'
  exact hi.comp ((GaloisPointComparison.baseChangeCoeffEquiv F (AtPlace F v) C.G).injective.comp
    (rationalPoints.mapEquiv l.iso.symm).injective)

namespace GlobalKGroup

variable (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index)

/-- Evaluation at an inserted place gives the original point in the completion model. -/
theorem atPlace_insertComponent (x : G.ComponentPoints V (G.indices V i)) (v : V) :
    atPlace F (G.component i).G v.val (G.insertComponent V i x) =
      ((G.localization v.val).component i).toPlacePoints (x v) := by
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  exact atPlace_insertFiniteFactors F (G.component i).G (Function.Embedding.subtype (· ∈ V))
    (fun w : V => ((G.localization w.val).component i).toPlacePoints (x w)) v

theorem atPlace_insertComponent_of_notMem (x : G.ComponentPoints V (G.indices V i))
    {v : Place F} (hv : v ∉ V) :
    atPlace F (G.component i).G v (G.insertComponent V i x) = 1 := by
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  refine atPlace_insertFiniteFactors_of_notMem F (G.component i).G
    (Function.Embedding.subtype (· ∈ V))
    (fun w : V => ((G.localization w.val).component i).toPlacePoints (x w)) ?_
  rintro ⟨w, rfl⟩
  exact hv w.property

theorem insertComponent_injective : Function.Injective (G.insertComponent V i) := by
  intro x y h
  funext v
  apply localization_injective ((G.localization v.val).component i)
  rw [← G.atPlace_insertComponent V i x v, ← G.atPlace_insertComponent V i y v, h]

theorem insertComponent_mulSingle [DecidableEq (↥V)] (v : V)
    (x : ((G.localGroup v.val).component (G.indices V i v)).points)
    [IsAffine (G.component i).G.X.left] :
    G.insertComponent V i (Pi.mulSingle v x) =
      ofPlace F (G.component i).G v.val
        (((G.localization v.val).component i).toPlacePoints x) := by
    apply ext_atPlace F (G.component i).G
    intro w
    by_cases hw : w ∈ V
    · let u : V := ⟨w, hw⟩
      change atPlace F _ u.val _ = atPlace F _ u.val _
      rw [G.atPlace_insertComponent]
      by_cases huv : u = v
      · rw [huv, Pi.mulSingle_eq_same, atPlace_ofPlace_same]
      · rw [Pi.mulSingle_eq_of_ne huv,
          atPlace_ofPlace_of_ne F (G.component i).G v.val u.val (fun h => huv (Subtype.ext h))]
        exact ((G.localization u.val).component i).toPlacePoints.map_one
    · rw [G.atPlace_insertComponent_of_notMem V i _ hw,
        atPlace_ofPlace_of_ne F (G.component i).G v.val w (fun h => hw (h.symm ▸ v.property))]

theorem characterLogHom_insertComponent :
    (characterLogHom F (G.component i).G).toMonoidHom.comp (G.insertComponent V i) =
      G.height V i := by
  classical
  let _ := (G.component i).reductive.isAffineHom
  let _ := isAffine_of_isAffineHom (G.component i).G.X.hom
  apply MonoidHom.pi_ext
  intro v x
  rw [MonoidHom.comp_apply, G.insertComponent_mulSingle]
  change G.localHeight i v.val x = ∏ w : V, G.localHeight i w.val
    ((Pi.mulSingle v x : G.ComponentPoints V (G.indices V i)) w)
  rw [Finset.prod_eq_single v]
  · rw [Pi.mulSingle_eq_same]
  · intro w _ hw
    rw [Pi.mulSingle_eq_of_ne hw]
    exact (G.localHeight i w.val).map_one
  · exact fun h => (h (Finset.mem_univ v)).elim

end GlobalKGroup

theorem GlobalCentralTorus.domain_indices_explicit {G : GlobalKGroup F} (Z : GlobalCentralTorus G)
    (V : Finset (Place F)) (i : G.Index) (hV : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ V) :
    Z.domain V (G.indices V i) = Z.componentDomain V i := by
  have aux (k : G.Index) (hk : G.indices V k = G.indices V i) :
      (hk ▸ Z.componentDomain V k : Subgroup (G.ComponentPoints V (G.indices V i))) =
        Z.componentDomain V i := by
    have hki : k = i := G.oneToOne V hV hk
    subst k
    rfl
  exact aux _ (G.onto V (G.indices V i)).choose_spec

theorem heightInsertion (F : Type u) [Field F] [NumberField F]
    (G : GlobalKGroup F) (V : Finset (Place F)) (i : G.Index) :
    HeightInsertionStatement F G V i := by
  have he := G.characterLogHom_insertComponent V i
  refine ⟨G.insertComponent_injective V i, he, ?_, ?_⟩
  · intro K hK k x
    have hk : characterLogHom F (G.component i).G k.val = 1 :=
      characterLog_eq_zero_on_compactSubgroup F (G.component i).G K hK k.property
    rw [map_mul, hk, mul_one]
    exact DFunLike.congr_fun he x
  · intro Z
    have hd : Z.componentDomain V i = (Z.adelicDomain i).comap (G.insertComponent V i) := by
      unfold GlobalCentralTorus.componentDomain
      rw [← he]
      rfl
    refine ⟨hd, Z.domain_indices_explicit V i, fun h => ?_⟩
    rw [hd, ← characterLogHom_ker]
    unfold GlobalCentralTorus.adelicDomain
    rw [h]
    rfl

end Langlands.Stabilization.Geometric
