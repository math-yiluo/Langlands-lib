import Langlands.Endoscopy.Weighted.FacetLabelledTorus
import Langlands.Ngo.CameralToralPart
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Langlands.GroupScheme.Torus.CocharacterDatum
import Langlands.GroupScheme.Torus.ToralCoordinates

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme.GaloisPointComparison GroupScheme.SplitCharacterPoint
open scoped CategoryTheory.MonObj GeometricLie ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 140000

section Detection

variable {l E : Type u} [Field l] [Field E]
    {T : CommGroupScheme (Spec (CommRingCat.of l))}
    {U : CommGroupScheme (Spec (CommRingCat.of E))}

private theorem detect [Infinite l] (hT : IsSplitTorus T.toGrp) (j : l →+* E)
    (w : characterLattice T ≃ₗ[ℤ] characterLattice U)
    (s : Lie.AffinePoints T.toGrp l → Lie.AffinePoints U.toGrp E)
    (hs : ∀ t χ, j (Lie.characterValue χ t : l) = Lie.characterValue (w χ) (s t))
    {b : AddMonoidAlgebra E (characterLattice U)} (hb : ∀ t, pointLift (s t) b = 0) : b = 0 := by
  let : Module.Free ℤ (characterLattice T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  let e : characterLattice U → (Lie.AffinePoints T.toGrp l →* E) := fun χ =>
    { toFun := fun t => j (Lie.characterValue (w.symm χ) t : l)
      map_one' := by rw [CocharacterDatum.characterValue_one, Units.val_one, map_one]
      map_mul' := by intros; rw [CocharacterDatum.characterValue_mul, Units.val_mul, map_mul] }
  have he : Function.Injective e := by
    intro χ ψ h
    by_contra hne
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℤ
      (sub_ne_zero.mpr (w.symm.injective.ne hne))
    apply hf
    rw [map_sub, sub_eq_zero]
    apply FlagCore.eq_of_forall_zpow_eq (k := l)
    intro z
    let φ : characterLattice T →+ Additive lˣ :=
      { toFun := fun c => Additive.ofMul (z ^ f c)
        map_zero' := by simp
        map_add' := by intros; simp [zpow_add] }
    obtain ⟨t, ht⟩ := exists_torus_characterValue_eq hT φ
    have ht' : j (Lie.characterValue (w.symm χ) t : l) =
        j (Lie.characterValue (w.symm ψ) t : l) := DFunLike.congr_fun h t
    rw [ht, ht] at ht'
    exact Units.ext (j.injective ht')
  have hli := (linearIndependent_monoidHom (Lie.AffinePoints T.toGrp l) E).comp e he
  have h0 : Finsupp.linearCombination E (fun χ => ⇑(e χ)) b.coeff = 0 := by
    funext t
    have hval (χ : characterLattice U) : (value χ (s t) : E) = e χ t := by
      change (Lie.characterValue χ (s t) : E) = j (Lie.characterValue (w.symm χ) t : l)
      rw [hs, w.apply_symm_apply]
    have ht := hb t
    rw [pointLift, AddMonoidAlgebra.lift_apply] at ht
    change (b.coeff.sum fun χ c => c • (value χ (s t) : E)) = 0 at ht
    simp only [Finsupp.sum, hval] at ht
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply]
    exact ht
  have := linearIndependent_iff.mp hli b.coeff h0
  exact AddMonoidAlgebra.coeff_injective (by simpa using this)

private theorem transfer_eval (j : l →+* E)
    (w : characterLattice T ≃ₗ[ℤ] characterLattice U)
    (a : AddMonoidAlgebra l (characterLattice T))
    {A B : Type u} [CommRing A] [Algebra l A] [CommRing B] [Algebra E B]
    (f : A →+* B) (hf : ∀ z, f (algebraMap l A z) = algebraMap E B (j z))
    (t : Lie.AffinePoints T.toGrp A) (s : Lie.AffinePoints U.toGrp B)
    (hs : ∀ χ, f (Lie.characterValue χ t : A) = Lie.characterValue (w χ) s) :
    f (pointLift t a) = pointLift s
      (a.coeff.sum fun χ c => AddMonoidAlgebra.single (w χ) (j c)) := by
  rw [pointLift, AddMonoidAlgebra.lift_apply]
  change f (a.coeff.sum fun χ c => c • (Lie.characterValue χ t : A)) = _
  simp only [Finsupp.sum, map_sum, Algebra.smul_def, map_mul, hf, hs, pointLift_single]
  rfl

private theorem eval_match [Infinite l] (hT : IsSplitTorus T.toGrp) (j : l →+* E)
    (w : characterLattice T ≃ₗ[ℤ] characterLattice U)
    (s : Lie.AffinePoints T.toGrp l → Lie.AffinePoints U.toGrp E)
    (hs : ∀ t χ, j (Lie.characterValue χ t : l) = Lie.characterValue (w χ) (s t))
    (a : AddMonoidAlgebra l (characterLattice T)) (b : AddMonoidAlgebra E (characterLattice U))
    (hab : ∀ t, j (pointLift t a) = pointLift (s t) b)
    {A B : Type u} [CommRing A] [Algebra l A] [CommRing B] [Algebra E B]
    (f : A →+* B) (hf : ∀ z, f (algebraMap l A z) = algebraMap E B (j z))
    (t : Lie.AffinePoints T.toGrp A) (t' : Lie.AffinePoints U.toGrp B)
    (ht : ∀ χ, f (Lie.characterValue χ t : A) = Lie.characterValue (w χ) t') :
    f (pointLift t a) = pointLift t' b := by
  rw [transfer_eval j w a f hf t t' ht]
  apply congrArg (pointLift t')
  apply sub_eq_zero.mp
  apply detect hT j w s hs
  intro h
  rw [map_sub, ← transfer_eval j w a j (fun _ => rfl) h (s h) (hs h), hab, sub_self]

end Detection

section Points

variable {F l : Type u} [Field F] [Field l] [Algebra F l]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    {T : CommGroupScheme (Spec (CommRingCat.of l))}
    {A : Type u} [CommRing A] [Algebra F A] [Algebra l A] [IsScalarTower F l A]

/-- Evaluate the specified map to the base change of `G` on a torus point over
a test algebra, then conjugate by the extension of the given field point. -/
def conjugatedTorusPoint (m : T.toGrp ⟶ baseChanged F l G) (g : Lie.AffinePoints G l)
    (t : Lie.AffinePoints T.toGrp A) : Lie.AffinePoints G A :=
  let z := Lie.affineMap G ((Algebra.ofId l A).restrictScalars F) g
  z * Lie.affineBaseChangeEquiv F l G A (t ≫ m.hom.hom) * z⁻¹

theorem conjugatedTorusPoint_specialize (m : T.toGrp ⟶ baseChanged F l G)
    (g : Lie.AffinePoints G l) (hT : IsSplitTorus T.toGrp)
    (t : Lie.AffinePoints T.toGrp A) :
    Lie.affineMap G ((pointLift t).restrictScalars F)
      (conjugatedTorusPoint m g (universalPoint hT)) = conjugatedTorusPoint m g t := by
  have hc : ((pointLift t).restrictScalars F).comp
      ((Algebra.ofId l (AddMonoidAlgebra l (characterLattice T))).restrictScalars F) =
        (Algebra.ofId l A).restrictScalars F := by
    ext a
    exact (pointLift t).commutes a
  have hm : Lie.affineMap (baseChanged F l G) (pointLift t)
      (universalPoint hT ≫ m.hom.hom) = t ≫ m.hom.hom := by
    rw [Lie.affineMap_apply, ← Category.assoc]
    exact congrArg (fun z => z ≫ m.hom.hom) (affineMap_pointLift hT t)
  unfold conjugatedTorusPoint
  rw [map_mul, map_mul, map_inv, ← Lie.affineMap_comp, hc,
    ← Lie.affineBaseChangeEquiv_naturality, hm]

private theorem eval_map {B : Type u} [CommRing B] [Algebra F B]
    (f : A →ₐ[F] B) (x : Lie.AffinePoints G A) (a : Γ(G.X.left, ⊤)) :
    G.affinePointEvaluation (CommAlgCat.of F B) (Lie.affineMap G f x) a =
      f (G.affinePointEvaluation (CommAlgCat.of F A) x a) :=
  G.affinePointEvaluation_map (CommAlgCat.ofHom f) x a

private theorem eval_conjugatedTorusPoint (m : T.toGrp ⟶ baseChanged F l G)
    (g : Lie.AffinePoints G l) (hT : IsSplitTorus T.toGrp)
    (t : Lie.AffinePoints T.toGrp A) (a : Γ(G.X.left, ⊤)) :
    G.affinePointEvaluation (CommAlgCat.of F A) (conjugatedTorusPoint m g t) a =
      pointLift t (G.affinePointEvaluation
        (CommAlgCat.of F (AddMonoidAlgebra l (characterLattice T)))
        (conjugatedTorusPoint m g (universalPoint hT)) a) := by
  rw [← conjugatedTorusPoint_specialize m g hT t, eval_map]
  rfl

variable {E : Type u} [Field E] [Algebra F E]
    {U : CommGroupScheme (Spec (CommRingCat.of E))}

/-- Equality of ambient images for matching labelled split torus points over
the fields extends to matching points over arbitrary test algebras. -/
theorem affineMap_eq_conjugatedTorusPoint [Infinite l] [IsAffine G.X.left] (j : l →ₐ[F] E)
    (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)
    (m : T.toGrp ⟶ baseChanged F l G) (n : U.toGrp ⟶ baseChanged F E G)
    (g : Lie.AffinePoints G E) (w : characterLattice T ≃ₗ[ℤ] characterLattice U)
    (h : ∀ t : Lie.AffinePoints T.toGrp l, ∃ s : Lie.AffinePoints U.toGrp E,
      Lie.affineMap G j (Lie.affineBaseChangeEquiv F l G l (t ≫ m.hom.hom)) =
        g * Lie.affineBaseChangeEquiv F E G E (s ≫ n.hom.hom) * g⁻¹ ∧
      ∀ χ, j (Lie.characterValue χ t : l) = Lie.characterValue (w χ) s)
    {B : Type u} [CommRing B] [Algebra F B] [Algebra E B] [IsScalarTower F E B]
    (f : A →ₐ[F] B) (hf : ∀ z, f (algebraMap l A z) = algebraMap E B (j z))
    (t : Lie.AffinePoints T.toGrp A) (s : Lie.AffinePoints U.toGrp B)
    (ht : ∀ χ, f (Lie.characterValue χ t : A) = Lie.characterValue (w χ) s) :
    Lie.affineMap G f (Lie.affineBaseChangeEquiv F l G A (t ≫ m.hom.hom)) =
      conjugatedTorusPoint n g s := by
  choose r hr hw using h
  have hleft {D : Type u} [CommRing D] [Algebra F D] [Algebra l D] [IsScalarTower F l D]
      (x : Lie.AffinePoints T.toGrp D) :
      Lie.affineBaseChangeEquiv F l G D (x ≫ m.hom.hom) = conjugatedTorusPoint m 1 x := by
    rw [conjugatedTorusPoint, map_one, one_mul, inv_one, mul_one]
  have hright (x : Lie.AffinePoints U.toGrp E) :
      g * Lie.affineBaseChangeEquiv F E G E (x ≫ n.hom.hom) * g⁻¹ = conjugatedTorusPoint n g x := by
    have he : (Algebra.ofId E E).restrictScalars F = AlgHom.id F E := by ext; rfl
    rw [conjugatedTorusPoint, he, Lie.affineMap_id]
  apply G.affinePointEvaluation_injective (CommAlgCat.of F B)
  funext a
  dsimp only
  rw [hleft, eval_map, eval_conjugatedTorusPoint m 1 hT, eval_conjugatedTorusPoint n g hU]
  refine eval_match hT j.toRingHom w r hw _ _ ?_ f.toRingHom hf t s ht
  intro x
  have hx := congrArg (fun y => G.affinePointEvaluation (CommAlgCat.of F E) y a) (hr x)
  dsimp only at hx
  rw [hleft, hright, eval_map, eval_conjugatedTorusPoint m 1 hT,
    eval_conjugatedTorusPoint n g hU] at hx
  exact hx

end Points

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {l : Type u} [Field l] [Algebra F l]

local notation "K" => SeparableClosure F

/-- Agreement on labelled torus points identifies the toral expansion on
every tangent vector after transport of its coefficients. -/
theorem Chart.MatchesTorus.exists_tangent {j : l →ₐ[F] K}
    {p : SplitPinning (baseChanged F l C.G)} {L : LeviCoordinates p D R}
    (hm : C.MatchesTorus j L) (X : ToralPoint D l) :
    ∃ ξ : lieKernel p.torus.toGrp l, IsToralTangent ξ (L.coordinates X) ∧
      lieAlongEmbedding C.G j (toralVector p ξ) =
        C.expand (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X, 0) := by
  let : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite l := Infinite.of_injective _ (algebraMap F l).injective
  obtain ⟨ξ, hξ⟩ := exists_isToralTangent p.isSplitTorus (L.coordinates X)
  refine ⟨ξ, hξ, ?_⟩
  obtain ⟨ζ, hζ, he⟩ := C.toral (j.toRingHom.toAddMonoidHom.toIntLinearMap.comp X)
  rw [he]
  let w := L.weight.symm.trans C.L.weight
  have hw (x : D.X) : w (L.weight x) = C.L.weight x := by simp [w]
  let f := GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of F) j
  have hf (z : l) : f (algebraMap l (DualNumber l) z) = algebraMap K (DualNumber K) (j z) :=
    TrivSqZeroExt.ext rfl (map_zero j)
  have ht (χ : characterLattice p.torus) :
      f (Lie.characterValue χ ξ.val : DualNumber l) = Lie.characterValue (w χ) ζ.val := by
    obtain ⟨x, rfl⟩ := L.weight.surjective χ
    rw [hw]
    apply TrivSqZeroExt.ext
    · change j (Lie.characterValue (L.weight x) ξ.val : DualNumber l).fst = _
      rw [ToralCoordinates.characterValue_fst, map_one, ToralCoordinates.characterValue_fst]
    · change j (Lie.characterValue (L.weight x) ξ.val : DualNumber l).snd = _
      rw [← hξ, ← hζ, L.coordinates_apply, C.L.coordinates_apply]
      rfl
  apply Additive.toMul.injective
  apply Subtype.ext
  refine affineMap_eq_conjugatedTorusPoint j p.isSplitTorus C.p.toSplitPinning.isSplitTorus p.inclusion
    C.p.toSplitPinning.inclusion C.g w ?_ f hf ξ.val ζ.val ht
  intro t
  obtain ⟨s, hs, hc⟩ := hm t
  refine ⟨s, hs, ?_⟩
  intro χ
  obtain ⟨x, rfl⟩ := L.weight.surjective χ
  rw [hw]
  exact hc x

end Langlands.Endoscopy.Weighted.Facet
