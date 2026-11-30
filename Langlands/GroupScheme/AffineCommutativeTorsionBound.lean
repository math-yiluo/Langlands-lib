import Langlands.AbelianScheme.Tate.Integral
import Langlands.AlgebraicGeometry.SmoothPureDimensionProof
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Lie.SubgroupCellDimension
import Langlands.GroupScheme.Nilpotent.PerfectFieldProductProof
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Unipotent.RationalPointsProof
import Mathlib.RingTheory.RootsOfUnity.Basic

/-! # Prime-to-characteristic torsion in smooth connected affine commutative groups -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
  AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

namespace Langlands.GroupScheme

open Tate Polynomial

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem unipotent_point_eq_one_of_pow_eq_one {k : Type u} [Field k] [PerfectField k]
    (U : GroupScheme (Spec (.of k))) [IsAffineHom U.X.hom] [LocallyOfFiniteType U.X.hom]
    (hU : IsUnipotent U) {n : ℕ} (hn : (n : k) ≠ 0)
    (x : rationalPoints U) (hx : x ^ n = 1) : x = 1 := by
  obtain ⟨m, ρ, hρ⟩ := affineLinearEmbeddingStatement k U inferInstance inferInstance
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : Mono ρ.hom.hom := Over.mono_of_mono_left _
  let e : Matrix (Fin m) (Fin m) k ≃ₐ[k] Module.End k (Fin m → k) := Matrix.toLinAlgEquiv'
  let M : Matrix (Fin m) (Fin m) k := ρ.rationalMatrix x
  have hnil : IsNilpotent (e M - 1) := by
    rw [← map_one e, ← map_sub]
    exact ((perfectFieldUnipotentRationalPoints k U).1 hU _ ρ x).map e.toRingHom
  have hpow : e M ^ n = 1 := by
    have hp : ρ.rationalMatrix x ^ n = 1 := by rw [← map_pow, hx, map_one]
    rw [← map_pow, ← map_one e]
    apply congrArg e
    exact congrArg Units.val hp
  have hs : (e M).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := X ^ n - C 1)
    · exact (separable_X_pow_sub_C 1 hn one_ne_zero).squarefree
    · simp [hpow]
  have hs' : (e M - 1).IsSemisimple := by
    rw [← map_one (algebraMap k (Module.End k (Fin m → k))),
      Module.End.isSemisimple_sub_algebraMap_iff]
    exact hs
  have hM := sub_eq_zero.mp (Module.End.eq_zero_of_isNilpotent_isSemisimple hnil hs')
  apply ρ.rationalMatrix_injective
  rw [map_one]
  apply Units.ext
  exact e.injective (hM.trans (map_one e).symm)

private theorem card_splitTorus_le_of_factor {k : Type u} [Field k]
    (G : GroupScheme (Spec (.of k))) [IsAffineHom G.X.hom]
    {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    {U T : GroupScheme (Spec (.of k))} (e : G ≅ U ⊗ T)
    (I : Type u) [Finite I] (f : T ≅ splitTorus (Spec (.of k)) I) : Nat.card I ≤ d := by
  let p : (U ⊗ T).X ⟶ T.X := snd U.X T.X
  let j : T.X ⟶ (U ⊗ T).X := lift (1 : T.X ⟶ U.X) (𝟙 T.X)
  have hsec : j.left ≫ p.left = 𝟙 _ :=
    congrArg Over.Hom.left (lift_snd (1 : T.X ⟶ U.X) (𝟙 T.X))
  let eOver := (Grp.forget (Over (Spec (.of k)))).mapIso e
  let fOver := (Grp.forget (Over (Spec (.of k)))).mapIso f
  let : IsIso eOver.inv.left := (Over.forget _).map_isIso eOver.inv
  let : IsIso fOver.inv.left := (Over.forget _).map_isIso fOver.inv
  have : IsSeparated (U ⊗ T).X.hom := by
    have hw : eOver.inv.left ≫ G.X.hom = (U ⊗ T).X.hom := Over.w eOver.inv
    rw [← hw]
    infer_instance
  have : IsSeparated (p.left ≫ T.X.hom) := by
    rw [Over.w p]
    infer_instance
  have : IsSeparated p.left := IsSeparated.of_comp p.left T.X.hom
  have : IsClosedImmersion (j.left ≫ p.left) := by rw [hsec]; infer_instance
  have : IsClosedImmersion j.left := IsClosedImmersion.of_comp j.left p.left
  let a := fOver.inv.left ≫ j.left ≫ eOver.inv.left
  have : IsClosedImmersion a := inferInstanceAs
    (IsClosedImmersion (fOver.inv.left ≫ j.left ≫ eOver.inv.left))
  let Sp := splitTorus (Spec (.of k)) I
  let : IsAffineHom Sp.X.hom := isAffineHom_splitTorus_spec _ I
  let : Smooth Sp.X.hom := smooth_splitTorus I
  let : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have h₁ := Lie.finrank_kernel_cast_le_topologicalKrullDim Sp
  change (Module.finrank k (Additive (lieKernel Sp k)) : WithBot ℕ∞) ≤ _ at h₁
  rw [show Module.finrank k (Additive (lieKernel Sp k)) = Nat.card I from
    splitTorus.finrank_lieKernel I k] at h₁
  have h₂ : topologicalKrullDim Sp.X.left ≤ topologicalKrullDim G.X.left :=
    a.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le
  have h₃ := Langlands.AlgebraicGeometry.fieldSmoothTopologicalKrullDim k _ G.X.hom d hd inferInstance
  exact_mod_cast h₁.trans (h₂.trans h₃)

/-- The number of invertible-order rational torsion points of a smooth connected
commutative affine group over an algebraically closed field is at most `n ^ d`. -/
theorem natCard_level_le_pow_of_smooth_connected_affine {k : Type u} [Field k] [IsAlgClosed k]
    (G : CommGroupScheme (Spec (.of k))) [IsAffineHom G.X.hom] [ConnectedSpace G.X.left]
    {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom) (n : ℕ) (hn : (n : k) ≠ 0) :
    Nat.card (Level G.toGrp (Over.mk (𝟙 _)) n) ≤ n ^ d := by
  let : Smooth G.X.hom := hd.smooth
  let S := Spec (.of k)
  let R := Over.mk (𝟙 S)
  have hnil : IsNilpotentGroupScheme G.toGrp := by
    unfold IsNilpotentGroupScheme
    let : IsCommMonObj ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G.toGrp).X :=
      ((CommGroupScheme.baseChange (toAlgebraicClosure k)).obj G).comm
    infer_instance
  obtain ⟨U, T, hU, hUaff, _, hUunip, hT, ⟨e⟩⟩ :=
    (nilpotentPerfectFieldProduct k G.toGrp inferInstance inferInstance inferInstance).mp hnil
  let : Smooth U.X.hom := hU
  let : IsAffineHom U.X.hom := hUaff
  obtain ⟨I, hI, ⟨f⟩⟩ := toriAreSplit_of_isSepClosed k T hT
  let eT := (isoPointsEquiv f R).trans (splitTorus.affinePointsEquiv I (𝟙 S))
  let eP := (isoPointsEquiv e R).trans
    ((productPointsEquiv U T R).trans (MulEquiv.prodCongr (MulEquiv.refl _) eT))
  have hpow (x : Level G.toGrp R n) : eP (Additive.toMul x).val ^ n = 1 := by
    rw [← map_pow, (mem_levelGroup G.toGrp R n _).mp (Additive.toMul x).property, map_one]
  have hfst (x : Level G.toGrp R n) : (eP (Additive.toMul x).val).1 = 1 :=
    unipotent_point_eq_one_of_pow_eq_one U hUunip hn _ (congrArg Prod.fst (hpow x))
  let fI (x : Level G.toGrp R n) (i : I) : rootsOfUnity n k := ⟨(eP (Additive.toMul x).val).2 i,
    (mem_rootsOfUnity _ _).mpr (congrArg (fun p => p.2 i) (hpow x))⟩
  have hfI : Function.Injective fI := by
    intro x y hxy
    apply toSection_injective G.toGrp R n
    apply eP.injective
    apply Prod.ext
    · exact (hfst x).trans (hfst y).symm
    · funext i
      exact congrArg Subtype.val (congrFun hxy i)
  have hn' : n ≠ 0 := fun h => hn (by simp [h])
  let : NeZero n := ⟨hn'⟩
  calc
    _ ≤ Nat.card (I → rootsOfUnity n k) := Nat.card_le_card_of_injective _ hfI
    _ = Nat.card (rootsOfUnity n k) ^ Nat.card I := Nat.card_fun
    _ ≤ n ^ Nat.card I := Nat.pow_le_pow_left (card_rootsOfUnity k n) _
    _ ≤ n ^ d := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hn')
      (card_splitTorus_le_of_factor G.toGrp hd e I f)

end Langlands.GroupScheme
