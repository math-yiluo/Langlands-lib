import Langlands.Geometry.Perverse.RealizationPairing
import Langlands.Geometry.Perverse.LisseRealizationProof
import Langlands.Correspondence.Laumon.WeilRealizationTateTwistProof
import WeilConjectures.WeilSheaf.VerdierDualFinite
import WeilConjectures.WeilSheaf.DualIrreducible
import WeilConjectures.WeilSheaf.TensorHomAdjunction
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseAbelian
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseBidual
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse

/-! # Arithmetic models for duals of irreducible lisse Weil realizations -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ProEtale
open Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} [Fact ℓ.Prime]

section

variable {U : Scheme.{u}} [IrreducibleSpace U]

private lemma existsPair (G : LisseSheaf ℓ U) (hG : ¬ IsZero G.obj) :
    ∃ H : LisseSheaf ℓ U, IsIrreducibleAdicLocalSystem H.obj ∧
      Nontrivial ((lisseTensor H G).obj ⟶ (LisseSheaf.unit ℓ : LisseSheaf ℓ U).obj) := by
  let A := AdicSheaf.unit ℓ U
  let D := (AdicSheaf.ihom G.obj).obj A
  have hn : ¬ IsZero D := by
    intro h
    have eq := Mod.ihomMap_add (𝟙 D) (𝟙 D)
    rw [h.eq_of_src (𝟙 D + 𝟙 D) (𝟙 D), Mod.ihomMap_id] at eq
    have e : (𝟙 (Mod.ihom D)) = 0 := add_left_cancel (by rw [add_zero]; exact eq.symm)
    have hdd : IsZero ((Mod.ihom D).obj A) := (IsZero.iff_id_eq_zero _).mpr
      (congrArg (fun t : Mod.ihom D ⟶ Mod.ihom D ↦ t.app A) e)
    exact hG (hdd.of_iso (@asIso _ _ _ _ (Mod.bidual G.obj A) G.property.isIso_bidual))
  have hD : IsAdicLisseSheaf D := G.property.ihom (isAdicLisseSheaf_adicConstantSheaf U)
  obtain ⟨S, i, hi, hS⟩ := hD.exists_mono_isIrreducibleAdicLocalSystem hn
  have h : Nontrivial (S ⟶ D) := ⟨i, 0, fun hi0 ↦ by
    subst i
    exact hS.2.1 (IsZero.of_mono_zero S D)⟩
  exact ⟨⟨S, hS.1⟩, hS, ((Mod.ihomAdjunction G.obj).homEquiv S A).nontrivial⟩

end

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)]

section

open WeilSheaf

variable {U : Scheme.{u}} [U.Over (Spec (.of k))] [LocallyOfFiniteType (U ↘ Spec (.of k))]

private lemma monoIrreducible {F G : WeilSheaf k ℓ U} (hF : F.IsIrreducibleLisse)
    (hG : G.IsLisse) (f : F ⟶ G) (hf : f ≠ 0) : Mono f := by
  have : IsLocallyNoetherian (U ↘ Spec (.of k)).geometricFiber :=
    LocallyOfFiniteType.isLocallyNoetherian (U ↘ Spec (.of k)).geometricFiberToAlgebraicClosure
  have hk : (kernel f).IsLisse :=
    ((IsAdicLisseSheaf.kernel_cokernel hF.1 hG ((carrierFunctor k ℓ U).map f)).1).of_iso
      (PreservesKernel.iso _ f).symm
  rcases hF.2.2 _ (kernel.ι f) inferInstance hk with h | h
  · exact Preadditive.mono_of_kernel_zero (h.eq_of_src _ _)
  · exact absurd (by rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]) hf

private lemma isoOfPair {F G : WeilSheaf k ℓ U} (hF : F.IsIrreducibleLisse)
    (hG : G.IsIrreducibleLisse) (hn : Nontrivial (G ⟶ F.dual hF.1)) :
    Nonempty (G ≅ F.dual hF.1) := by
  obtain ⟨i, hi⟩ := exists_ne (0 : G ⟶ F.dual hF.1)
  let p := dualTranspose hF.1 hG.1 i
  have hp : p ≠ 0 := by
    intro h
    have h1 : Mod.transpose i.hom.hom.f = 0 := congrArg (fun f ↦ f.hom.hom.f) h
    exact hi (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
      (Endofunctor.Algebra.Hom.ext ((Mod.transpose_eq_zero_iff _).1 h1))))
  have := monoIrreducible hG hF.1.dual i hi
  have := monoIrreducible hF hG.1.dual p hp
  have hc : IsZero (cokernel i) := by
    by_contra hz
    obtain ⟨x, hx⟩ := (cokernel i).exists_nontrivial_stalk_of_not_isZero hz
    have h₁ := finrankStalk_le_of_mono p x
    have h₂ := finrankStalk_lt_of_mono i x hx
    rw [finrankStalk_dual] at h₁ h₂
    exact (not_lt_of_ge h₁) h₂
  have : Epi i := Preadditive.epi_of_cokernel_zero (hc.eq_of_tgt _ _)
  have : IsIso i := isIso_of_mono_of_epi i
  exact ⟨asIso i⟩

end

section

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] [CompactSpace X.left] [QuasiSeparatedSpace X.left]

set_option maxHeartbeats 1200000 in
private def lisseHomEquiv (H G : LisseSheaf ℓ X.left) :
    (H.obj ⟶ G.obj) ≃ (lisseWeilSheaf (k := k) H ⟶ lisseWeilSheaf G) := by
  obtain ⟨_, _⟩ := weilRealizationFullyFaithful k ℓ X
  let R := weilRealization k ℓ X
  let A := adicSheafEquivCondensedMod ℓ X.left
  let B := DerivedCategory.singleFunctor (Modules ℓ X.left) 0
  let I := (boundedConstructible (coeff ℓ X.left)).ι
  let F := WeilSheaf.toComplex (k₀ := k) (l := ℓ) (X := X.left)
  exact (Functor.FullyFaithful.ofFullyFaithful (A.functor ⋙ B)).homEquiv.trans
    (((Functor.FullyFaithful.ofFullyFaithful I).homEquiv (X := lisseComplex ℓ X.left H)
      (Y := lisseComplex ℓ X.left G)).symm.trans
      ((Functor.FullyFaithful.ofFullyFaithful R).homEquiv.trans
        ((Iso.homCongr (lisseWeilSheafComplexIso X H) (lisseWeilSheafComplexIso X G)).trans
          (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.symm)))

set_option maxHeartbeats 1600000 in
private lemma nontrivialPair (G H : LisseSheaf ℓ X.left)
    (h : Nontrivial ((lisseTensor H G).obj ⟶ (LisseSheaf.unit ℓ : LisseSheaf ℓ X.left).obj)) :
    Nontrivial (lisseWeilSheaf (k := k) H ⟶ (lisseWeilSheaf G).dual
      (WeilSheaf.isLisse_geometricFiberPullback _)) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  let F := lisseWeilSheaf (k := k) G
  let M := lisseWeilSheaf (k := k) H
  let I := (WeilSheaf.objectProperty k ℓ X.left).ι
  let e := Functor.FullyFaithful.ofFullyFaithful I
  let hF : F.IsLisse := WeilSheaf.isLisse_geometricFiberPullback _
  let B := lisseWeilSheaf (k := k) (LisseSheaf.unit ℓ : LisseSheaf ℓ X.left)
  let T := lisseWeilSheaf (k := k) (lisseTensor H G)
  let a : T.obj ≅ (ProEtaleWeilSheaf.tensorFunctor k ℓ X.left F.obj).obj M.obj :=
    I.mapIso (lisseWeilSheafTensorIso H G) ≪≫
      (ProEtaleWeilSheaf.tensorIhomDualFunctorIso F hF).symm.app M.obj
  let b : B.obj ≅ ProEtaleWeilSheaf.adicConstant k ℓ X.left :=
    ProEtaleWeilSheaf.geometricFiberPullbackUnitIso k ℓ X.left
  let adj := ProEtaleWeilSheaf.tensorIhomAdjunction k ℓ X.left F.obj
  have ht : Nontrivial (T ⟶ B) := (lisseHomEquiv X (lisseTensor H G) (LisseSheaf.unit ℓ)).symm.nontrivial
  let q : (T ⟶ B) ≃ (M ⟶ F.dual hF) :=
    e.homEquiv.trans ((Iso.homCongr a b).trans ((adj.homEquiv _ _).trans
      (e.homEquiv (X := M) (Y := F.dual hF)).symm))
  exact q.symm.nontrivial

set_option maxHeartbeats 1200000 in
lemma irreducibleDualModel [IsAffine X.left] [IrreducibleSpace X.left] [Smooth X.hom]
    (G : LisseSheaf ℓ X.left) (hG : IsIrreducibleAdicLocalSystem G.obj) :
    ∃ H : LisseSheaf ℓ X.left, Nonempty (lisseWeilSheaf (k := k) H ≅
      (lisseWeilSheaf G).dual (WeilSheaf.isLisse_geometricFiberPullback _)) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have : Smooth (X.left ↘ Spec (.of k)) := ‹Smooth X.hom›
  obtain ⟨H, hH, h⟩ := existsPair G hG.2.1
  exact ⟨H, isoOfPair (lisseRealization k ℓ X.left _ hG)
    (lisseRealization k ℓ X.left _ hH) (nontrivialPair X G H h)⟩

open CategoryTheory.MonoidalCategory AlgebraicGeometry.ProEtale.CondensedRing

private lemma lisseDualTwist {U : Scheme.{u}} [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [QuasiCompact (U ↘ Spec (.of k))]
    [IsSeparated (U ↘ Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (U ↘ Spec (.of k))]
    (F : WeilSheaf k ℓ U) (hF : F.IsLisse) :
    Nonempty (weilDual (WeilSheaf.toComplex.obj F) ≅
      ((WeilComplex.tateTwist k ℓ U d).obj
        (WeilSheaf.toComplex.obj (F.dual hF))) ⟦(2 * d : ℤ)⟧) := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (U ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_toComplex_iso_of_isLisse d F hF
  obtain ⟨a⟩ := WeilSheaf.nonempty_dual_tensorObj_tateTwistSheaf_iso F hF d
  let T := WeilSheaf.tateTwistSheaf k ℓ U d
  let hT := WeilSheaf.isLisse_tateTwistSheaf k ℓ U d
  let b : T.tensorObj (F.dual hF) hT ≅
      (F.dual hF).constantTwist (WeilSheaf.cyclotomicUnit k ℓ ^ (d : ℤ)) :=
    ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.ihomFunctorTateTwistIso d).app _ ≪≫
      ((F.dual hF).constantTwistObjIso _).symm)
  exact ⟨e ≪≫ (shiftFunctor _ (2 * d : ℤ)).mapIso
    (WeilSheaf.toComplex.mapIso (a ≪≫ b.symm) ≪≫
      (WeilComplex.tensorLisseToComplexIso T hT _).symm)⟩

set_option maxHeartbeats 1600000 in
/-- On a smooth irreducible affine the dual of an irreducible lisse realization
is again realizable, including its cohomological shift and Tate twist. -/
lemma irreducibleDualImage [IsAffine X.left] [IrreducibleSpace X.left] (d : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (G : LisseSheaf ℓ X.left) (hG : IsIrreducibleAdicLocalSystem G.obj) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    let R := weilRealization k ℓ X
    R.essImage (weilDual (R.obj (lisseComplex ℓ X.left G))) := by
  intro R
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have := SmoothOfRelativeDimension.smooth d X.hom
  have : SmoothOfRelativeDimension d (X.left ↘ Spec (.of k)) :=
    ‹SmoothOfRelativeDimension d X.hom›
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ)
    (X.left ↘ Spec (.of k))
  obtain ⟨H, ⟨e⟩⟩ := irreducibleDualModel X G hG
  obtain ⟨a⟩ := lisseDualTwist d (lisseWeilSheaf (k := k) G)
    (WeilSheaf.isLisse_geometricFiberPullback _)
  obtain ⟨t⟩ := weilRealizationTateTwist k ℓ X d
  obtain ⟨c, _⟩ := weilRealization_triangulated ℓ X
  let L := lisseComplex ℓ X.left H
  let B := (tensorRight (boundedConstructibleTateTwist ℓ X d 0)).obj L
  let D := WeilComplex.verdierDual k ℓ X.left
  exact ⟨B⟦(2 * d : ℤ)⟧, ⟨(R.commShiftIso (2 * d : ℤ)).app B ≪≫
    (shiftFunctor _ (2 * d : ℤ)).mapIso (t.app L ≪≫
      (WeilComplex.tateTwist k ℓ X.left d).mapIso
        (lisseWeilSheafComplexIso X H ≪≫ WeilSheaf.toComplex.mapIso e)) ≪≫
      a.symm ≪≫ D.mapIso (lisseWeilSheafComplexIso X G).op⟩⟩

end

end Langlands.Geometry.Perverse.WeightAmplification
